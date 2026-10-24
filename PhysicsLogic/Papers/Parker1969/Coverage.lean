import PhysicsLogic.Papers.Parker1969
import PhysicsLogic.Papers.Parker1969.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Parker 1969

Every source-map atom is interpreted by Parker's paper-local expanding-
universe semantics, and every named route has a checked semantic realization
theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Parker1969

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : ParkerTypes) where
  framework : ExpandingUniverseFramework T

namespace SemanticContext

variable {T : ParkerTypes}

open ExpandingUniverseFramework

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .canonicalSetup => context.framework.CanonicalSetup
  | .canonicalCalculation => context.framework.CanonicalEvolutionCalculation
  | .canonicalResult => context.framework.CanonicalResult
  | .statisticsSetup => context.framework.SpinStatisticsLocalSetup
  | .statisticsCalculation => context.framework.SpinStatisticsCalculation
  | .statisticsResult => context.framework.SpinStatisticsResult
  | .bogoliubovSetup => context.framework.BogoliubovLocalSetup
  | .bogoliubovCalculation => context.framework.BogoliubovCalculation
  | .bogoliubovValueFormula =>
      context.framework.CompleteBogoliubovFormulaBundleAt
  | .bogoliubovParticleInterpretation =>
      context.framework.BogoliubovParticleInterpretation
  | .bogoliubovResult => context.framework.BogoliubovResult
  | .particleContentInterpretation =>
      context.framework.ParticleContentInterpretationBridge
  | .particleContentRelativity =>
      context.framework.ParticleContentRelativityResult
  | .infiniteVolumeSetup => context.framework.InfiniteVolumeLocalSetup
  | .infiniteVolumeCalculation => context.framework.InfiniteVolumeCalculation
  | .infiniteVolumeResult => context.framework.InfiniteVolumeResult
  | .adiabaticSetup => context.framework.AdiabaticSetup
  | .adiabaticCalculation => context.framework.AdiabaticCalculation
  | .adiabaticResult => context.framework.AdiabaticResult
  | .particleDefinitionSetup => context.framework.ParticleDefinitionSetup
  | .minimizationPostulate => context.framework.MinimizationPostulate
  | .particleDefinitionCalculation =>
      context.framework.ParticleDefinitionCalculation
  | .physicalParticleSelection =>
      context.framework.PhysicalParticleSelection
  | .particleDefinitionResult => context.framework.ParticleDefinitionResult
  | .radiationSetup => context.framework.RadiationNoCreationLocalSetup
  | .radiationCalculation =>
      context.framework.RadiationNoCreationCalculation
  | .radiationResult => context.framework.RadiationNoCreationResult
  | .dustSetup => context.framework.DustNoCreationLocalSetup
  | .dustCalculation => context.framework.DustNoCreationCalculation
  | .dustResult => context.framework.DustNoCreationResult
  | .conformalSetup => context.framework.ConformalNoCreationSetup
  | .conformalCalculation =>
      context.framework.ConformalNoCreationCalculation
  | .conformalBoundedResult => context.framework.ConformalNoCreationResult
  | .conformalArbitraryExpansionInterpretation =>
      context.framework.ConformalArbitraryExpansionInterpretation
  | .conformalResult =>
      context.framework.ConformalArbitraryExpansionResult
  | .feedbackSetup => context.framework.FeedbackLocalSetup
  | .feedbackHypotheses => context.framework.FeedbackHypotheses
  | .feedbackCalculation => context.framework.FeedbackCalculation
  | .feedbackResult => context.framework.FeedbackResult
  | .presentUniverseSetup => context.framework.PresentUniverseLocalSetup
  | .presentUniverseApproximation =>
      context.framework.PresentUniverseApproximation
  | .presentUniverseResult => context.framework.PresentUniverseResult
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

theorem canonical_quantization_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CanonicalSetup)
    (calculation : context.framework.CanonicalEvolutionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalQuantization := by
  have setupClaim :=
    atomClaim context .canonicalSetup .canonicalSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .canonicalCalculation .canonicalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom canonicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCanonicalSetup, .supplyCanonicalCalculation,
        .deriveCanonicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCanonicalSetup
        .canonicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCanonicalCalculation
        .canonicalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveCanonicalResult
        [.canonicalSetup, .canonicalCalculation] .canonicalResult
          .canonicalResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .canonicalSetup .canonicalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .canonicalCalculation .canonicalCalculation (by simp) (by rfl)
      exact context.framework
        |>.canonical_quantization_is_propagated_by_the_field_equation
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds canonicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .canonicalQuantization canonicalRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem spin_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (canonical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalQuantization)
    (setup : context.framework.SpinStatisticsLocalSetup)
    (calculation : context.framework.SpinStatisticsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinStatistics := by
  have setupClaim :=
    atomClaim context .statisticsSetup .statisticsSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .statisticsCalculation .statisticsCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.canonicalQuantization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact canonical
  have stepsSound :
      argument.StepsSound context.interpretAtom statisticsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStatisticsSetup, .supplyStatisticsCalculation,
        .deriveStatisticsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStatisticsSetup
        .statisticsSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStatisticsCalculation
        .statisticsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveStatisticsResult
        [.canonicalResult, .statisticsSetup, .statisticsCalculation]
          .statisticsResult .statisticsResult (by decide) (by rfl)
      intro premises
      have selectedCanonical := atomOfPremiseIn context premises
        .canonicalResult .canonicalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .statisticsSetup .statisticsSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .statisticsCalculation .statisticsCalculation (by simp) (by rfl)
      exact context.framework
        |>.covariant_time_evolution_selects_scalar_boson_statistics
          ⟨selectedCanonical, selectedSetup⟩ selectedCalculation
  exact
    certifyRoute context .spinStatistics statisticsRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem bogoliubov_creation_route_is_semantically_realized
    (context : SemanticContext T)
    (canonical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalQuantization)
    (setup : context.framework.BogoliubovLocalSetup)
    (calculation : context.framework.BogoliubovCalculation)
    (interpretation :
      context.framework.BogoliubovParticleInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bogoliubovCreation := by
  have setupClaim :=
    atomClaim context .bogoliubovSetup .bogoliubovSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .bogoliubovCalculation .bogoliubovCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .bogoliubovInterpretation
      .bogoliubovParticleInterpretation (by rfl) interpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bogoliubovRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.canonicalQuantization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact canonical
  have stepsSound :
      argument.StepsSound context.interpretAtom bogoliubovRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBogoliubovSetup, .supplyBogoliubovCalculation,
        .deriveBogoliubovValueFormula, .stateBogoliubovInterpretation,
        .deriveBogoliubovResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBogoliubovSetup
        .bogoliubovSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBogoliubovCalculation
        .bogoliubovCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveBogoliubovValueFormula
        [.canonicalResult, .bogoliubovSetup, .bogoliubovCalculation]
          .bogoliubovValueFormula .bogoliubovValueFormula
          (by decide) (by rfl)
      intro premises
      have selectedCanonical := atomOfPremiseIn context premises
        .canonicalResult .canonicalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .bogoliubovSetup .bogoliubovSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .bogoliubovCalculation .bogoliubovCalculation (by simp) (by rfl)
      exact context.framework
        |>.bogoliubov_calculation_retains_complete_formula_bundle
          ⟨selectedCanonical, selectedSetup⟩ selectedCalculation
    · exact certifyPremiseFreeStep context .stateBogoliubovInterpretation
        .bogoliubovInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBogoliubovResult
        [.canonicalResult, .bogoliubovSetup, .bogoliubovCalculation,
          .bogoliubovValueFormula, .bogoliubovInterpretation]
          .bogoliubovResult .bogoliubovResult (by decide) (by rfl)
      intro premises
      have selectedCanonical := atomOfPremiseIn context premises
        .canonicalResult .canonicalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .bogoliubovSetup .bogoliubovSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .bogoliubovCalculation .bogoliubovCalculation (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .bogoliubovValueFormula .bogoliubovValueFormula
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .bogoliubovInterpretation .bogoliubovParticleInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.bogoliubov_calculation_establishes_pair_creation_and_density
          ⟨selectedCanonical, selectedSetup⟩ selectedCalculation
            selectedInterpretation selectedFormula
  exact
    certifyRoute context .bogoliubovCreation bogoliubovRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem infinite_volume_route_is_semantically_realized
    (context : SemanticContext T)
    (canonical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalQuantization)
    (bogoliubov :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bogoliubovCreation)
    (setup : context.framework.InfiniteVolumeLocalSetup)
    (calculation : context.framework.InfiniteVolumeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteVolume := by
  have setupClaim :=
    atomClaim context .infiniteSetup .infiniteVolumeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .infiniteCalculation .infiniteVolumeCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds infiniteVolumeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.bogoliubovCreation, .canonicalQuantization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact bogoliubov
    · exact canonical
  have stepsSound :
      argument.StepsSound context.interpretAtom infiniteVolumeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInfiniteSetup, .supplyInfiniteCalculation,
        .deriveInfiniteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateInfiniteSetup
        .infiniteSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyInfiniteCalculation
        .infiniteCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveInfiniteResult
        [.bogoliubovResult, .infiniteSetup, .infiniteCalculation]
          .infiniteResult .infiniteVolumeResult (by decide) (by rfl)
      intro premises
      have selectedBogoliubov := atomOfPremiseIn context premises
        .bogoliubovResult .bogoliubovResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .infiniteSetup .infiniteVolumeSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .infiniteCalculation .infiniteVolumeCalculation (by simp) (by rfl)
      exact context.framework
        |>.positive_created_density_separates_infinite_volume_representations
          ⟨selectedBogoliubov, selectedSetup⟩ selectedCalculation
  exact
    certifyRoute context .infiniteVolume infiniteVolumeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem adiabatic_invariance_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AdiabaticSetup)
    (calculation : context.framework.AdiabaticCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticInvariance := by
  have setupClaim :=
    atomClaim context .adiabaticSetup .adiabaticSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .adiabaticCalculation .adiabaticCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom adiabaticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAdiabaticSetup, .supplyAdiabaticCalculation,
        .deriveAdiabaticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAdiabaticSetup
        .adiabaticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyAdiabaticCalculation
        .adiabaticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveAdiabaticResult
        [.adiabaticSetup, .adiabaticCalculation] .adiabaticResult
          .adiabaticResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .adiabaticSetup .adiabaticSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .adiabaticCalculation .adiabaticCalculation (by simp) (by rfl)
      exact context.framework
        |>.adiabatic_invariance_does_not_make_particle_number_constant
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds adiabaticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .adiabaticInvariance adiabaticRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem physical_particle_definition_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ParticleDefinitionSetup)
    (postulate : context.framework.MinimizationPostulate)
    (calculation : context.framework.ParticleDefinitionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalParticleDefinition := by
  have setupClaim :=
    atomClaim context .particleSetup .particleDefinitionSetup
      (by rfl) setup
  have postulateClaim :=
    atomClaim context .minimizationPostulate .minimizationPostulate
      (by rfl) postulate
  have calculationClaim :=
    atomClaim context .particleCalculation .particleDefinitionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        particleDefinitionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParticleSetup, .stateMinimizationPostulate,
        .supplyParticleCalculation, .derivePhysicalParticleSelection,
        .deriveParticleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParticleSetup
        .particleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateMinimizationPostulate
        .minimizationPostulate (by decide) postulateClaim
    · exact certifyPremiseFreeStep context .supplyParticleCalculation
        .particleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .derivePhysicalParticleSelection
        [.particleSetup, .minimizationPostulate, .particleCalculation]
          .particleSelection .physicalParticleSelection
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .particleSetup .particleDefinitionSetup (by simp) (by rfl)
      have selectedPostulate := atomOfPremiseIn context premises
        .minimizationPostulate .minimizationPostulate (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .particleCalculation .particleDefinitionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.minimization_postulate_selects_physical_particle_operator
          selectedSetup selectedPostulate selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveParticleResult
        [.particleSetup, .minimizationPostulate, .particleSelection,
          .particleCalculation]
          .particleResult .particleDefinitionResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .particleSetup .particleDefinitionSetup (by simp) (by rfl)
      have selectedPostulate := atomOfPremiseIn context premises
        .minimizationPostulate .minimizationPostulate (by simp) (by rfl)
      have selectedSelection := atomOfPremiseIn context premises
        .particleSelection .physicalParticleSelection (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .particleCalculation .particleDefinitionCalculation
          (by simp) (by rfl)
      have selectedResult := context.framework
        |>.minimization_postulate_selects_the_paper_local_particle_operator
          selectedSetup selectedPostulate selectedCalculation
      exact ⟨selectedSelection, selectedResult.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds particleDefinitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .physicalParticleDefinition particleDefinitionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem description_relative_particle_content_route_is_semantically_realized
    (context : SemanticContext T)
    (canonical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalQuantization)
    (bogoliubov :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bogoliubovCreation)
    (particleDefinition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalParticleDefinition)
    (bridge : context.framework.ParticleContentInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .descriptionRelativeParticleContent := by
  have bridgeClaim :=
    atomClaim context .particleContentInterpretation
      .particleContentInterpretation (by rfl) bridge
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds particleContentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.bogoliubovCreation, .physicalParticleDefinition,
          .canonicalQuantization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact bogoliubov
    · exact particleDefinition
    · exact canonical
  have stepsSound :
      argument.StepsSound context.interpretAtom particleContentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParticleContentInterpretation,
        .deriveParticleContentRelativity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateParticleContentInterpretation
        .particleContentInterpretation (by decide) bridgeClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveParticleContentRelativity
        [.canonicalResult, .bogoliubovSetup, .bogoliubovResult,
          .particleSelection, .particleContentInterpretation]
          .particleContentRelativity .particleContentRelativity
          (by decide) (by rfl)
      intro premises
      have selectedCanonical := atomOfPremiseIn context premises
        .canonicalResult .canonicalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .bogoliubovSetup .bogoliubovSetup (by simp) (by rfl)
      have selectedResult := atomOfPremiseIn context premises
        .bogoliubovResult .bogoliubovResult (by simp) (by rfl)
      have selectedSelection := atomOfPremiseIn context premises
        .particleSelection .physicalParticleSelection (by simp) (by rfl)
      have selectedBridge := atomOfPremiseIn context premises
        .particleContentInterpretation .particleContentInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.bogoliubov_result_establishes_particle_content_relativity
          ⟨selectedCanonical, selectedSetup⟩ selectedResult
            selectedSelection selectedBridge
  exact
    certifyRoute context .descriptionRelativeParticleContent
      particleContentRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem radiation_no_creation_route_is_semantically_realized
    (context : SemanticContext T)
    (particleDefinition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalParticleDefinition)
    (setup : context.framework.RadiationNoCreationLocalSetup)
    (calculation : context.framework.RadiationNoCreationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .radiationNoCreation := by
  have setupClaim :=
    atomClaim context .radiationSetup .radiationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .radiationCalculation .radiationCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds radiationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.physicalParticleDefinition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact particleDefinition
  have stepsSound :
      argument.StepsSound context.interpretAtom radiationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRadiationSetup, .supplyRadiationCalculation,
        .deriveRadiationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRadiationSetup
        .radiationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRadiationCalculation
        .radiationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveRadiationResult
        [.particleSelection, .radiationSetup, .radiationCalculation]
          .radiationResult .radiationResult (by decide) (by rfl)
      intro premises
      have selectedSelection := atomOfPremiseIn context premises
        .particleSelection .physicalParticleSelection (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .radiationSetup .radiationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .radiationCalculation .radiationCalculation (by simp) (by rfl)
      exact context.framework
        |>.radiation_friedmann_condition_extinguishes_massless_scalar_creation
          ⟨selectedSelection, selectedSetup⟩ selectedCalculation
  exact
    certifyRoute context .radiationNoCreation radiationRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dust_no_creation_route_is_semantically_realized
    (context : SemanticContext T)
    (particleDefinition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalParticleDefinition)
    (setup : context.framework.DustNoCreationLocalSetup)
    (calculation : context.framework.DustNoCreationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dustNoCreation := by
  have setupClaim :=
    atomClaim context .dustSetup .dustSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .dustCalculation .dustCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dustRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.physicalParticleDefinition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact particleDefinition
  have stepsSound :
      argument.StepsSound context.interpretAtom dustRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDustSetup, .supplyDustCalculation, .deriveDustResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDustSetup
        .dustSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDustCalculation
        .dustCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveDustResult
        [.particleSelection, .dustSetup, .dustCalculation] .dustResult
          .dustResult (by decide) (by rfl)
      intro premises
      have selectedSelection := atomOfPremiseIn context premises
        .particleSelection .physicalParticleSelection (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .dustSetup .dustSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .dustCalculation .dustCalculation (by simp) (by rfl)
      exact context.framework
        |>.dust_friedmann_condition_extinguishes_infinite_mass_scalar_creation
          ⟨selectedSelection, selectedSetup⟩ selectedCalculation
  exact
    certifyRoute context .dustNoCreation dustRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem conformal_no_creation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ConformalNoCreationSetup)
    (calculation : context.framework.ConformalNoCreationCalculation)
    (interpretation :
      context.framework.ConformalArbitraryExpansionInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conformalNoCreation := by
  have setupClaim :=
    atomClaim context .conformalSetup .conformalSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .conformalCalculation .conformalCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .conformalInterpretation
      .conformalArbitraryExpansionInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom conformalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConformalSetup, .supplyConformalCalculation,
        .deriveConformalBoundedResult, .stateConformalInterpretation,
        .deriveConformalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConformalSetup
        .conformalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyConformalCalculation
        .conformalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveConformalBoundedResult
        [.conformalSetup, .conformalCalculation]
          .conformalBoundedResult .conformalBoundedResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .conformalSetup .conformalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conformalCalculation .conformalCalculation (by simp) (by rfl)
      exact context.framework
        |>.conformal_frequency_preservation_excludes_massless_nonzero_spin_creation
          selectedSetup selectedCalculation
    · exact certifyPremiseFreeStep context .stateConformalInterpretation
        .conformalInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveConformalResult
        [.conformalBoundedResult, .conformalInterpretation] .conformalResult
          .conformalResult (by decide) (by rfl)
      intro premises
      have selectedBounded := atomOfPremiseIn context premises
        .conformalBoundedResult .conformalBoundedResult
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .conformalInterpretation .conformalArbitraryExpansionInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.statically_bounded_conformal_result_and_author_extension_supply_arbitrary_claim
          selectedBounded selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conformalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .conformalNoCreation conformalRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem heuristic_feedback_route_is_semantically_realized
    (context : SemanticContext T)
    (particleDefinition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalParticleDefinition)
    (radiation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .radiationNoCreation)
    (dust :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dustNoCreation)
    (setup : context.framework.FeedbackLocalSetup)
    (hypotheses : context.framework.FeedbackHypotheses)
    (calculation : context.framework.FeedbackCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heuristicFeedback := by
  have setupClaim :=
    atomClaim context .feedbackSetup .feedbackSetup (by rfl) setup
  have hypothesesClaim :=
    atomClaim context .feedbackHypotheses .feedbackHypotheses
      (by rfl) hypotheses
  have calculationClaim :=
    atomClaim context .feedbackCalculation .feedbackCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds feedbackRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.radiationNoCreation, .dustNoCreation,
          .physicalParticleDefinition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact radiation
    · exact dust
    · exact particleDefinition
  have stepsSound :
      argument.StepsSound context.interpretAtom feedbackRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFeedbackSetup, .stateFeedbackHypotheses,
        .supplyFeedbackCalculation, .deriveFeedbackResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFeedbackSetup
        .feedbackSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateFeedbackHypotheses
        .feedbackHypotheses (by decide) hypothesesClaim
    · exact certifyPremiseFreeStep context .supplyFeedbackCalculation
        .feedbackCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveFeedbackResult
        [.radiationResult, .dustResult,
          .feedbackSetup, .feedbackHypotheses, .feedbackCalculation]
          .feedbackResult .feedbackResult (by decide) (by rfl)
      intro premises
      have selectedRadiation := atomOfPremiseIn context premises
        .radiationResult .radiationResult (by simp) (by rfl)
      have selectedDust := atomOfPremiseIn context premises
        .dustResult .dustResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .feedbackSetup .feedbackSetup (by simp) (by rfl)
      have selectedHypotheses := atomOfPremiseIn context premises
        .feedbackHypotheses .feedbackHypotheses (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .feedbackCalculation .feedbackCalculation (by simp) (by rfl)
      exact context.framework
        |>.heuristic_creation_feedback_selects_the_two_friedmann_forms
          ⟨selectedRadiation, selectedDust, selectedSetup⟩
            selectedHypotheses selectedCalculation
  exact
    certifyRoute context .heuristicFeedback feedbackRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem present_universe_route_is_semantically_realized
    (context : SemanticContext T)
    (particleDefinition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalParticleDefinition)
    (dust :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dustNoCreation)
    (conformal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conformalNoCreation)
    (setup : context.framework.PresentUniverseLocalSetup)
    (approximation : context.framework.PresentUniverseApproximation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .presentUniverseApproximation := by
  have setupClaim :=
    atomClaim context .presentSetup .presentUniverseSetup (by rfl) setup
  have approximationClaim :=
    atomClaim context .presentApproximation .presentUniverseApproximation
      (by rfl) approximation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds presentUniverseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.dustNoCreation, .conformalNoCreation,
          .physicalParticleDefinition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact dust
    · exact conformal
    · exact particleDefinition
  have stepsSound :
      argument.StepsSound context.interpretAtom
        presentUniverseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePresentSetup, .supplyPresentApproximation,
        .derivePresentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePresentSetup
        .presentSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPresentApproximation
        .presentApproximation (by decide) approximationClaim
    · apply certifyPremiseAwareAtomStep context .derivePresentResult
        [.dustResult, .conformalResult,
          .presentSetup, .presentApproximation] .presentResult
          .presentUniverseResult (by decide) (by rfl)
      intro premises
      have selectedDust := atomOfPremiseIn context premises
        .dustResult .dustResult (by simp) (by rfl)
      have selectedConformal := atomOfPremiseIn context premises
        .conformalResult .conformalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .presentSetup .presentUniverseSetup (by simp) (by rfl)
      have selectedApproximation := atomOfPremiseIn context premises
        .presentApproximation .presentUniverseApproximation
          (by simp) (by rfl)
      have selectedMasslessNoCreation := context.framework
        |>.conformal_result_supplies_massless_nonzero_spin_no_creation
          selectedConformal
      exact context.framework
        |>.rough_present_universe_argument_leaves_only_massless_scalar_creation
          ⟨selectedDust, selectedMasslessNoCreation, selectedSetup⟩
            selectedApproximation
  exact
    certifyRoute context .presentUniverseApproximation presentUniverseRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (canonical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalQuantization)
    (statistics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinStatistics)
    (bogoliubov :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bogoliubovCreation)
    (infiniteVolume :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .infiniteVolume)
    (adiabatic :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticInvariance)
    (particleDefinition :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalParticleDefinition)
    (particleContent :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .descriptionRelativeParticleContent)
    (radiation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .radiationNoCreation)
    (dust :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dustNoCreation)
    (conformal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conformalNoCreation)
    (feedback :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heuristicFeedback)
    (presentUniverse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .presentUniverseApproximation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.canonicalResult, .statisticsResult, .bogoliubovResult,
        .particleContentRelativity, .infiniteResult, .adiabaticResult,
        .particleResult, .radiationResult, .dustResult, .conformalResult,
        .feedbackResult, .presentResult]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedCanonical := atomOfPremiseIn context premises
      .canonicalResult .canonicalResult (by simp) (by rfl)
    have selectedStatistics := atomOfPremiseIn context premises
      .statisticsResult .statisticsResult (by simp) (by rfl)
    have selectedBogoliubov := atomOfPremiseIn context premises
      .bogoliubovResult .bogoliubovResult (by simp) (by rfl)
    have selectedParticleContent := atomOfPremiseIn context premises
      .particleContentRelativity .particleContentRelativity
        (by simp) (by rfl)
    have selectedInfinite := atomOfPremiseIn context premises
      .infiniteResult .infiniteVolumeResult (by simp) (by rfl)
    have selectedAdiabatic := atomOfPremiseIn context premises
      .adiabaticResult .adiabaticResult (by simp) (by rfl)
    have selectedParticle := atomOfPremiseIn context premises
      .particleResult .particleDefinitionResult (by simp) (by rfl)
    have selectedRadiation := atomOfPremiseIn context premises
      .radiationResult .radiationResult (by simp) (by rfl)
    have selectedDust := atomOfPremiseIn context premises
      .dustResult .dustResult (by simp) (by rfl)
    have selectedConformal := atomOfPremiseIn context premises
      .conformalResult .conformalResult (by simp) (by rfl)
    have selectedFeedback := atomOfPremiseIn context premises
      .feedbackResult .feedbackResult (by simp) (by rfl)
    have selectedPresent := atomOfPremiseIn context premises
      .presentResult .presentUniverseResult (by simp) (by rfl)
    exact context.framework
      |>.independent_routes_establish_complete_scoped_result
        selectedCanonical selectedStatistics selectedBogoliubov
          selectedParticleContent selectedInfinite selectedAdiabatic
            selectedParticle selectedRadiation selectedDust
              selectedFeedback selectedPresent selectedConformal
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.canonicalQuantization, .spinStatistics, .bogoliubovCreation,
          .infiniteVolume, .adiabaticInvariance,
          .physicalParticleDefinition, .descriptionRelativeParticleContent,
          .radiationNoCreation, .dustNoCreation, .conformalNoCreation,
          .heuristicFeedback,
          .presentUniverseApproximation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact canonical
    · exact statistics
    · exact bogoliubov
    · exact infiniteVolume
    · exact adiabatic
    · exact particleDefinition
    · exact particleContent
    · exact radiation
    · exact dust
    · exact conformal
    · exact feedback
    · exact presentUniverse
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Parker route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (canonicalSetup : context.framework.CanonicalSetup)
    (canonicalCalculation :
      context.framework.CanonicalEvolutionCalculation)
    (statisticsSetup : context.framework.SpinStatisticsLocalSetup)
    (statisticsCalculation : context.framework.SpinStatisticsCalculation)
    (bogoliubovSetup : context.framework.BogoliubovLocalSetup)
    (bogoliubovCalculation : context.framework.BogoliubovCalculation)
    (bogoliubovInterpretation :
      context.framework.BogoliubovParticleInterpretation)
    (particleContentBridge :
      context.framework.ParticleContentInterpretationBridge)
    (infiniteSetup : context.framework.InfiniteVolumeLocalSetup)
    (infiniteCalculation : context.framework.InfiniteVolumeCalculation)
    (adiabaticSetup : context.framework.AdiabaticSetup)
    (adiabaticCalculation : context.framework.AdiabaticCalculation)
    (particleSetup : context.framework.ParticleDefinitionSetup)
    (minimizationPostulate : context.framework.MinimizationPostulate)
    (particleCalculation : context.framework.ParticleDefinitionCalculation)
    (radiationSetup : context.framework.RadiationNoCreationLocalSetup)
    (radiationCalculation :
      context.framework.RadiationNoCreationCalculation)
    (dustSetup : context.framework.DustNoCreationLocalSetup)
    (dustCalculation : context.framework.DustNoCreationCalculation)
    (conformalSetup : context.framework.ConformalNoCreationSetup)
    (conformalCalculation :
      context.framework.ConformalNoCreationCalculation)
    (conformalInterpretation :
      context.framework.ConformalArbitraryExpansionInterpretation)
    (feedbackSetup : context.framework.FeedbackLocalSetup)
    (feedbackHypotheses : context.framework.FeedbackHypotheses)
    (feedbackCalculation : context.framework.FeedbackCalculation)
    (presentSetup : context.framework.PresentUniverseLocalSetup)
    (presentApproximation :
      context.framework.PresentUniverseApproximation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have canonical :=
    canonical_quantization_route_is_semantically_realized
      context canonicalSetup canonicalCalculation
  have statistics :=
    spin_statistics_route_is_semantically_realized
      context canonical statisticsSetup statisticsCalculation
  have bogoliubov :=
    bogoliubov_creation_route_is_semantically_realized
      context canonical bogoliubovSetup bogoliubovCalculation
        bogoliubovInterpretation
  have infiniteVolume :=
    infinite_volume_route_is_semantically_realized
      context canonical bogoliubov infiniteSetup infiniteCalculation
  have adiabatic :=
    adiabatic_invariance_route_is_semantically_realized
      context adiabaticSetup adiabaticCalculation
  have particleDefinition :=
    physical_particle_definition_route_is_semantically_realized
      context particleSetup minimizationPostulate particleCalculation
  have particleContent :=
    description_relative_particle_content_route_is_semantically_realized
      context canonical bogoliubov particleDefinition particleContentBridge
  have radiation :=
    radiation_no_creation_route_is_semantically_realized
      context particleDefinition radiationSetup radiationCalculation
  have dust :=
    dust_no_creation_route_is_semantically_realized
      context particleDefinition dustSetup dustCalculation
  have conformal :=
    conformal_no_creation_route_is_semantically_realized
      context conformalSetup conformalCalculation conformalInterpretation
  have feedback :=
    heuristic_feedback_route_is_semantically_realized
      context particleDefinition radiation dust
        feedbackSetup feedbackHypotheses feedbackCalculation
  have presentUniverse :=
    present_universe_route_is_semantically_realized
      context particleDefinition dust conformal
        presentSetup presentApproximation
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context canonical statistics bogoliubov infiniteVolume adiabatic
        particleDefinition particleContent radiation dust conformal feedback
          presentUniverse
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  · exact canonical
  · exact statistics
  · exact bogoliubov
  · exact infiniteVolume
  · exact adiabatic
  · exact particleDefinition
  · exact particleContent
  · exact radiation
  · exact dust
  · exact conformal
  · exact feedback
  · exact presentUniverse
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (canonicalSetup : context.framework.CanonicalSetup)
    (canonicalCalculation :
      context.framework.CanonicalEvolutionCalculation)
    (statisticsSetup : context.framework.SpinStatisticsLocalSetup)
    (statisticsCalculation : context.framework.SpinStatisticsCalculation)
    (bogoliubovSetup : context.framework.BogoliubovLocalSetup)
    (bogoliubovCalculation : context.framework.BogoliubovCalculation)
    (bogoliubovInterpretation :
      context.framework.BogoliubovParticleInterpretation)
    (particleContentBridge :
      context.framework.ParticleContentInterpretationBridge)
    (infiniteSetup : context.framework.InfiniteVolumeLocalSetup)
    (infiniteCalculation : context.framework.InfiniteVolumeCalculation)
    (adiabaticSetup : context.framework.AdiabaticSetup)
    (adiabaticCalculation : context.framework.AdiabaticCalculation)
    (particleSetup : context.framework.ParticleDefinitionSetup)
    (minimizationPostulate : context.framework.MinimizationPostulate)
    (particleCalculation : context.framework.ParticleDefinitionCalculation)
    (radiationSetup : context.framework.RadiationNoCreationLocalSetup)
    (radiationCalculation :
      context.framework.RadiationNoCreationCalculation)
    (dustSetup : context.framework.DustNoCreationLocalSetup)
    (dustCalculation : context.framework.DustNoCreationCalculation)
    (conformalSetup : context.framework.ConformalNoCreationSetup)
    (conformalCalculation :
      context.framework.ConformalNoCreationCalculation)
    (conformalInterpretation :
      context.framework.ConformalArbitraryExpansionInterpretation)
    (feedbackSetup : context.framework.FeedbackLocalSetup)
    (feedbackHypotheses : context.framework.FeedbackHypotheses)
    (feedbackCalculation : context.framework.FeedbackCalculation)
    (presentSetup : context.framework.PresentUniverseLocalSetup)
    (presentApproximation :
      context.framework.PresentUniverseApproximation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context canonicalSetup
      canonicalCalculation statisticsSetup statisticsCalculation
        bogoliubovSetup bogoliubovCalculation bogoliubovInterpretation
          particleContentBridge infiniteSetup infiniteCalculation
            adiabaticSetup adiabaticCalculation particleSetup
              minimizationPostulate particleCalculation radiationSetup
                radiationCalculation dustSetup dustCalculation
                  conformalSetup conformalCalculation
                    conformalInterpretation feedbackSetup feedbackHypotheses
                      feedbackCalculation presentSetup presentApproximation
  intro routeId
  cases routeId with
  | canonicalQuantization =>
      exact routesCertified .canonicalQuantization (by native_decide)
  | spinStatistics =>
      exact routesCertified .spinStatistics (by native_decide)
  | bogoliubovCreation =>
      exact routesCertified .bogoliubovCreation (by native_decide)
  | infiniteVolume =>
      exact routesCertified .infiniteVolume (by native_decide)
  | adiabaticInvariance =>
      exact routesCertified .adiabaticInvariance (by native_decide)
  | physicalParticleDefinition =>
      exact routesCertified .physicalParticleDefinition (by native_decide)
  | descriptionRelativeParticleContent =>
      exact routesCertified .descriptionRelativeParticleContent
        (by native_decide)
  | radiationNoCreation =>
      exact routesCertified .radiationNoCreation (by native_decide)
  | dustNoCreation =>
      exact routesCertified .dustNoCreation (by native_decide)
  | conformalNoCreation =>
      exact routesCertified .conformalNoCreation (by native_decide)
  | heuristicFeedback =>
      exact routesCertified .heuristicFeedback (by native_decide)
  | presentUniverseApproximation =>
      exact routesCertified .presentUniverseApproximation (by native_decide)
  | completeScopedResult =>
      exact routesCertified .completeScopedResult (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Parker1969
