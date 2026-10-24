import PhysicsLogic.Logic.Semantics
import PhysicsLogic.Papers.Blasius1908
import PhysicsLogic.Papers.Blasius1908.SourceMap

/-!
# Blasius 1908 Semantic Coverage

Every source-map atom is interpreted as paper-local proposition-valued
semantics. Every declared route is certified against a substantive theorem in
`PhysicsLogic.Papers.Blasius1908`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Blasius1908

open PhysicsLogic.Logic

structure SemanticContext (T : Blasius1908Types) where
  framework : BlasiusFramework T

namespace SemanticContext

variable {T : Blasius1908Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .problemSetup => context.framework.ProblemSetup
  | .inheritedSmallFrictionCalculation =>
      context.framework.InheritedSmallFrictionCalculation
  | .establishedSmallFrictionProgram =>
      context.framework.EstablishedSmallFrictionProgram
  | .thinLayerReductionCalculation =>
      context.framework.ThinLayerReductionCalculation
  | .establishedThinLayerReduction =>
      context.framework.EstablishedThinLayerReduction
  | .separationMechanismCalculation =>
      context.framework.SeparationMechanismCalculation
  | .separationMechanismScope =>
      context.framework.SeparationMechanismScope
  | .establishedSeparationMechanism =>
      context.framework.EstablishedSeparationMechanism
  | .flatPlateSetup => context.framework.FlatPlateSetup
  | .similarityReductionCalculation =>
      context.framework.SimilarityReductionCalculation
  | .establishedFlatPlateSimilarity =>
      context.framework.EstablishedFlatPlateSimilarity
  | .printedFlatPlateBoundaryValueProblem =>
      context.framework.PrintedFlatPlateBoundaryValueProblemFormulaAt
  | .profileMatchingCalculation =>
      context.framework.ProfileMatchingCalculation
  | .flatPlateDragCalculation =>
      context.framework.FlatPlateDragCalculation
  | .printedFlatPlateDragFormula =>
      context.framework.FlatPlateDragSourceFormulaAt
  | .flatPlateScope => context.framework.FlatPlateScope
  | .establishedFlatPlateResult =>
      context.framework.EstablishedFlatPlateResult
  | .steadySeparationCalculation =>
      context.framework.SteadySeparationCalculation
  | .steadySeparationScope => context.framework.SteadySeparationScope
  | .establishedSteadySeparation =>
      context.framework.EstablishedSteadySeparation
  | .impulsiveStartCalculation =>
      context.framework.ImpulsiveStartCalculation
  | .impulsiveStartScope => context.framework.ImpulsiveStartScope
  | .establishedImpulsiveStart => context.framework.EstablishedImpulsiveStart
  | .acceleratedStartCalculation =>
      context.framework.AcceleratedStartCalculation
  | .acceleratedApproximationAssessment =>
      context.framework.AcceleratedApproximationAssessment
  | .seriesConvergenceNonclaim =>
      ¬context.framework.allSeriesConvergeAt
        context.framework.acceleratedStartRegime
  | .acceleratedStartScope => context.framework.AcceleratedStartScope
  | .establishedAcceleratedStart =>
      context.framework.EstablishedAcceleratedStart
  | .cylinderApplicationCalculation =>
      context.framework.CylinderApplicationCalculation
  | .cylinderApplicationScope => context.framework.CylinderApplicationScope
  | .establishedCylinderApplications =>
      context.framework.EstablishedCylinderApplications
  | .completePaperResult => context.framework.CompletePaperResult
  | .epistemicScopeAssessment => context.framework.EpistemicScopeAssessment
  | .qualifiedCompletePaperResult =>
      context.framework.QualifiedCompletePaperResult

def interpretFormula
    (context : SemanticContext T) : Formula Atom -> Prop :=
  Formula.eval context.interpretAtom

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
      argument.ClaimsHold context.interpretAtom premiseIds ->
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

theorem small_friction_program_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ProblemSetup)
    (calculation : context.framework.InheritedSmallFrictionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallFrictionProgram := by
  have setupClaim := atomClaim context .problem .problemSetup (by rfl) setup
  have calculationClaim := atomClaim context .inheritedCalculation
    .inheritedSmallFrictionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom programRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProblem, .supplyInheritedCalculation, .deriveProgramResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProblem .problem
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyInheritedCalculation
        .inheritedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveProgramResult
        [.problem, .inheritedCalculation] .programResult
          .establishedSmallFrictionProgram (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .problem .problemSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .inheritedCalculation .inheritedSmallFrictionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.potential_failure_and_imported_program_establish_small_friction_problem
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds programRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .smallFrictionProgram programRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem thin_layer_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (calculation : context.framework.ThinLayerReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thinLayerReduction := by
  have calculationClaim := atomClaim context .reductionCalculation
    .thinLayerReductionCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom reductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyReductionCalculation, .deriveReductionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyReductionCalculation
        .reductionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveReductionResult
        [.programResult, .reductionCalculation] .reductionResult
          .establishedThinLayerReduction (by decide) (by rfl)
      intro premises
      have selectedProgram := atomOfPremiseIn context premises
        .programResult .establishedSmallFrictionProgram (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .reductionCalculation .thinLayerReductionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.scaling_and_explicit_reduction_establish_boundary_layer_mechanics
          selectedProgram selectedCalculation
  exact
    certifyRoute context .thinLayerReduction reductionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem separation_mechanism_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (calculation : context.framework.SeparationMechanismCalculation)
    (scope : context.framework.SeparationMechanismScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separationMechanism := by
  have calculationClaim := atomClaim context .mechanismCalculation
    .separationMechanismCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .mechanismScope
    .separationMechanismScope (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mechanismRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom mechanismRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMechanismCalculation, .retainMechanismScope,
        .deriveMechanismResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMechanismCalculation
        .mechanismCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainMechanismScope
        .mechanismScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveMechanismResult
        [.reductionResult, .mechanismCalculation, .mechanismScope]
          .mechanismResult .establishedSeparationMechanism
          (by decide) (by rfl)
      intro premises
      have selectedReduction := atomOfPremiseIn context premises
        .reductionResult .establishedThinLayerReduction (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .mechanismCalculation .separationMechanismCalculation
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .mechanismScope .separationMechanismScope (by simp) (by rfl)
      exact context.framework
        |>.pressure_and_wall_retardation_establish_qualified_separation_mechanism
          selectedReduction selectedCalculation selectedScope
  exact
    certifyRoute context .separationMechanism mechanismRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem flat_plate_similarity_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (plateParallel :
      context.framework.plateParallelToStreamAt
        context.framework.flatPlate context.framework.flatPlateRegime)
    (zeroPressure :
      context.framework.pressureGradientZeroAt
        context.framework.flatPlatePressureProfile
          context.framework.flatPlateRegime)
    (noSeparation :
      ¬context.framework.separationExpectedAt
        context.framework.flatPlateFlow context.framework.flatPlateRegime)
    (calculation : context.framework.SimilarityReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flatPlateSimilarity := by
  have setup : context.framework.FlatPlateSetup :=
    ⟨plateParallel, zeroPressure, noSeparation⟩
  have setupClaim := atomClaim context .plateSetup .flatPlateSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .similarityCalculation
    .similarityReductionCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds similarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom similarityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePlateSetup, .supplySimilarityCalculation, .deriveSimilarityResult,
        .deriveSimilarityFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePlateSetup
        .plateSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySimilarityCalculation
        .similarityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveSimilarityResult
        [.reductionResult, .plateSetup, .similarityCalculation]
          .similarityResult .establishedFlatPlateSimilarity
          (by decide) (by rfl)
      intro premises
      have selectedReduction := atomOfPremiseIn context premises
        .reductionResult .establishedThinLayerReduction (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .plateSetup .flatPlateSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .similarityCalculation .similarityReductionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.flat_plate_symmetry_and_similarity_establish_profile_equation
          selectedReduction selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveSimilarityFormula
        [.similarityResult] .similarityFormula
          .printedFlatPlateBoundaryValueProblem (by decide) (by rfl)
      intro premises
      have selectedSimilarity := atomOfPremiseIn context premises
        .similarityResult .establishedFlatPlateSimilarity
          (by simp) (by rfl)
      exact context.framework
        |>.established_flat_plate_similarity_retains_printed_boundary_value_problem
          selectedSimilarity
  exact
    certifyRoute context .flatPlateSimilarity similarityRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem flat_plate_drag_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .flatPlateSimilarity)
    (matching : context.framework.ProfileMatchingCalculation)
    (drag : context.framework.FlatPlateDragCalculation)
    (scope : context.framework.FlatPlateScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .flatPlateDrag := by
  have matchingClaim := atomClaim context .matchingCalculation
    .profileMatchingCalculation (by rfl) matching
  have dragClaim := atomClaim context .dragCalculation
    .flatPlateDragCalculation (by rfl) drag
  have scopeClaim := atomClaim context .plateScope .flatPlateScope
    (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds flatPlateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.flatPlateSimilarity, .thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact similarityCertificate
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom flatPlateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMatchingCalculation, .supplyDragCalculation,
        .deriveDragFormula, .retainPlateScope, .derivePlateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMatchingCalculation
        .matchingCalculation (by decide) matchingClaim
    · exact certifyPremiseFreeStep context .supplyDragCalculation
        .dragCalculation (by decide) dragClaim
    · apply certifyPremiseAwareAtomStep context .deriveDragFormula
        [.similarityResult, .matchingCalculation, .dragCalculation]
          .dragFormula .printedFlatPlateDragFormula (by decide) (by rfl)
      intro premises
      have selectedSimilarity := atomOfPremiseIn context premises
        .similarityResult .establishedFlatPlateSimilarity
          (by simp) (by rfl)
      have selectedMatching := atomOfPremiseIn context premises
        .matchingCalculation .profileMatchingCalculation (by simp) (by rfl)
      have selectedDrag := atomOfPremiseIn context premises
        .dragCalculation .flatPlateDragCalculation (by simp) (by rfl)
      exact context.framework
        |>.flat_plate_drag_calculation_retains_source_formula
          selectedSimilarity selectedMatching selectedDrag
    · exact certifyPremiseFreeStep context .retainPlateScope
        .plateScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .derivePlateResult
        [.similarityResult, .matchingCalculation, .dragCalculation,
          .dragFormula, .plateScope] .plateResult .establishedFlatPlateResult
          (by decide) (by rfl)
      intro premises
      have selectedSimilarity := atomOfPremiseIn context premises
        .similarityResult .establishedFlatPlateSimilarity
          (by simp) (by rfl)
      have selectedMatching := atomOfPremiseIn context premises
        .matchingCalculation .profileMatchingCalculation (by simp) (by rfl)
      have selectedDrag := atomOfPremiseIn context premises
        .dragCalculation .flatPlateDragCalculation (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .dragFormula .printedFlatPlateDragFormula (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .plateScope .flatPlateScope (by simp) (by rfl)
      exact context.framework
        |>.matched_expansions_and_bounded_constant_establish_flat_plate_drag
          selectedSimilarity selectedMatching selectedDrag selectedFormula
            selectedScope
  exact
    certifyRoute context .flatPlateDrag flatPlateRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem flat_plate_drag_route_recovers_source_formula
    (context : SemanticContext T)
    (similarity : context.framework.EstablishedFlatPlateSimilarity)
    (matching : context.framework.ProfileMatchingCalculation)
    (drag : context.framework.FlatPlateDragCalculation) :
    context.interpretAtom .printedFlatPlateDragFormula := by
  exact context.framework
    |>.flat_plate_drag_calculation_retains_source_formula
      similarity matching drag

theorem steady_separation_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (mechanismCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separationMechanism)
    (calculation : context.framework.SteadySeparationCalculation)
    (scope : context.framework.SteadySeparationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .steadySeparation := by
  have calculationClaim := atomClaim context .steadyCalculation
    .steadySeparationCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .steadyScope .steadySeparationScope
    (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds steadyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.separationMechanism, .thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact mechanismCertificate
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom steadyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySteadyCalculation, .retainSteadyScope, .deriveSteadyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySteadyCalculation
        .steadyCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainSteadyScope
        .steadyScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveSteadyResult
        [.mechanismResult, .steadyCalculation, .steadyScope]
          .steadyResult .establishedSteadySeparation (by decide) (by rfl)
      intro premises
      have selectedMechanism := atomOfPremiseIn context premises
        .mechanismResult .establishedSeparationMechanism (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .steadyCalculation .steadySeparationCalculation (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .steadyScope .steadySeparationScope (by simp) (by rfl)
      exact context.framework
        |>.truncated_pressure_route_establishes_qualified_steady_separation
          selectedMechanism selectedCalculation selectedScope
  exact
    certifyRoute context .steadySeparation steadyRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem impulsive_start_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (calculation : context.framework.ImpulsiveStartCalculation)
    (scope : context.framework.ImpulsiveStartScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .impulsiveStart := by
  have calculationClaim := atomClaim context .impulsiveCalculation
    .impulsiveStartCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .impulsiveScope .impulsiveStartScope
    (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds impulsiveRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom impulsiveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyImpulsiveCalculation, .retainImpulsiveScope,
        .deriveImpulsiveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyImpulsiveCalculation
        .impulsiveCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainImpulsiveScope
        .impulsiveScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveImpulsiveResult
        [.reductionResult, .impulsiveCalculation, .impulsiveScope]
          .impulsiveResult .establishedImpulsiveStart (by decide) (by rfl)
      intro premises
      have selectedReduction := atomOfPremiseIn context premises
        .reductionResult .establishedThinLayerReduction (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .impulsiveCalculation .impulsiveStartCalculation
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .impulsiveScope .impulsiveStartScope (by simp) (by rfl)
      exact context.framework
        |>.diffusion_then_convection_establishes_impulsive_onset_only
          selectedReduction selectedCalculation selectedScope
  exact
    certifyRoute context .impulsiveStart impulsiveRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem accelerated_start_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (impulsiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .impulsiveStart)
    (calculation : context.framework.AcceleratedStartCalculation)
    (assessment : context.framework.AcceleratedApproximationAssessment)
    (notAllSeries :
      ¬context.framework.allSeriesConvergeAt
        context.framework.acceleratedStartRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .acceleratedStart := by
  have calculationClaim := atomClaim context .acceleratedCalculation
    .acceleratedStartCalculation (by rfl) calculation
  have assessmentClaim := atomClaim context .accelerationAssessment
    .acceleratedApproximationAssessment (by rfl) assessment
  have convergenceClaim := atomClaim context .convergenceScope
    .seriesConvergenceNonclaim (by rfl) notAllSeries
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds acceleratedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.impulsiveStart, .thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact impulsiveCertificate
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom acceleratedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyAcceleratedCalculation, .assessAcceleratedApproximation,
        .retainSeriesConvergenceScope, .assembleAcceleratedScope,
        .deriveAcceleratedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyAcceleratedCalculation
        .acceleratedCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .assessAcceleratedApproximation
        .accelerationAssessment
          (by decide) assessmentClaim
    · exact certifyPremiseFreeStep context .retainSeriesConvergenceScope
        .convergenceScope
          (by decide) convergenceClaim
    · apply certifyPremiseAwareAtomStep context .assembleAcceleratedScope
        [.accelerationAssessment, .convergenceScope] .acceleratedScope
          .acceleratedStartScope (by decide) (by rfl)
      intro premises
      have selectedAssessment := atomOfPremiseIn context premises
        .accelerationAssessment .acceleratedApproximationAssessment
          (by simp) (by rfl)
      have selectedConvergence := atomOfPremiseIn context premises
        .convergenceScope .seriesConvergenceNonclaim (by simp) (by rfl)
      exact ⟨selectedAssessment, selectedConvergence⟩
    · apply certifyPremiseAwareAtomStep context .deriveAcceleratedResult
        [.impulsiveResult, .acceleratedCalculation, .acceleratedScope]
          .acceleratedResult .establishedAcceleratedStart
          (by decide) (by rfl)
      intro premises
      have selectedImpulsive := atomOfPremiseIn context premises
        .impulsiveResult .establishedImpulsiveStart (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .acceleratedCalculation .acceleratedStartCalculation
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .acceleratedScope .acceleratedStartScope (by simp) (by rfl)
      exact context.framework
        |>.physical_restart_and_green_correction_establish_accelerated_onset
          selectedImpulsive selectedCalculation selectedScope
  exact
    certifyRoute context .acceleratedStart acceleratedRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem cylinder_applications_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (mechanismCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separationMechanism)
    (steadyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .steadySeparation)
    (impulsiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .impulsiveStart)
    (acceleratedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .acceleratedStart)
    (calculation : context.framework.CylinderApplicationCalculation)
    (scope : context.framework.CylinderApplicationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cylinderApplications := by
  have calculationClaim := atomClaim context .cylinderCalculation
    .cylinderApplicationCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .cylinderScope
    .cylinderApplicationScope (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds cylinderRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.steadySeparation, .impulsiveStart, .acceleratedStart,
        .separationMechanism, .thinLayerReduction, .smallFrictionProgram]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact steadyCertificate
    · exact impulsiveCertificate
    · exact acceleratedCertificate
    · exact mechanismCertificate
    · exact reductionCertificate
    · exact programCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom cylinderRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCylinderCalculation, .retainCylinderScope,
        .deriveCylinderResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCylinderCalculation
        .cylinderCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainCylinderScope
        .cylinderScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveCylinderResult
        [.steadyResult, .impulsiveResult, .acceleratedResult,
          .cylinderCalculation, .cylinderScope]
          .cylinderResult .establishedCylinderApplications
          (by decide) (by rfl)
      intro premises
      have selectedSteady := atomOfPremiseIn context premises
        .steadyResult .establishedSteadySeparation (by simp) (by rfl)
      have selectedImpulsive := atomOfPremiseIn context premises
        .impulsiveResult .establishedImpulsiveStart (by simp) (by rfl)
      have selectedAccelerated := atomOfPremiseIn context premises
        .acceleratedResult .establishedAcceleratedStart
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .cylinderCalculation .cylinderApplicationCalculation
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .cylinderScope .cylinderApplicationScope (by simp) (by rfl)
      exact context.framework
        |>.steady_and_unsteady_routes_establish_qualified_cylinder_applications
          selectedSteady selectedImpulsive selectedAccelerated
            selectedCalculation selectedScope
  exact
    certifyRoute context .cylinderApplications cylinderRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (programCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallFrictionProgram)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thinLayerReduction)
    (mechanismCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separationMechanism)
    (similarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .flatPlateSimilarity)
    (plateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .flatPlateDrag)
    (steadyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .steadySeparation)
    (impulsiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .impulsiveStart)
    (acceleratedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .acceleratedStart)
    (cylinderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cylinderApplications)
    (scope : context.framework.EpistemicScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have scopeClaim := atomClaim context .epistemicScope
    .epistemicScopeAssessment (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.smallFrictionProgram, .thinLayerReduction, .separationMechanism,
        .flatPlateSimilarity, .flatPlateDrag, .steadySeparation,
        .impulsiveStart, .acceleratedStart, .cylinderApplications]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact programCertificate
    · exact reductionCertificate
    · exact mechanismCertificate
    · exact similarityCertificate
    · exact plateCertificate
    · exact steadyCertificate
    · exact impulsiveCertificate
    · exact acceleratedCertificate
    · exact cylinderCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult, .retainEpistemicScope,
        .deriveQualifiedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareAtomStep context .assembleCompleteResult
        [.programResult, .reductionResult, .mechanismResult,
          .similarityResult, .plateResult, .steadyResult, .impulsiveResult,
          .acceleratedResult, .cylinderResult]
          .completeResult .completePaperResult (by decide) (by rfl)
      intro premises
      have selectedProgram := atomOfPremiseIn context premises
        .programResult .establishedSmallFrictionProgram (by simp) (by rfl)
      have selectedReduction := atomOfPremiseIn context premises
        .reductionResult .establishedThinLayerReduction (by simp) (by rfl)
      have selectedMechanism := atomOfPremiseIn context premises
        .mechanismResult .establishedSeparationMechanism (by simp) (by rfl)
      have selectedSimilarity := atomOfPremiseIn context premises
        .similarityResult .establishedFlatPlateSimilarity
          (by simp) (by rfl)
      have selectedPlate := atomOfPremiseIn context premises
        .plateResult .establishedFlatPlateResult (by simp) (by rfl)
      have selectedSteady := atomOfPremiseIn context premises
        .steadyResult .establishedSteadySeparation (by simp) (by rfl)
      have selectedImpulsive := atomOfPremiseIn context premises
        .impulsiveResult .establishedImpulsiveStart (by simp) (by rfl)
      have selectedAccelerated := atomOfPremiseIn context premises
        .acceleratedResult .establishedAcceleratedStart
          (by simp) (by rfl)
      have selectedCylinder := atomOfPremiseIn context premises
        .cylinderResult .establishedCylinderApplications
          (by simp) (by rfl)
      exact context.framework
        |>.independent_calculation_routes_establish_complete_blasius_argument
          selectedProgram selectedReduction selectedMechanism
            selectedSimilarity selectedPlate selectedSteady
              selectedImpulsive selectedAccelerated selectedCylinder
    · exact certifyPremiseFreeStep context .retainEpistemicScope
        .epistemicScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveQualifiedResult
        [.completeResult, .epistemicScope] .qualifiedResult
          .qualifiedCompletePaperResult (by decide) (by rfl)
      intro premises
      have selectedComplete := atomOfPremiseIn context premises
        .completeResult .completePaperResult (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .epistemicScope .epistemicScopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.complete_result_preserves_derivations_approximations_and_open_scope
          selectedComplete selectedScope
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Blasius route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (problemSetup : context.framework.ProblemSetup)
    (inheritedCalculation :
      context.framework.InheritedSmallFrictionCalculation)
    (reductionCalculation :
      context.framework.ThinLayerReductionCalculation)
    (mechanismCalculation :
      context.framework.SeparationMechanismCalculation)
    (mechanismScope : context.framework.SeparationMechanismScope)
    (plateParallel :
      context.framework.plateParallelToStreamAt
        context.framework.flatPlate context.framework.flatPlateRegime)
    (zeroPressure :
      context.framework.pressureGradientZeroAt
        context.framework.flatPlatePressureProfile
          context.framework.flatPlateRegime)
    (noPlateSeparation :
      ¬context.framework.separationExpectedAt
        context.framework.flatPlateFlow context.framework.flatPlateRegime)
    (similarityCalculation :
      context.framework.SimilarityReductionCalculation)
    (matchingCalculation : context.framework.ProfileMatchingCalculation)
    (dragCalculation : context.framework.FlatPlateDragCalculation)
    (plateScope : context.framework.FlatPlateScope)
    (steadyCalculation : context.framework.SteadySeparationCalculation)
    (steadyScope : context.framework.SteadySeparationScope)
    (impulsiveCalculation : context.framework.ImpulsiveStartCalculation)
    (impulsiveScope : context.framework.ImpulsiveStartScope)
    (acceleratedCalculation :
      context.framework.AcceleratedStartCalculation)
    (acceleratedAssessment :
      context.framework.AcceleratedApproximationAssessment)
    (notAllSeries :
      ¬context.framework.allSeriesConvergeAt
        context.framework.acceleratedStartRegime)
    (cylinderCalculation :
      context.framework.CylinderApplicationCalculation)
    (cylinderScope : context.framework.CylinderApplicationScope)
    (epistemicScope : context.framework.EpistemicScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have programCertificate :=
    small_friction_program_route_is_semantically_realized
      context problemSetup inheritedCalculation
  have reductionCertificate :=
    thin_layer_reduction_route_is_semantically_realized
      context programCertificate reductionCalculation
  have mechanismCertificate :=
    separation_mechanism_route_is_semantically_realized
      context programCertificate reductionCertificate
        mechanismCalculation mechanismScope
  have similarityCertificate :=
    flat_plate_similarity_route_is_semantically_realized
      context programCertificate reductionCertificate
        plateParallel zeroPressure noPlateSeparation similarityCalculation
  have plateCertificate :=
    flat_plate_drag_route_is_semantically_realized
      context programCertificate reductionCertificate similarityCertificate
        matchingCalculation dragCalculation plateScope
  have steadyCertificate :=
    steady_separation_route_is_semantically_realized
      context programCertificate reductionCertificate mechanismCertificate
        steadyCalculation steadyScope
  have impulsiveCertificate :=
    impulsive_start_route_is_semantically_realized
      context programCertificate reductionCertificate
        impulsiveCalculation impulsiveScope
  have acceleratedCertificate :=
    accelerated_start_route_is_semantically_realized
      context programCertificate reductionCertificate impulsiveCertificate
        acceleratedCalculation acceleratedAssessment notAllSeries
  have cylinderCertificate :=
    cylinder_applications_route_is_semantically_realized
      context programCertificate reductionCertificate mechanismCertificate
        steadyCertificate impulsiveCertificate acceleratedCertificate
          cylinderCalculation cylinderScope
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context programCertificate reductionCertificate mechanismCertificate
        similarityCertificate plateCertificate steadyCertificate
          impulsiveCertificate acceleratedCertificate cylinderCertificate
            epistemicScope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact programCertificate
  · exact reductionCertificate
  · exact mechanismCertificate
  · exact similarityCertificate
  · exact plateCertificate
  · exact steadyCertificate
  · exact impulsiveCertificate
  · exact acceleratedCertificate
  · exact cylinderCertificate
  · exact completeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (problemSetup : context.framework.ProblemSetup)
    (inheritedCalculation :
      context.framework.InheritedSmallFrictionCalculation)
    (reductionCalculation :
      context.framework.ThinLayerReductionCalculation)
    (mechanismCalculation :
      context.framework.SeparationMechanismCalculation)
    (mechanismScope : context.framework.SeparationMechanismScope)
    (plateParallel :
      context.framework.plateParallelToStreamAt
        context.framework.flatPlate context.framework.flatPlateRegime)
    (zeroPressure :
      context.framework.pressureGradientZeroAt
        context.framework.flatPlatePressureProfile
          context.framework.flatPlateRegime)
    (noPlateSeparation :
      ¬context.framework.separationExpectedAt
        context.framework.flatPlateFlow context.framework.flatPlateRegime)
    (similarityCalculation :
      context.framework.SimilarityReductionCalculation)
    (matchingCalculation : context.framework.ProfileMatchingCalculation)
    (dragCalculation : context.framework.FlatPlateDragCalculation)
    (plateScope : context.framework.FlatPlateScope)
    (steadyCalculation : context.framework.SteadySeparationCalculation)
    (steadyScope : context.framework.SteadySeparationScope)
    (impulsiveCalculation : context.framework.ImpulsiveStartCalculation)
    (impulsiveScope : context.framework.ImpulsiveStartScope)
    (acceleratedCalculation :
      context.framework.AcceleratedStartCalculation)
    (acceleratedAssessment :
      context.framework.AcceleratedApproximationAssessment)
    (notAllSeries :
      ¬context.framework.allSeriesConvergeAt
        context.framework.acceleratedStartRegime)
    (cylinderCalculation :
      context.framework.CylinderApplicationCalculation)
    (cylinderScope : context.framework.CylinderApplicationScope)
    (epistemicScope : context.framework.EpistemicScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context problemSetup
      inheritedCalculation reductionCalculation mechanismCalculation
        mechanismScope plateParallel zeroPressure noPlateSeparation
          similarityCalculation matchingCalculation dragCalculation
            plateScope steadyCalculation steadyScope impulsiveCalculation
              impulsiveScope acceleratedCalculation acceleratedAssessment
                notAllSeries cylinderCalculation cylinderScope
                  epistemicScope
  intro routeId
  cases routeId with
  | smallFrictionProgram =>
      exact routesCertified .smallFrictionProgram (by native_decide)
  | thinLayerReduction =>
      exact routesCertified .thinLayerReduction (by native_decide)
  | separationMechanism =>
      exact routesCertified .separationMechanism (by native_decide)
  | flatPlateSimilarity =>
      exact routesCertified .flatPlateSimilarity (by native_decide)
  | flatPlateDrag =>
      exact routesCertified .flatPlateDrag (by native_decide)
  | steadySeparation =>
      exact routesCertified .steadySeparation (by native_decide)
  | impulsiveStart =>
      exact routesCertified .impulsiveStart (by native_decide)
  | acceleratedStart =>
      exact routesCertified .acceleratedStart (by native_decide)
  | cylinderApplications =>
      exact routesCertified .cylinderApplications (by native_decide)
  | completeAssessment =>
      exact routesCertified .completeAssessment (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Blasius1908
