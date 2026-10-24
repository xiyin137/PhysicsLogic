import PhysicsLogic.Papers.Hawking1975
import PhysicsLogic.Papers.Hawking1975.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Hawking 1975

Every source-map atom is interpreted by Hawking's paper-local collapse
semantics, and every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hawking1975

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : HawkingTypes) where
  framework : CollapseFramework T

namespace SemanticContext

variable {T : HawkingTypes}

open CollapseFramework

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .semiclassicalSetup => context.framework.SemiclassicalSetup
  | .semiclassicalCalculation => context.framework.SemiclassicalCalculation
  | .semiclassicalResult => context.framework.SemiclassicalResult
  | .collapseSetup => context.framework.CollapseSetup
  | .bogoliubovCalculation => context.framework.BogoliubovCalculation
  | .particleInterpretation => context.framework.ParticleInterpretation
  | .particleCreationResult => context.framework.ParticleCreationResult
  | .particleContentInterpretation =>
      context.framework.ParticleContentInterpretationBridge
  | .particleContentRelativity =>
      context.framework.ParticleContentRelativityResult
  | .thermalSetup => context.framework.ThermalSetup
  | .thermalCalculation => context.framework.ThermalCalculation
  | .thermalFormula =>
      context.framework.EquationsTwoSixteenThroughTwentyNineThermalFormulaAt
  | .thermalResult => context.framework.ThermalResult
  | .speciesSetup => context.framework.SpeciesSetup
  | .speciesCalculation => context.framework.SpeciesCalculation
  | .speciesResult => context.framework.SpeciesResult
  | .rotationChargeSetup => context.framework.RotationChargeSetup
  | .rotationChargeCalculation => context.framework.RotationChargeCalculation
  | .rotationChargeResult => context.framework.RotationChargeResult
  | .heuristicPictureSetup => context.framework.HeuristicPictureSetup
  | .heuristicQualification =>
      context.framework.heuristicPairPictureNotMathematicalJustification
        context.framework.eventHorizon
  | .heuristicPictureResult => context.framework.HeuristicPictureResult
  | .backreactionSetup => context.framework.BackreactionSetup
  | .backreactionCalculation => context.framework.BackreactionCalculation
  | .backreactionResult => context.framework.BackreactionResult
  | .evaporationSetup => context.framework.EvaporationSetup
  | .evaporationCalculation => context.framework.EvaporationCalculation
  | .evaporationResult => context.framework.EvaporationResult
  | .thermodynamicSetup => context.framework.ThermodynamicSetup
  | .thermodynamicInterpretation =>
      context.framework.ThermodynamicInterpretation
  | .thermalEntropyCompensationBridge =>
      context.framework.ThermalEntropyCompensationBridge
  | .sharedGeneralizedEntropyConclusionBridge =>
      context.framework.SharedGeneralizedEntropyConclusionBridge
  | .thermodynamicResult => context.framework.ThermodynamicResult
  | .endpointSetup => context.framework.EndpointSetup
  | .endpointExpectation => context.framework.EndpointExpectation
  | .endpointAssessment => context.framework.EndpointAssessment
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

theorem semiclassical_validity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SemiclassicalSetup)
    (calculation : context.framework.SemiclassicalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .semiclassicalValidity := by
  have setupClaim :=
    atomClaim context .semiclassicalSetup .semiclassicalSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .semiclassicalCalculation .semiclassicalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom semiclassicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSemiclassicalSetup, .supplySemiclassicalCalculation,
        .deriveSemiclassicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSemiclassicalSetup
        .semiclassicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySemiclassicalCalculation
        .semiclassicalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveSemiclassicalResult
        [.semiclassicalSetup, .semiclassicalCalculation]
        .semiclassicalResult .semiclassicalResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .semiclassicalSetup .semiclassicalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .semiclassicalCalculation .semiclassicalCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.curvature_scale_controls_the_semiclassical_approximation
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds semiclassicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .semiclassicalValidity semiclassicalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem collapse_bogoliubov_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (setup : context.framework.CollapseSetup)
    (calculation : context.framework.BogoliubovCalculation)
    (interpretation : context.framework.ParticleInterpretation)
    (particleContentBridge :
      context.framework.ParticleContentInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collapseBogoliubovCreation := by
  have setupClaim :=
    atomClaim context .collapseSetup .collapseSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .bogoliubovCalculation .bogoliubovCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .particleInterpretation .particleInterpretation
      (by rfl) interpretation
  have bridgeClaim :=
    atomClaim context .particleContentInterpretation
      .particleContentInterpretation (by rfl) particleContentBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom collapseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCollapseSetup, .supplyBogoliubovCalculation,
        .stateParticleInterpretation, .interpretParticleCreation,
        .stateParticleContentInterpretation,
        .deriveParticleContentRelativity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCollapseSetup
        .collapseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBogoliubovCalculation
        .bogoliubovCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateParticleInterpretation
        .particleInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .interpretParticleCreation
        [.semiclassicalResult, .collapseSetup, .bogoliubovCalculation,
          .particleInterpretation]
        .creationResult .particleCreationResult (by decide) (by rfl)
      intro premises
      have selectedSemiclassical := atomOfPremiseIn context premises
        .semiclassicalResult .semiclassicalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises .collapseSetup
        .collapseSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .bogoliubovCalculation .bogoliubovCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .particleInterpretation .particleInterpretation (by simp) (by rfl)
      exact context.framework
        |>.collapse_bogoliubov_mixing_creates_outgoing_particles
          selectedSemiclassical selectedSetup selectedCalculation
            selectedInterpretation
    · exact certifyPremiseFreeStep context
        .stateParticleContentInterpretation
        .particleContentInterpretation (by decide) bridgeClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveParticleContentRelativity
        [.collapseSetup, .creationResult, .particleContentInterpretation]
        .particleContentRelativity .particleContentRelativity
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises .collapseSetup
        .collapseSetup (by simp) (by rfl)
      have selectedCreation := atomOfPremiseIn context premises
        .creationResult .particleCreationResult (by simp) (by rfl)
      have selectedBridge := atomOfPremiseIn context premises
        .particleContentInterpretation .particleContentInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.collapse_result_establishes_particle_content_relativity
          selectedSetup selectedCreation selectedBridge
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds collapseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact semiclassical
  exact certifyRoute context .collapseBogoliubovCreation collapseRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem late_time_thermality_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (setup : context.framework.ThermalSetup)
    (calculation : context.framework.ThermalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lateTimeThermality := by
  have setupClaim :=
    atomClaim context .thermalSetup .thermalSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .thermalCalculation .thermalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom thermalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermalSetup, .supplyThermalCalculation,
        .deriveThermalFormula, .deriveThermalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThermalSetup
        .thermalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyThermalCalculation
        .thermalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveThermalFormula
        [.creationResult, .thermalSetup, .thermalCalculation]
        .thermalFormula .thermalFormula (by decide) (by rfl)
      intro premises
      have selectedCreation := atomOfPremiseIn context premises
        .creationResult .particleCreationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises .thermalSetup
        .thermalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .thermalCalculation .thermalCalculation (by simp) (by rfl)
      exact context.framework
        |>.thermal_calculation_retains_complete_ray_trace_and_thermal_formula
          selectedCreation selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveThermalResult
        [.creationResult, .thermalSetup, .thermalCalculation,
          .thermalFormula]
        .thermalResult .thermalResult (by decide) (by rfl)
      intro premises
      have selectedCreation := atomOfPremiseIn context premises
        .creationResult .particleCreationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises .thermalSetup
        .thermalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .thermalCalculation .thermalCalculation (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .thermalFormula .thermalFormula (by simp) (by rfl)
      exact context.framework
        |>.horizon_ray_tracing_gives_universal_late_time_thermality
          selectedCreation selectedSetup selectedFormula selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.collapseBogoliubovCreation, .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .lateTimeThermality thermalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem spin_mass_extensions_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (setup : context.framework.SpeciesSetup)
    (calculation : context.framework.SpeciesCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinMassExtensions := by
  have setupClaim :=
    atomClaim context .speciesSetup .speciesSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .speciesCalculation .speciesCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom speciesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpeciesSetup, .supplySpeciesCalculation, .deriveSpeciesResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpeciesSetup
        .speciesSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySpeciesCalculation
        .speciesCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveSpeciesResult
        [.thermalResult, .speciesSetup, .speciesCalculation]
        .speciesResult .speciesResult (by decide) (by rfl)
      intro premises
      have selectedThermal := atomOfPremiseIn context premises
        .thermalResult .thermalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises .speciesSetup
        .speciesSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .speciesCalculation .speciesCalculation (by simp) (by rfl)
      exact context.framework
        |>.spin_statistics_and_rest_mass_extend_the_thermal_result
          selectedThermal selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds speciesRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lateTimeThermality, .collapseBogoliubovCreation,
          .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact thermal
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .spinMassExtensions speciesRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem angular_momentum_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (setup : context.framework.RotationChargeSetup)
    (calculation : context.framework.RotationChargeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularMomentumAndCharge := by
  have setupClaim :=
    atomClaim context .rotationSetup .rotationChargeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .rotationCalculation .rotationChargeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom rotationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRotationSetup, .supplyRotationCalculation,
        .deriveRotationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRotationSetup
        .rotationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRotationCalculation
        .rotationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveRotationResult
        [.thermalResult, .rotationSetup, .rotationCalculation]
        .rotationResult .rotationChargeResult (by decide) (by rfl)
      intro premises
      have selectedThermal := atomOfPremiseIn context premises
        .thermalResult .thermalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises .rotationSetup
        .rotationChargeSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .rotationCalculation .rotationChargeCalculation (by simp) (by rfl)
      exact context.framework
        |>.angular_momentum_and_charge_shift_the_emission_spectrum
          selectedThermal selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rotationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lateTimeThermality, .collapseBogoliubovCreation,
          .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact thermal
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .angularMomentumAndCharge rotationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem heuristic_pair_picture_route_is_semantically_realized
    (context : SemanticContext T)
    (picture : context.framework.HeuristicPictureSetup)
    (qualification :
      context.framework.heuristicPairPictureNotMathematicalJustification
        context.framework.eventHorizon) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heuristicPairPicture := by
  have setupClaim :=
    atomClaim context .heuristicSetup .heuristicPictureSetup
      (by rfl) picture
  have qualificationClaim :=
    atomClaim context .heuristicQualification .heuristicQualification
      (by rfl) qualification
  have stepsSound :
      argument.StepsSound context.interpretAtom heuristicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHeuristicPicture, .stateHeuristicQualification,
        .qualifyHeuristicPicture]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHeuristicPicture
        .heuristicSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateHeuristicQualification
        .heuristicQualification (by decide) qualificationClaim
    · apply certifyPremiseAwareAtomStep context .qualifyHeuristicPicture
        [.heuristicSetup, .heuristicQualification]
        .heuristicResult .heuristicPictureResult (by decide) (by rfl)
      intro premises
      have selectedPicture := atomOfPremiseIn context premises
        .heuristicSetup .heuristicPictureSetup (by simp) (by rfl)
      have selectedQualification := atomOfPremiseIn context premises
        .heuristicQualification .heuristicQualification (by simp) (by rfl)
      exact context.framework
        |>.virtual_pair_tunnelling_is_a_heuristic_picture_not_the_derivation
          selectedPicture selectedQualification
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds heuristicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .heuristicPairPicture heuristicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem renormalized_backreaction_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (setup : context.framework.BackreactionSetup)
    (calculation : context.framework.BackreactionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .renormalizedBackreaction := by
  have setupClaim :=
    atomClaim context .backreactionSetup .backreactionSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .backreactionCalculation .backreactionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom backreactionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBackreactionSetup, .supplyBackreactionCalculation,
        .deriveBackreactionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBackreactionSetup
        .backreactionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBackreactionCalculation
        .backreactionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBackreactionResult
        [.thermalResult, .backreactionSetup, .backreactionCalculation]
        .backreactionResult .backreactionResult (by decide) (by rfl)
      intro premises
      have selectedThermal := atomOfPremiseIn context premises
        .thermalResult .thermalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .backreactionSetup .backreactionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .backreactionCalculation .backreactionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.conserved_integrated_flux_gives_negative_horizon_energy
          selectedThermal selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds backreactionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lateTimeThermality, .collapseBogoliubovCreation,
          .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact thermal
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .renormalizedBackreaction backreactionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem quasi_stationary_evaporation_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (backreaction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedBackreaction)
    (setup : context.framework.EvaporationSetup)
    (calculation : context.framework.EvaporationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiStationaryEvaporation := by
  have setupClaim :=
    atomClaim context .evaporationSetup .evaporationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .evaporationCalculation .evaporationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom evaporationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEvaporationSetup, .supplyEvaporationCalculation,
        .deriveEvaporationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEvaporationSetup
        .evaporationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEvaporationCalculation
        .evaporationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveEvaporationResult
        [.backreactionResult, .evaporationSetup, .evaporationCalculation]
        .evaporationResult .evaporationResult (by decide) (by rfl)
      intro premises
      have selectedBackreaction := atomOfPremiseIn context premises
        .backreactionResult .backreactionResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .evaporationSetup .evaporationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .evaporationCalculation .evaporationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.quasi_stationary_backreaction_drives_evaporation_to_planck_breakdown
          selectedBackreaction selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evaporationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.renormalizedBackreaction, .lateTimeThermality,
          .collapseBogoliubovCreation, .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact backreaction
    · exact thermal
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .quasiStationaryEvaporation evaporationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem black_hole_thermodynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (setup : context.framework.ThermodynamicSetup)
    (interpretation : context.framework.ThermodynamicInterpretation)
    (compensationBridge :
      context.framework.ThermalEntropyCompensationBridge)
    (conclusionBridge :
      context.framework.SharedGeneralizedEntropyConclusionBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blackHoleThermodynamics := by
  have setupClaim :=
    atomClaim context .thermodynamicSetup .thermodynamicSetup (by rfl) setup
  have interpretationClaim :=
    atomClaim context .thermodynamicInterpretation
      .thermodynamicInterpretation (by rfl) interpretation
  have compensationClaim :=
    atomClaim context .thermodynamicCompensationBridge
      .thermalEntropyCompensationBridge (by rfl) compensationBridge
  have conclusionClaim :=
    atomClaim context .thermodynamicConclusionBridge
      .sharedGeneralizedEntropyConclusionBridge (by rfl) conclusionBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom thermodynamicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermodynamicSetup, .interpretThermodynamics,
        .supplyThermodynamicCompensationBridge,
        .supplyThermodynamicConclusionBridge, .deriveThermodynamicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThermodynamicSetup
        .thermodynamicSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .interpretThermodynamics
        .thermodynamicInterpretation (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context
        .supplyThermodynamicCompensationBridge
        .thermodynamicCompensationBridge (by decide) compensationClaim
    · exact certifyPremiseFreeStep context
        .supplyThermodynamicConclusionBridge
        .thermodynamicConclusionBridge (by decide) conclusionClaim
    · apply certifyPremiseAwareAtomStep context .deriveThermodynamicResult
        [.thermalResult, .thermodynamicSetup, .thermodynamicInterpretation,
          .thermodynamicCompensationBridge, .thermodynamicConclusionBridge]
        .thermodynamicResult .thermodynamicResult (by decide) (by rfl)
      intro premises
      have selectedThermal := atomOfPremiseIn context premises
        .thermalResult .thermalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .thermodynamicSetup .thermodynamicSetup (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .thermodynamicInterpretation .thermodynamicInterpretation
          (by simp) (by rfl)
      have selectedCompensation := atomOfPremiseIn context premises
        .thermodynamicCompensationBridge .thermalEntropyCompensationBridge
          (by simp) (by rfl)
      have selectedConclusion := atomOfPremiseIn context premises
        .thermodynamicConclusionBridge
          .sharedGeneralizedEntropyConclusionBridge (by simp) (by rfl)
      exact context.framework
        |>.thermal_emission_supports_black_hole_entropy_and_generalized_second_law
          selectedThermal selectedSetup selectedInterpretation
            selectedCompensation selectedConclusion
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lateTimeThermality, .collapseBogoliubovCreation,
          .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact thermal
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .blackHoleThermodynamics thermodynamicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem qualified_endpoint_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (backreaction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedBackreaction)
    (evaporation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiStationaryEvaporation)
    (setup : context.framework.EndpointSetup)
    (expectation : context.framework.EndpointExpectation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedEndpoint := by
  have setupClaim :=
    atomClaim context .endpointSetup .endpointSetup (by rfl) setup
  have expectationClaim :=
    atomClaim context .endpointExpectation .endpointExpectation
      (by rfl) expectation
  have stepsSound :
      argument.StepsSound context.interpretAtom endpointRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEndpointSetup, .stateEndpointExpectation,
        .deriveEndpointAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEndpointSetup
        .endpointSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateEndpointExpectation
        .endpointExpectation (by decide) expectationClaim
    · apply certifyPremiseAwareAtomStep context .deriveEndpointAssessment
        [.evaporationResult, .endpointSetup, .endpointExpectation]
        .endpointAssessment .endpointAssessment (by decide) (by rfl)
      intro premises
      have selectedEvaporation := atomOfPremiseIn context premises
        .evaporationResult .evaporationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .endpointSetup .endpointSetup (by simp) (by rfl)
      have selectedExpectation := atomOfPremiseIn context premises
        .endpointExpectation .endpointExpectation (by simp) (by rfl)
      exact context.framework
        |>.planck_scale_endpoint_remains_a_qualified_expectation
          selectedEvaporation selectedSetup selectedExpectation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds endpointRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.quasiStationaryEvaporation, .renormalizedBackreaction,
          .lateTimeThermality, .collapseBogoliubovCreation,
          .semiclassicalValidity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact evaporation
    · exact backreaction
    · exact thermal
    · exact collapse
    · exact semiclassical
  exact certifyRoute context .qualifiedEndpoint endpointRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (semiclassical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semiclassicalValidity)
    (collapse :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collapseBogoliubovCreation)
    (thermal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lateTimeThermality)
    (species :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinMassExtensions)
    (rotation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angularMomentumAndCharge)
    (heuristic :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heuristicPairPicture)
    (backreaction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .renormalizedBackreaction)
    (evaporation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quasiStationaryEvaporation)
    (thermodynamics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .blackHoleThermodynamics)
    (endpoint :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedEndpoint) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.semiclassicalResult, .creationResult, .particleContentRelativity,
        .thermalResult, .speciesResult, .rotationResult, .heuristicResult,
        .backreactionResult, .evaporationResult, .thermodynamicResult,
        .endpointAssessment]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedSemiclassical := atomOfPremiseIn context premises
      .semiclassicalResult .semiclassicalResult (by simp) (by rfl)
    have selectedCreation := atomOfPremiseIn context premises
      .creationResult .particleCreationResult (by simp) (by rfl)
    have selectedParticleContent := atomOfPremiseIn context premises
      .particleContentRelativity .particleContentRelativity
        (by simp) (by rfl)
    have selectedThermal := atomOfPremiseIn context premises
      .thermalResult .thermalResult (by simp) (by rfl)
    have selectedSpecies := atomOfPremiseIn context premises
      .speciesResult .speciesResult (by simp) (by rfl)
    have selectedRotation := atomOfPremiseIn context premises
      .rotationResult .rotationChargeResult (by simp) (by rfl)
    have selectedHeuristic := atomOfPremiseIn context premises
      .heuristicResult .heuristicPictureResult (by simp) (by rfl)
    have selectedBackreaction := atomOfPremiseIn context premises
      .backreactionResult .backreactionResult (by simp) (by rfl)
    have selectedEvaporation := atomOfPremiseIn context premises
      .evaporationResult .evaporationResult (by simp) (by rfl)
    have selectedThermodynamics := atomOfPremiseIn context premises
      .thermodynamicResult .thermodynamicResult (by simp) (by rfl)
    have selectedEndpoint := atomOfPremiseIn context premises
      .endpointAssessment .endpointAssessment (by simp) (by rfl)
    exact context.framework
      |>.independent_routes_establish_complete_scoped_result
        selectedSemiclassical selectedCreation selectedParticleContent
          selectedThermal selectedSpecies selectedRotation selectedHeuristic
            selectedBackreaction selectedEvaporation selectedThermodynamics
              selectedEndpoint
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.semiclassicalValidity, .collapseBogoliubovCreation,
          .lateTimeThermality, .spinMassExtensions,
          .angularMomentumAndCharge, .heuristicPairPicture,
          .renormalizedBackreaction, .quasiStationaryEvaporation,
          .blackHoleThermodynamics, .qualifiedEndpoint]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact semiclassical
    · exact collapse
    · exact thermal
    · exact species
    · exact rotation
    · exact heuristic
    · exact backreaction
    · exact evaporation
    · exact thermodynamics
    · exact endpoint
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Hawking route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (semiclassicalSetup : context.framework.SemiclassicalSetup)
    (semiclassicalCalculation :
      context.framework.SemiclassicalCalculation)
    (collapseSetup : context.framework.CollapseSetup)
    (bogoliubovCalculation : context.framework.BogoliubovCalculation)
    (particleInterpretation : context.framework.ParticleInterpretation)
    (particleContentBridge :
      context.framework.ParticleContentInterpretationBridge)
    (thermalSetup : context.framework.ThermalSetup)
    (thermalCalculation : context.framework.ThermalCalculation)
    (speciesSetup : context.framework.SpeciesSetup)
    (speciesCalculation : context.framework.SpeciesCalculation)
    (rotationSetup : context.framework.RotationChargeSetup)
    (rotationCalculation : context.framework.RotationChargeCalculation)
    (heuristicPicture : context.framework.HeuristicPictureSetup)
    (heuristicQualification :
      context.framework.heuristicPairPictureNotMathematicalJustification
        context.framework.eventHorizon)
    (backreactionSetup : context.framework.BackreactionSetup)
    (backreactionCalculation :
      context.framework.BackreactionCalculation)
    (evaporationSetup : context.framework.EvaporationSetup)
    (evaporationCalculation : context.framework.EvaporationCalculation)
    (thermodynamicSetup : context.framework.ThermodynamicSetup)
    (thermodynamicInterpretation :
      context.framework.ThermodynamicInterpretation)
    (thermodynamicCompensationBridge :
      context.framework.ThermalEntropyCompensationBridge)
    (thermodynamicConclusionBridge :
      context.framework.SharedGeneralizedEntropyConclusionBridge)
    (endpointSetup : context.framework.EndpointSetup)
    (endpointExpectation : context.framework.EndpointExpectation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have semiclassical :=
    semiclassical_validity_route_is_semantically_realized
      context semiclassicalSetup semiclassicalCalculation
  have collapse :=
    collapse_bogoliubov_route_is_semantically_realized
      context semiclassical collapseSetup bogoliubovCalculation
        particleInterpretation particleContentBridge
  have thermal :=
    late_time_thermality_route_is_semantically_realized
      context semiclassical collapse thermalSetup thermalCalculation
  have species :=
    spin_mass_extensions_route_is_semantically_realized
      context semiclassical collapse thermal speciesSetup speciesCalculation
  have rotation :=
    angular_momentum_charge_route_is_semantically_realized
      context semiclassical collapse thermal rotationSetup
        rotationCalculation
  have heuristic :=
    heuristic_pair_picture_route_is_semantically_realized
      context heuristicPicture heuristicQualification
  have backreaction :=
    renormalized_backreaction_route_is_semantically_realized
      context semiclassical collapse thermal backreactionSetup
        backreactionCalculation
  have evaporation :=
    quasi_stationary_evaporation_route_is_semantically_realized
      context semiclassical collapse thermal backreaction
        evaporationSetup evaporationCalculation
  have thermodynamics :=
    black_hole_thermodynamics_route_is_semantically_realized
      context semiclassical collapse thermal thermodynamicSetup
        thermodynamicInterpretation
          thermodynamicCompensationBridge thermodynamicConclusionBridge
  have endpoint :=
    qualified_endpoint_route_is_semantically_realized
      context semiclassical collapse thermal backreaction evaporation
        endpointSetup endpointExpectation
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context semiclassical collapse thermal species rotation heuristic
        backreaction evaporation thermodynamics endpoint
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact semiclassical
  · exact collapse
  · exact thermal
  · exact species
  · exact rotation
  · exact heuristic
  · exact backreaction
  · exact evaporation
  · exact thermodynamics
  · exact endpoint
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (semiclassicalSetup : context.framework.SemiclassicalSetup)
    (semiclassicalCalculation :
      context.framework.SemiclassicalCalculation)
    (collapseSetup : context.framework.CollapseSetup)
    (bogoliubovCalculation : context.framework.BogoliubovCalculation)
    (particleInterpretation : context.framework.ParticleInterpretation)
    (particleContentBridge :
      context.framework.ParticleContentInterpretationBridge)
    (thermalSetup : context.framework.ThermalSetup)
    (thermalCalculation : context.framework.ThermalCalculation)
    (speciesSetup : context.framework.SpeciesSetup)
    (speciesCalculation : context.framework.SpeciesCalculation)
    (rotationSetup : context.framework.RotationChargeSetup)
    (rotationCalculation : context.framework.RotationChargeCalculation)
    (heuristicPicture : context.framework.HeuristicPictureSetup)
    (heuristicQualification :
      context.framework.heuristicPairPictureNotMathematicalJustification
        context.framework.eventHorizon)
    (backreactionSetup : context.framework.BackreactionSetup)
    (backreactionCalculation :
      context.framework.BackreactionCalculation)
    (evaporationSetup : context.framework.EvaporationSetup)
    (evaporationCalculation : context.framework.EvaporationCalculation)
    (thermodynamicSetup : context.framework.ThermodynamicSetup)
    (thermodynamicInterpretation :
      context.framework.ThermodynamicInterpretation)
    (thermodynamicCompensationBridge :
      context.framework.ThermalEntropyCompensationBridge)
    (thermodynamicConclusionBridge :
      context.framework.SharedGeneralizedEntropyConclusionBridge)
    (endpointSetup : context.framework.EndpointSetup)
    (endpointExpectation : context.framework.EndpointExpectation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context semiclassicalSetup
      semiclassicalCalculation collapseSetup bogoliubovCalculation
        particleInterpretation particleContentBridge thermalSetup
          thermalCalculation speciesSetup speciesCalculation rotationSetup
            rotationCalculation heuristicPicture heuristicQualification
              backreactionSetup backreactionCalculation evaporationSetup
                evaporationCalculation thermodynamicSetup
                  thermodynamicInterpretation thermodynamicCompensationBridge
                    thermodynamicConclusionBridge endpointSetup
                      endpointExpectation
  intro routeId
  cases routeId with
  | semiclassicalValidity =>
      exact routesCertified .semiclassicalValidity (by native_decide)
  | collapseBogoliubovCreation =>
      exact routesCertified .collapseBogoliubovCreation (by native_decide)
  | lateTimeThermality =>
      exact routesCertified .lateTimeThermality (by native_decide)
  | spinMassExtensions =>
      exact routesCertified .spinMassExtensions (by native_decide)
  | angularMomentumAndCharge =>
      exact routesCertified .angularMomentumAndCharge (by native_decide)
  | heuristicPairPicture =>
      exact routesCertified .heuristicPairPicture (by native_decide)
  | renormalizedBackreaction =>
      exact routesCertified .renormalizedBackreaction (by native_decide)
  | quasiStationaryEvaporation =>
      exact routesCertified .quasiStationaryEvaporation (by native_decide)
  | blackHoleThermodynamics =>
      exact routesCertified .blackHoleThermodynamics (by native_decide)
  | qualifiedEndpoint =>
      exact routesCertified .qualifiedEndpoint (by native_decide)
  | completeScopedResult =>
      exact routesCertified .completeScopedResult (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Hawking1975
