import PhysicsLogic.Papers.Vishveshwara1970
import PhysicsLogic.Papers.Vishveshwara1970.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Vishveshwara 1970

Every source-map atom is interpreted by a paper-local proposition and every
route is certified through its substantive paper theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Vishveshwara1970

open PhysicsLogic.Logic

structure SemanticContext (T : VishveshwaraTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : VishveshwaraTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .kruskalSetup => context.framework.KruskalProblemSetup
  | .kruskalCalculation => context.framework.KruskalBoundaryCalculation
  | .establishedKruskalProblem => context.framework.EstablishedKruskalProblem
  | .oddHigherSetup => context.framework.OddHigherModeSetup
  | .oddHigherCalculation => context.framework.OddHigherModeCalculation
  | .establishedOddHigherStability =>
      context.framework.EstablishedOddHigherModeStability
  | .oddDipoleSetup => context.framework.OddDipoleGaugeSetup
  | .oddDipoleCalculation => context.framework.OddDipoleGaugeCalculation
  | .establishedOddDipoleRemoval =>
      context.framework.EstablishedOddDipoleGaugeRemoval
  | .evenSetup => context.framework.EvenModeSetup
  | .evenCalculation => context.framework.EvenModeCalculation
  | .establishedEvenStability =>
      context.framework.EstablishedEvenModeStability
  | .realPacketSetup => context.framework.RealFrequencyWavePacketSetup
  | .realPacketCalculation =>
      context.framework.RealFrequencyWavePacketCalculation
  | .establishedRealPackets =>
      context.framework.EstablishedRealFrequencyWavePackets
  | .stationarySetup => context.framework.StationarySectorSetup
  | .stationaryCalculation => context.framework.StationarySectorCalculation
  | .establishedStationarySector =>
      context.framework.EstablishedStationarySector
  | .complexSetup => context.framework.ComplexFrequencySetup
  | .complexCalculation => context.framework.ComplexFrequencyCalculation
  | .establishedComplexInterpretation =>
      context.framework.EstablishedComplexFrequencyInterpretation
  | .completenessSetup => context.framework.CompletenessScopeSetup
  | .oddCompletenessInput => context.framework.OddCompletenessInput
  | .evenCompletenessGap => context.framework.EvenCompletenessGap
  | .establishedCompletenessScope =>
      context.framework.EstablishedCompletenessScope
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

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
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

theorem kruskal_problem_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.KruskalProblemSetup)
    (calculation : context.framework.KruskalBoundaryCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .kruskalProblem := by
  have setupClaim := atomClaim context .kruskalSetup .kruskalSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .kruskalCalculation
    .kruskalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom kruskalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKruskalSetup, .calculateKruskalBoundaryProblem,
        .establishKruskalProblem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateKruskalSetup .kruskalSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateKruskalBoundaryProblem
        .kruskalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishKruskalProblem
        [.kruskalSetup, .kruskalCalculation] .kruskalResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.kruskalSetup, .kruskalCalculation] premises .kruskalSetup
          .kruskalSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.kruskalSetup, .kruskalCalculation] premises
          .kruskalCalculation .kruskalCalculation (by simp) (by rfl)
      exact atomClaim context .kruskalResult .establishedKruskalProblem
        (by rfl)
        (context.framework
          |>.corrected_equations_and_kruskal_regularity_define_the_stability_test
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kruskalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .kruskalProblem kruskalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem odd_higher_mode_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oddHigherRoute))
    (setup : context.framework.OddHigherModeLocalSetup)
    (calculation : context.framework.OddHigherModeCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .oddHigherModeStability := by
  have calculationClaim := atomClaim context .oddHigherCalculation
    .oddHigherCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom oddHigherRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOddHigherSetup, .calculateOddHigherExclusion,
        .establishOddHigherStability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateOddHigherSetup
        [.kruskalResult] .oddHigherSetup (by decide)
      intro premises
      have kruskalFromPremises := atomOfPremise context
        [.kruskalResult] premises .kruskalResult
          .establishedKruskalProblem (by simp) (by rfl)
      exact atomClaim context .oddHigherSetup .oddHigherSetup
        (by rfl) ⟨kruskalFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .calculateOddHigherExclusion
        .oddHigherCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishOddHigherStability
        [.oddHigherSetup, .oddHigherCalculation] .oddHigherResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.oddHigherSetup, .oddHigherCalculation] premises
          .oddHigherSetup .oddHigherSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.oddHigherSetup, .oddHigherCalculation] premises
          .oddHigherCalculation .oddHigherCalculation (by simp) (by rfl)
      exact atomClaim context .oddHigherResult
        .establishedOddHigherStability (by rfl)
        (context.framework
          |>.kruskal_divergence_excludes_imaginary_frequency_odd_higher_modes
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .oddHigherModeStability oddHigherRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem odd_dipole_gauge_removal_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oddDipoleRoute))
    (setup : context.framework.OddDipoleGaugeLocalSetup)
    (calculation : context.framework.OddDipoleGaugeCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .oddDipoleGaugeRemoval := by
  have calculationClaim := atomClaim context .oddDipoleCalculation
    .oddDipoleCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom oddDipoleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOddDipoleSetup, .calculateOddDipoleGaugeRemoval,
        .establishOddDipoleRemoval]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateOddDipoleSetup
        [.kruskalResult] .oddDipoleSetup (by decide)
      intro premises
      have kruskalFromPremises := atomOfPremise context
        [.kruskalResult] premises .kruskalResult
          .establishedKruskalProblem (by simp) (by rfl)
      exact atomClaim context .oddDipoleSetup .oddDipoleSetup
        (by rfl) ⟨kruskalFromPremises, setup⟩
    · exact certifyPremiseFreeStep context
        .calculateOddDipoleGaugeRemoval .oddDipoleCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishOddDipoleRemoval
        [.oddDipoleSetup, .oddDipoleCalculation] .oddDipoleResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.oddDipoleSetup, .oddDipoleCalculation] premises
          .oddDipoleSetup .oddDipoleSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.oddDipoleSetup, .oddDipoleCalculation] premises
          .oddDipoleCalculation .oddDipoleCalculation
            (by simp) (by rfl)
      exact atomClaim context .oddDipoleResult
        .establishedOddDipoleRemoval (by rfl)
        (context.framework
          |>.nonstationary_odd_dipole_is_gauge_not_a_growing_physical_mode
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .oddDipoleGaugeRemoval oddDipoleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem even_mode_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evenRoute))
    (setup : context.framework.EvenModeLocalSetup)
    (calculation : context.framework.EvenModeCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .evenModeStability := by
  have calculationClaim := atomClaim context .evenCalculation
    .evenCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom evenRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEvenSetup, .calculateEvenExclusion, .establishEvenStability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateEvenSetup
        [.kruskalResult] .evenSetup (by decide)
      intro premises
      have kruskalFromPremises := atomOfPremise context
        [.kruskalResult] premises .kruskalResult
          .establishedKruskalProblem (by simp) (by rfl)
      exact atomClaim context .evenSetup .evenSetup
        (by rfl) ⟨kruskalFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .calculateEvenExclusion
        .evenCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishEvenStability
        [.evenSetup, .evenCalculation] .evenResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.evenSetup, .evenCalculation] premises .evenSetup
          .evenSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.evenSetup, .evenCalculation] premises .evenCalculation
          .evenCalculation (by simp) (by rfl)
      exact atomClaim context .evenResult .establishedEvenStability
        (by rfl)
        (context.framework
          |>.positivity_and_kruskal_regularity_exclude_growing_even_modes
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .evenModeStability evenRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem real_frequency_wave_packets_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds realPacketRoute))
    (setup : context.framework.RealFrequencyWavePacketLocalSetup)
    (calculation : context.framework.RealFrequencyWavePacketCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .realFrequencyWavePackets := by
  have calculationClaim := atomClaim context .realPacketCalculation
    .realPacketCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom realPacketRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRealPacketSetup, .calculateRealWavePackets,
        .establishRealPackets]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateRealPacketSetup
        [.oddHigherResult, .evenResult] .realPacketSetup
          (by decide)
      intro premises
      have oddHigherFromPremises := atomOfPremise context
        [.oddHigherResult, .evenResult] premises .oddHigherResult
          .establishedOddHigherStability (by simp) (by rfl)
      have evenFromPremises := atomOfPremise context
        [.oddHigherResult, .evenResult] premises .evenResult
          .establishedEvenStability (by simp) (by rfl)
      exact atomClaim context .realPacketSetup .realPacketSetup
        (by rfl) ⟨oddHigherFromPremises, evenFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .calculateRealWavePackets
        .realPacketCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishRealPackets
        [.realPacketSetup, .realPacketCalculation] .realPacketResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.realPacketSetup, .realPacketCalculation] premises
          .realPacketSetup .realPacketSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.realPacketSetup, .realPacketCalculation] premises
          .realPacketCalculation .realPacketCalculation
            (by simp) (by rfl)
      exact atomClaim context .realPacketResult .establishedRealPackets
        (by rfl)
        (context.framework
          |>.real_frequency_superposition_removes_monochromatic_coordinate_singularities
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .realFrequencyWavePackets realPacketRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem stationary_sector_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute))
    (setup : context.framework.StationarySectorLocalSetup)
    (calculation : context.framework.StationarySectorCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .stationarySector := by
  have calculationClaim := atomClaim context .stationaryCalculation
    .stationaryCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStationarySetup, .calculateStationarySector,
        .establishStationarySector]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateStationarySetup
        [.kruskalResult] .stationarySetup (by decide)
      intro premises
      have kruskalFromPremises := atomOfPremise context
        [.kruskalResult] premises .kruskalResult
          .establishedKruskalProblem (by simp) (by rfl)
      exact atomClaim context .stationarySetup .stationarySetup
        (by rfl) ⟨kruskalFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .calculateStationarySector
        .stationaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishStationarySector
        [.stationarySetup, .stationaryCalculation] .stationaryResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.stationarySetup, .stationaryCalculation] premises
          .stationarySetup .stationarySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.stationarySetup, .stationaryCalculation] premises
          .stationaryCalculation .stationaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .stationaryResult
        .establishedStationarySector (by rfl)
        (context.framework
          |>.the_only_nontrivial_stationary_mode_is_the_rotational_odd_dipole
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .stationarySector stationaryRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complex_frequency_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complexRoute))
    (setup : context.framework.ComplexFrequencyLocalSetup)
    (calculation : context.framework.ComplexFrequencyCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .complexFrequencyInterpretation := by
  have calculationClaim := atomClaim context .complexCalculation
    .complexCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom complexRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComplexSetup, .interpretComplexFrequencies,
        .establishComplexInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateComplexSetup
        [.realPacketResult] .complexSetup (by decide)
      intro premises
      have packetsFromPremises := atomOfPremise context
        [.realPacketResult] premises .realPacketResult
          .establishedRealPackets (by simp) (by rfl)
      exact atomClaim context .complexSetup .complexSetup
        (by rfl) ⟨packetsFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .interpretComplexFrequencies
        .complexCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .establishComplexInterpretation
        [.complexSetup, .complexCalculation] .complexResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.complexSetup, .complexCalculation] premises .complexSetup
          .complexSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.complexSetup, .complexCalculation] premises .complexCalculation
          .complexCalculation (by simp) (by rfl)
      exact atomClaim context .complexResult
        .establishedComplexInterpretation (by rfl)
        (context.framework
          |>.complex_frequencies_encode_damping_resonance_and_scattering_causality
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .complexFrequencyInterpretation complexRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem completeness_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completenessRoute))
    (setup : context.framework.CompletenessScopeLocalSetup)
    (oddInput : context.framework.OddCompletenessInput)
    (evenGap : context.framework.EvenCompletenessGap) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .completenessScope := by
  have oddClaim := atomClaim context .oddCompletenessInput
    .oddCompletenessInput (by rfl) oddInput
  have gapClaim := atomClaim context .evenCompletenessGap
    .evenCompletenessGap (by rfl) evenGap
  have stepsSound :
      argument.StepsSound context.interpretAtom completenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompletenessSetup, .importOddCompleteness,
        .retainEvenCompletenessGap, .establishCompletenessScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateCompletenessSetup
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        .completenessSetup (by decide)
      intro premises
      have oddHigherFromPremises := atomOfPremise context
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        premises .oddHigherResult .establishedOddHigherStability
          (by simp) (by rfl)
      have oddDipoleFromPremises := atomOfPremise context
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        premises .oddDipoleResult .establishedOddDipoleRemoval
          (by simp) (by rfl)
      have evenFromPremises := atomOfPremise context
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        premises .evenResult .establishedEvenStability
          (by simp) (by rfl)
      have packetsFromPremises := atomOfPremise context
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        premises .realPacketResult .establishedRealPackets
          (by simp) (by rfl)
      have stationaryFromPremises := atomOfPremise context
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        premises .stationaryResult .establishedStationarySector
          (by simp) (by rfl)
      have complexFromPremises := atomOfPremise context
        [.oddHigherResult, .oddDipoleResult, .evenResult,
          .realPacketResult, .stationaryResult, .complexResult]
        premises .complexResult .establishedComplexInterpretation
          (by simp) (by rfl)
      exact atomClaim context .completenessSetup .completenessSetup
        (by rfl)
        ⟨oddHigherFromPremises, oddDipoleFromPremises,
          evenFromPremises, packetsFromPremises,
          stationaryFromPremises, complexFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .importOddCompleteness
        .oddCompletenessInput (by decide) oddClaim
    · exact certifyPremiseFreeStep context .retainEvenCompletenessGap
        .evenCompletenessGap (by decide) gapClaim
    · apply certifyPremiseAwareStep context .establishCompletenessScope
        [.completenessSetup, .oddCompletenessInput, .evenCompletenessGap]
        .completenessResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.completenessSetup, .oddCompletenessInput,
          .evenCompletenessGap]
        premises .completenessSetup .completenessSetup
          (by simp) (by rfl)
      have oddFromPremises := atomOfPremise context
        [.completenessSetup, .oddCompletenessInput,
          .evenCompletenessGap]
        premises .oddCompletenessInput .oddCompletenessInput
          (by simp) (by rfl)
      have gapFromPremises := atomOfPremise context
        [.completenessSetup, .oddCompletenessInput,
          .evenCompletenessGap]
        premises .evenCompletenessGap .evenCompletenessGap
          (by simp) (by rfl)
      exact atomClaim context .completenessResult
        .establishedCompletenessScope (by rfl)
        (context.framework
          |>.mode_exclusion_yields_a_formal_but_not_fully_rigorous_stability_conclusion
            setupFromPremises oddFromPremises gapFromPremises)
  exact certifyRoute context .completenessScope completenessRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      .completeResult (by decide)
    intro premises
    have kruskalFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .kruskalResult .establishedKruskalProblem
        (by simp) (by rfl)
    have oddHigherFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .oddHigherResult .establishedOddHigherStability
        (by simp) (by rfl)
    have oddDipoleFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .oddDipoleResult .establishedOddDipoleRemoval
        (by simp) (by rfl)
    have evenFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .evenResult .establishedEvenStability
        (by simp) (by rfl)
    have packetsFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .realPacketResult .establishedRealPackets
        (by simp) (by rfl)
    have stationaryFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .stationaryResult .establishedStationarySector
        (by simp) (by rfl)
    have complexFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .complexResult .establishedComplexInterpretation
        (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.kruskalResult, .oddHigherResult, .oddDipoleResult, .evenResult,
        .realPacketResult, .stationaryResult, .complexResult,
        .completenessResult]
      premises .completenessResult .establishedCompletenessScope
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult
      (by rfl)
      (context.framework.complete_vishveshwara_1970_logic
        kruskalFromPremises oddHigherFromPremises oddDipoleFromPremises
          evenFromPremises packetsFromPremises stationaryFromPremises
            complexFromPremises scopeFromPremises)
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (kruskalSetup : context.framework.KruskalProblemSetup)
    (kruskalCalculation : context.framework.KruskalBoundaryCalculation)
    (oddHigherSetup : context.framework.OddHigherModeLocalSetup)
    (oddHigherCalculation : context.framework.OddHigherModeCalculation)
    (oddDipoleSetup : context.framework.OddDipoleGaugeLocalSetup)
    (oddDipoleCalculation : context.framework.OddDipoleGaugeCalculation)
    (evenSetup : context.framework.EvenModeLocalSetup)
    (evenCalculation : context.framework.EvenModeCalculation)
    (realPacketSetup : context.framework.RealFrequencyWavePacketLocalSetup)
    (realPacketCalculation :
      context.framework.RealFrequencyWavePacketCalculation)
    (stationarySetup : context.framework.StationarySectorLocalSetup)
    (stationaryCalculation : context.framework.StationarySectorCalculation)
    (complexSetup : context.framework.ComplexFrequencyLocalSetup)
    (complexCalculation : context.framework.ComplexFrequencyCalculation)
    (completenessSetup : context.framework.CompletenessScopeLocalSetup)
    (oddCompletenessInput : context.framework.OddCompletenessInput)
    (evenCompletenessGap : context.framework.EvenCompletenessGap) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have kruskalCertificate :=
    kruskal_problem_route_is_semantically_realized context
      kruskalSetup kruskalCalculation
  have oddHigherDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oddHigherRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact kruskalCertificate
  have oddHigherCertificate :=
    odd_higher_mode_stability_route_is_semantically_realized context
      oddHigherDependencies oddHigherSetup oddHigherCalculation
  have oddDipoleDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oddDipoleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact kruskalCertificate
  have oddDipoleCertificate :=
    odd_dipole_gauge_removal_route_is_semantically_realized context
      oddDipoleDependencies oddDipoleSetup oddDipoleCalculation
  have evenDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evenRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact kruskalCertificate
  have evenCertificate :=
    even_mode_stability_route_is_semantically_realized context
      evenDependencies evenSetup evenCalculation
  have realPacketDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds realPacketRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.oddHigherModeStability, .evenModeStability, .kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact oddHigherCertificate
    · exact evenCertificate
    · exact kruskalCertificate
  have realPacketCertificate :=
    real_frequency_wave_packets_route_is_semantically_realized context
      realPacketDependencies realPacketSetup realPacketCalculation
  have stationaryDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact kruskalCertificate
  have stationaryCertificate :=
    stationary_sector_route_is_semantically_realized context
      stationaryDependencies stationarySetup stationaryCalculation
  have complexDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complexRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.realFrequencyWavePackets, .oddHigherModeStability,
        .evenModeStability, .kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact realPacketCertificate
    · exact oddHigherCertificate
    · exact evenCertificate
    · exact kruskalCertificate
  have complexCertificate :=
    complex_frequency_interpretation_route_is_semantically_realized context
      complexDependencies complexSetup complexCalculation
  have completenessDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completenessRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.oddHigherModeStability, .oddDipoleGaugeRemoval,
        .evenModeStability, .realFrequencyWavePackets,
        .stationarySector, .complexFrequencyInterpretation,
        .kruskalProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact oddHigherCertificate
    · exact oddDipoleCertificate
    · exact evenCertificate
    · exact realPacketCertificate
    · exact stationaryCertificate
    · exact complexCertificate
    · exact kruskalCertificate
  have completenessCertificate :=
    completeness_scope_route_is_semantically_realized context
      completenessDependencies completenessSetup oddCompletenessInput
        evenCompletenessGap
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kruskalProblem, .oddHigherModeStability,
        .oddDipoleGaugeRemoval, .evenModeStability,
        .realFrequencyWavePackets, .stationarySector,
        .complexFrequencyInterpretation, .completenessScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kruskalCertificate
    · exact oddHigherCertificate
    · exact oddDipoleCertificate
    · exact evenCertificate
    · exact realPacketCertificate
    · exact stationaryCertificate
    · exact complexCertificate
    · exact completenessCertificate
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.kruskalProblem, .oddHigherModeStability, .oddDipoleGaugeRemoval,
      .evenModeStability, .realFrequencyWavePackets, .stationarySector,
      .complexFrequencyInterpretation, .completenessScope,
      .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kruskalCertificate
  · exact oddHigherCertificate
  · exact oddDipoleCertificate
  · exact evenCertificate
  · exact realPacketCertificate
  · exact stationaryCertificate
  · exact complexCertificate
  · exact completenessCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (kruskalSetup : context.framework.KruskalProblemSetup)
    (kruskalCalculation : context.framework.KruskalBoundaryCalculation)
    (oddHigherSetup : context.framework.OddHigherModeLocalSetup)
    (oddHigherCalculation : context.framework.OddHigherModeCalculation)
    (oddDipoleSetup : context.framework.OddDipoleGaugeLocalSetup)
    (oddDipoleCalculation : context.framework.OddDipoleGaugeCalculation)
    (evenSetup : context.framework.EvenModeLocalSetup)
    (evenCalculation : context.framework.EvenModeCalculation)
    (realPacketSetup : context.framework.RealFrequencyWavePacketLocalSetup)
    (realPacketCalculation :
      context.framework.RealFrequencyWavePacketCalculation)
    (stationarySetup : context.framework.StationarySectorLocalSetup)
    (stationaryCalculation : context.framework.StationarySectorCalculation)
    (complexSetup : context.framework.ComplexFrequencyLocalSetup)
    (complexCalculation : context.framework.ComplexFrequencyCalculation)
    (completenessSetup : context.framework.CompletenessScopeLocalSetup)
    (oddCompletenessInput : context.framework.OddCompletenessInput)
    (evenCompletenessGap : context.framework.EvenCompletenessGap) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context kruskalSetup
    kruskalCalculation oddHigherSetup oddHigherCalculation
      oddDipoleSetup oddDipoleCalculation evenSetup evenCalculation
        realPacketSetup realPacketCalculation stationarySetup
          stationaryCalculation complexSetup complexCalculation
            completenessSetup oddCompletenessInput evenCompletenessGap

end SemanticContext

end PhysicsLogic.Papers.Vishveshwara1970
