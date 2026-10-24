import PhysicsLogic.Papers.LandauDamping1946
import PhysicsLogic.Papers.LandauDamping1946.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Landau 1946

Every source-map atom is interpreted by a paper-local proposition, and every
named route has a checked semantic realization theorem. Dependent routes
recover predecessor physics from certified route outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauDamping1946

open PhysicsLogic.Logic

structure SemanticContext (T : Landau1946Types) where
  framework : PlasmaFramework T

namespace SemanticContext

variable {T : Landau1946Types}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .collisionlessSetup =>
      context.framework.CollisionlessInitialValueSetup
  | .normalModeAssessment =>
      context.framework.NormalModeFailureAssessment
  | .normalModeResult =>
      context.framework.NormalModeInsufficiencyResult
  | .laplaceCalculation =>
      context.framework.LaplaceInitialValueCalculation
  | .operationalTransformFormula =>
      context.framework.EquationsSixThroughTenFormulaAt
  | .initialValueResult =>
      context.framework.InitialValueSolutionResult
  | .entireDatumSetup =>
      context.framework.EntireInitialDatumSetup
  | .analyticContinuationCalculation =>
      context.framework.AnalyticContinuationCalculation
  | .analyticContinuationResult =>
      context.framework.AnalyticContinuationResult
  | .fieldDampingCalculation =>
      context.framework.CollectiveFieldDampingCalculation
  | .fieldDampingResult =>
      context.framework.CollectiveFieldDampingResult
  | .longWaveSetup =>
      context.framework.LongWaveSetup
  | .reusedVlasovFrequency =>
      context.framework.ReusedVlasovFrequencyInput
  | .longWaveCalculation =>
      context.framework.LongWaveDampingCalculation
  | .longWaveResult =>
      context.framework.LongWaveDampingResult
  | .shortWaveSetup =>
      context.framework.ShortWaveSetup
  | .shortWaveCalculation =>
      context.framework.ShortWaveAsymptoticCalculation
  | .shortWaveResult =>
      context.framework.ShortWaveAsymptoticResult
  | .regularityDistributionCalculation =>
      context.framework.RegularityAndDistributionCalculation
  | .regularityDistributionResult =>
      context.framework.RegularityAndDistributionResult
  | .fieldDistributionSeparation =>
      context.framework.CollectiveFieldDistributionSeparation
  | .halfSpaceSetup =>
      context.framework.HalfSpaceBoundarySetup
  | .causalHalfSpaceCalculation =>
      context.framework.CausalHalfSpaceCalculation
  | .causalHalfSpaceResult =>
      context.framework.CausalHalfSpaceResult
  | .penetrationCalculation =>
      context.framework.PenetrationAsymptoticCalculation
  | .generalNumericalScope =>
      context.framework.GeneralPenetrationNumericalScope
  | .externalPenetrationResult =>
      context.framework.ExternalPenetrationResult
  | .completePaperResult =>
      context.framework.CompleteLandau1946Result

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

theorem collisionless_setup_atom_retains_actual_kinetic_and_poisson_equations
    (context : SemanticContext T)
    (setup : context.interpretAtom .collisionlessSetup) :
    context.framework.EquationsOneThroughFiveFormulaAt :=
  context.framework
    |>.collisionless_initial_value_setup_retains_actual_kinetic_and_poisson_equations setup

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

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

theorem normal_mode_insufficiency_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CollisionlessInitialValueSetup)
    (assessment : context.framework.NormalModeFailureAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .normalModeInsufficiency := by
  have setupClaim :=
    atomClaim context .collisionlessSetup .collisionlessSetup
      (by rfl) setup
  have assessmentClaim :=
    atomClaim context .normalAssessment .normalModeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom normalModeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCollisionlessSetup, .assessNormalModes, .deriveNormalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCollisionlessSetup
        .collisionlessSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessNormalModes
        .normalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareAtomStep context .deriveNormalResult
        [.collisionlessSetup, .normalAssessment]
          .normalResult .normalModeResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .collisionlessSetup .collisionlessSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .normalAssessment .normalModeAssessment (by simp) (by rfl)
      exact context.framework
        |>.divergent_normal_mode_integral_does_not_solve_arbitrary_initial_data
          selectedSetup selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds normalModeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .normalModeInsufficiency normalModeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem initial_value_solution_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (calculation : context.framework.LaplaceInitialValueCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .initialValueSolution := by
  have calculationClaim :=
    atomClaim context .laplaceCalculation .laplaceCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds initialValueRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.normalModeInsufficiency]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact normalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom initialValueRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyLaplaceCalculation, .retainOperationalFormula,
        .deriveInitialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyLaplaceCalculation
        .laplaceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .retainOperationalFormula
        [.normalResult, .laplaceCalculation]
          .operationalFormula .operationalTransformFormula
            (by decide) (by rfl)
      intro premises
      have selectedNormal := atomOfPremiseIn context premises
        .normalResult .normalModeResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .laplaceCalculation .laplaceCalculation (by simp) (by rfl)
      exact context.framework
        |>.laplace_calculation_retains_equations_six_through_ten
          selectedNormal selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveInitialResult
        [.normalResult, .laplaceCalculation]
          .initialResult .initialValueResult (by decide) (by rfl)
      intro premises
      have selectedNormal := atomOfPremiseIn context premises
        .normalResult .normalModeResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .laplaceCalculation .laplaceCalculation (by simp) (by rfl)
      exact context.framework
        |>.laplace_formulas_establish_nonvacuous_deterministic_evolution
          selectedNormal selectedCalculation
  exact
    certifyRoute context .initialValueSolution initialValueRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw normal-mode and Laplace inputs expose the displayed equations (6)-(10)
before the initial-value route is certified. -/
theorem source_inputs_expose_equations_six_through_ten
    (context : SemanticContext T)
    (normalModeResult : context.framework.NormalModeInsufficiencyResult)
    (calculation : context.framework.LaplaceInitialValueCalculation) :
    context.interpretAtom .operationalTransformFormula :=
  context.framework
    |>.laplace_calculation_retains_equations_six_through_ten
      normalModeResult calculation

/-- The source input now derives the distribution quotient through the actual
time-derivative transform, rather than accepting equation (8) as an input. -/
theorem source_inputs_derive_the_transformed_distribution_quotient
    (context : SemanticContext T)
    (normalModeResult : context.framework.NormalModeInsufficiencyResult)
    (calculation : context.framework.LaplaceInitialValueCalculation) :
    context.framework.operationalTransformFormulaReadout.EquationEightTransformedDistributionAt := by
  have formulas := context.framework.laplace_calculation_retains_equations_six_through_ten
    normalModeResult calculation
  exact formulas.2.2.2.2.2.2.2.1

/-- The same raw source input supplies a genuine Cartesian velocity average
and derives equation (9) by Poisson closure and integral linearity. -/
theorem source_inputs_derive_the_transformed_potential_quotient
    (context : SemanticContext T)
    (normalModeResult : context.framework.NormalModeInsufficiencyResult)
    (calculation : context.framework.LaplaceInitialValueCalculation) :
    context.framework.operationalTransformFormulaReadout.EquationNineThreeDimensionalPotentialAt := by
  have formulas := context.framework.laplace_calculation_retains_equations_six_through_ten
    normalModeResult calculation
  exact formulas.2.2.2.2.2.2.2.2.1

theorem initial_value_atom_retains_the_actual_selected_mode_and_field
    (context : SemanticContext T)
    (result : context.interpretAtom .initialValueResult) :
    context.framework.selectedDynamics.evolves context.framework.selectedTimeValue
      context.framework.initialModeState context.framework.evolvedModeState ∧
    context.framework.evolvedModeState.distribution =
      context.framework.kineticFormulaReadout.distribution context.framework.selectedTimeValue ∧
    context.framework.evolvedModeState.electricField
      context.framework.operationalTransformFormulaReadout.waveNumberValue =
      context.framework.electricFieldAmplitudeValueAt context.framework.initialPerturbation
        context.framework.selectedElectricField context.framework.selectedTimeValue :=
  context.framework.initial_value_result_retains_the_actual_selected_mode_and_field result

theorem initial_value_atom_identifies_every_admissible_selected_mode
    (context : SemanticContext T) (result : context.interpretAtom .initialValueResult)
    (candidate : FourierModeState)
    (evolution : context.framework.selectedDynamics.evolves context.framework.selectedTimeValue
      context.framework.initialModeState candidate) :
    candidate = context.framework.evolvedModeState :=
  context.framework.initial_value_result_identifies_every_admissible_selected_mode result candidate evolution

/-- The certified short-wave atom retains the actual equations (19)-(20). -/
theorem short_wave_result_atom_retains_equations_nineteen_and_twenty
    (context : SemanticContext T)
    (result : context.interpretAtom .shortWaveResult) :
    context.framework.equationNineteenShortWaveAuxiliaryParameterValueAt
        context.framework.shortWaveDecrement
          context.framework.shortWaveVector context.framework.plasmaScale ∧
      context.framework.equationTwentyShortWaveFrequencyAndDecrementValueAt
        context.framework.shortWaveFrequency
          context.framework.shortWaveDecrement
            context.framework.shortWaveVector context.framework.plasmaScale :=
  context.framework
    |>.short_wave_result_retains_equations_nineteen_and_twenty result

/-- The completed source atom preserves the formulas and eventual large-k dominance. -/
theorem complete_result_atom_retains_short_wave_equations_and_dominance
    (context : SemanticContext T)
    (result : context.interpretAtom .completePaperResult) :
    context.framework.equationNineteenShortWaveAuxiliaryParameterValueAt
        context.framework.shortWaveDecrement
          context.framework.shortWaveVector context.framework.plasmaScale ∧
      context.framework.equationTwentyShortWaveFrequencyAndDecrementValueAt
          context.framework.shortWaveFrequency
            context.framework.shortWaveDecrement
              context.framework.shortWaveVector context.framework.plasmaScale ∧
        (∀ᶠ waveNumber in Filter.atTop,
          context.framework.shortWaveFrequencyFamily waveNumber <
            context.framework.shortWaveDecrementFamily waveNumber) :=
  context.framework
    |>.complete_result_retains_short_wave_equations_and_dominance result

theorem half_space_setup_atom_retains_equations_twenty_four_through_twenty_six
    (context : SemanticContext T)
    (setup : context.interpretAtom .halfSpaceSetup) :
    context.framework.HalfSpaceBoundarySourceFormulaAt :=
  context.framework
    |>.half_space_setup_retains_equations_twenty_four_through_twenty_six
      setup

theorem causal_half_space_atom_retains_source_fourier_and_contour_formulas
    (context : SemanticContext T)
    (result : context.interpretAtom .causalHalfSpaceResult) :
    context.framework.HalfSpaceBoundarySourceFormulaAt ∧
      context.framework.CausalHalfSpaceSourceFormulaAt :=
  context.framework
    |>.causal_half_space_result_retains_source_fourier_and_contour_formulas
      result

theorem penetration_atom_retains_equations_forty_four_through_forty_six
    (context : SemanticContext T)
    (result : context.interpretAtom .externalPenetrationResult) :
    context.framework.HalfSpaceBoundarySourceFormulaAt ∧
      context.framework.CausalHalfSpaceSourceFormulaAt ∧
        context.framework.PenetrationAsymptoticSourceFormulaAt ∧
          context.framework.GeneralPenetrationNumericalScope :=
  context.framework
    |>.penetration_result_retains_source_boundary_and_asymptotic_formulas
      result

theorem penetration_atom_separates_sub_and_super_plasma_frequency_branches
    (context : SemanticContext T)
    (result : context.interpretAtom .externalPenetrationResult) :
    context.framework.frequencyValueAt
          context.framework.negativeResonanceFrequency <
        context.framework.frequencyValueAt context.framework.plasmaFrequency ∧
      context.framework.frequencyValueAt context.framework.plasmaFrequency <
          context.framework.frequencyValueAt
            context.framework.positiveResonanceFrequency ∧
        0 < context.framework.decrementValueAt
          context.framework.positiveBranchDecrement :=
  context.framework
    |>.penetration_result_separates_sub_and_super_plasma_frequency_branches
      result

theorem penetration_atom_rejects_approximate_profiles_as_exact_wall_fields
    (context : SemanticContext T)
    (result : context.interpretAtom .externalPenetrationResult) :
    context.framework.penetrationFieldValueAt
          context.framework.negativeResonanceProfile 0 ≠
        (context.framework.externalFieldAmplitudeValueAt
          context.framework.appliedExternalField : Complex) ∧
      context.framework.penetrationFieldValueAt
          context.framework.positiveResonanceProfile 0 ≠
        (context.framework.externalFieldAmplitudeValueAt
          context.framework.appliedExternalField : Complex) :=
  context.framework
    |>.near_resonance_approximations_do_not_satisfy_exact_wall_boundary
      result

theorem complete_result_atom_retains_half_space_source_formula_chain
    (context : SemanticContext T)
    (result : context.interpretAtom .completePaperResult) :
    context.framework.HalfSpaceBoundarySourceFormulaAt ∧
      context.framework.CausalHalfSpaceSourceFormulaAt ∧
        context.framework.PenetrationAsymptoticSourceFormulaAt ∧
          context.framework.GeneralPenetrationNumericalScope :=
  context.framework
    |>.complete_result_retains_half_space_boundary_and_penetration_formulas
      result

theorem analytic_continuation_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .initialValueSolution)
    (entire : context.framework.EntireInitialDatumSetup)
    (calculation : context.framework.AnalyticContinuationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .analyticContinuation := by
  have entireClaim :=
    atomClaim context .entireDatum .entireDatumSetup (by rfl) entire
  have calculationClaim :=
    atomClaim context .analyticCalculation
      .analyticContinuationCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds analyticRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.initialValueSolution, .normalModeInsufficiency]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact initialCertificate
    · exact normalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom analyticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEntireDatum, .supplyAnalyticCalculation,
        .deriveAnalyticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEntireDatum
        .entireDatum (by decide) entireClaim
    · exact certifyPremiseFreeStep context .supplyAnalyticCalculation
        .analyticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveAnalyticResult
        [.initialResult, .entireDatum, .analyticCalculation]
          .analyticResult .analyticContinuationResult (by decide) (by rfl)
      intro premises
      have selectedInitial := atomOfPremiseIn context premises
        .initialResult .initialValueResult (by simp) (by rfl)
      have selectedEntire := atomOfPremiseIn context premises
        .entireDatum .entireDatumSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .analyticCalculation .analyticContinuationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.entire_initial_data_and_deformed_contour_determine_late_time_pole
          selectedInitial selectedEntire selectedCalculation
  exact
    certifyRoute context .analyticContinuation analyticRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem collective_field_damping_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .initialValueSolution)
    (analyticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .analyticContinuation)
    (calculation : context.framework.CollectiveFieldDampingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collectiveFieldDamping := by
  have calculationClaim :=
    atomClaim context .dampingCalculation .fieldDampingCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dampingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.analyticContinuation, .initialValueSolution,
        .normalModeInsufficiency]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact analyticCertificate
    · exact initialCertificate
    · exact normalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom dampingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDampingCalculation, .deriveDampingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDampingCalculation
        .dampingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveDampingResult
        [.analyticResult, .dampingCalculation]
          .dampingResult .fieldDampingResult (by decide) (by rfl)
      intro premises
      have selectedAnalytic := atomOfPremiseIn context premises
        .analyticResult .analyticContinuationResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .dampingCalculation .fieldDampingCalculation (by simp) (by rfl)
      exact context.framework
        |>.left_half_plane_pole_yields_collective_field_damping
          selectedAnalytic selectedCalculation
  exact
    certifyRoute context .collectiveFieldDamping dampingRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem long_wavelength_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .initialValueSolution)
    (analyticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .analyticContinuation)
    (dampingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collectiveFieldDamping)
    (setup : context.framework.LongWaveSetup)
    (frequency : context.framework.ReusedVlasovFrequencyInput)
    (calculation : context.framework.LongWaveDampingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelength := by
  have setupClaim :=
    atomClaim context .longSetup .longWaveSetup (by rfl) setup
  have frequencyClaim :=
    atomClaim context .vlasovFrequency .reusedVlasovFrequency
      (by rfl) frequency
  have calculationClaim :=
    atomClaim context .longCalculation .longWaveCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds longWaveRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.collectiveFieldDamping, .analyticContinuation,
        .initialValueSolution, .normalModeInsufficiency]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact dampingCertificate
    · exact analyticCertificate
    · exact initialCertificate
    · exact normalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom longWaveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLongWaveSetup, .importVlasovFrequency,
        .supplyLongWaveCalculation, .deriveLongWaveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLongWaveSetup
        .longSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .importVlasovFrequency
        .vlasovFrequency (by decide) frequencyClaim
    · exact certifyPremiseFreeStep context .supplyLongWaveCalculation
        .longCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveLongWaveResult
        [.dampingResult, .longSetup, .vlasovFrequency, .longCalculation]
          .longResult .longWaveResult (by decide) (by rfl)
      intro premises
      have selectedDamping := atomOfPremiseIn context premises
        .dampingResult .fieldDampingResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .longSetup .longWaveSetup (by simp) (by rfl)
      have selectedFrequency := atomOfPremiseIn context premises
        .vlasovFrequency .reusedVlasovFrequency (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .longCalculation .longWaveCalculation (by simp) (by rfl)
      exact context.framework
        |>.long_wavelength_limit_combines_imported_frequency_and_landau_decrement
          selectedDamping selectedSetup selectedFrequency
            selectedCalculation
  exact
    certifyRoute context .longWavelength longWaveRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem short_wavelength_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .initialValueSolution)
    (analyticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .analyticContinuation)
    (dampingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collectiveFieldDamping)
    (setup : context.framework.ShortWaveSetup)
    (calculation : context.framework.ShortWaveAsymptoticCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortWavelength := by
  have setupClaim :=
    atomClaim context .shortSetup .shortWaveSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .shortCalculation .shortWaveCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds shortWaveRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.collectiveFieldDamping, .analyticContinuation,
        .initialValueSolution, .normalModeInsufficiency]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact dampingCertificate
    · exact analyticCertificate
    · exact initialCertificate
    · exact normalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom shortWaveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateShortWaveSetup, .supplyShortWaveCalculation,
        .deriveShortWaveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateShortWaveSetup
        .shortSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyShortWaveCalculation
        .shortCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveShortWaveResult
        [.dampingResult, .shortSetup, .shortCalculation]
          .shortResult .shortWaveResult (by decide) (by rfl)
      intro premises
      have selectedDamping := atomOfPremiseIn context premises
        .dampingResult .fieldDampingResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .shortSetup .shortWaveSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .shortCalculation .shortWaveCalculation (by simp) (by rfl)
      exact context.framework
        |>.separate_short_wavelength_analysis_yields_growing_damping_ratio
          selectedDamping selectedSetup selectedCalculation
  exact
    certifyRoute context .shortWavelength shortWaveRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem regularity_and_distribution_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .initialValueSolution)
    (analyticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .analyticContinuation)
    (dampingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collectiveFieldDamping)
    (calculation : context.framework.RegularityAndDistributionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularityAndDistribution := by
  have calculationClaim :=
    atomClaim context .regularityCalculation
      .regularityDistributionCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regularityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.collectiveFieldDamping, .initialValueSolution,
        .normalModeInsufficiency, .analyticContinuation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact dampingCertificate
    · exact initialCertificate
    · exact normalCertificate
    · exact analyticCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom regularityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRegularityCalculation, .deriveRegularityResult,
        .deriveFieldDistributionSeparation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRegularityCalculation
        .regularityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveRegularityResult
        [.dampingResult, .initialResult, .regularityCalculation]
          .regularityResult .regularityDistributionResult
          (by decide) (by rfl)
      intro premises
      have selectedDamping := atomOfPremiseIn context premises
        .dampingResult .fieldDampingResult (by simp) (by rfl)
      have selectedInitial := atomOfPremiseIn context premises
        .initialResult .initialValueResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .regularityCalculation .regularityDistributionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.regularity_sensitivity_and_velocity_pole_results_remain_independent
          selectedDamping selectedInitial selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .deriveFieldDistributionSeparation
        [.dampingResult, .regularityResult]
          .separationResult .fieldDistributionSeparation
          (by decide) (by rfl)
      intro premises
      have selectedDamping := atomOfPremiseIn context premises
        .dampingResult .fieldDampingResult (by simp) (by rfl)
      have selectedRegularity := atomOfPremiseIn context premises
        .regularityResult .regularityDistributionResult (by simp) (by rfl)
      exact context.framework
        |>.collective_field_damping_coexists_with_undamped_velocity_distribution
          selectedDamping selectedRegularity.2
  exact
    certifyRoute context .regularityAndDistribution regularityRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem causal_half_space_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HalfSpaceBoundarySetup)
    (calculation : context.framework.CausalHalfSpaceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalHalfSpace := by
  have setupClaim :=
    atomClaim context .halfSpaceSetup .halfSpaceSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .causalCalculation .causalHalfSpaceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom halfSpaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHalfSpaceSetup, .supplyCausalCalculation,
        .deriveCausalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHalfSpaceSetup
        .halfSpaceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCausalCalculation
        .causalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveCausalResult
        [.halfSpaceSetup, .causalCalculation]
          .causalResult .causalHalfSpaceResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .halfSpaceSetup .halfSpaceSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .causalCalculation .causalHalfSpaceCalculation (by simp) (by rfl)
      exact context.framework
        |>.positive_imaginary_frequency_prescription_selects_half_space_solution
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds halfSpaceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .causalHalfSpace halfSpaceRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem penetration_asymptotics_route_is_semantically_realized
    (context : SemanticContext T)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalHalfSpace)
    (calculation : context.framework.PenetrationAsymptoticCalculation)
    (numericalScope : context.framework.GeneralPenetrationNumericalScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .penetrationAsymptotics := by
  have calculationClaim :=
    atomClaim context .penetrationCalculation .penetrationCalculation
      (by rfl) calculation
  have numericalClaim :=
    atomClaim context .numericalScope .generalNumericalScope
      (by rfl) numericalScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds penetrationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.causalHalfSpace]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact causalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom penetrationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPenetrationCalculation, .retainGeneralNumericalScope,
        .derivePenetrationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPenetrationCalculation
        .penetrationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainGeneralNumericalScope
        .numericalScope (by decide) numericalClaim
    · apply certifyPremiseAwareAtomStep context .derivePenetrationResult
        [.causalResult, .penetrationCalculation, .numericalScope]
          .penetrationResult .externalPenetrationResult
          (by decide) (by rfl)
      intro premises
      have selectedCausal := atomOfPremiseIn context premises
        .causalResult .causalHalfSpaceResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .penetrationCalculation .penetrationCalculation
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .numericalScope .generalNumericalScope (by simp) (by rfl)
      exact context.framework
        |>.spatial_asymptotics_retain_distinct_resonance_branches_and_numerical_scope
          selectedCausal selectedCalculation selectedScope
  exact
    certifyRoute context .penetrationAsymptotics penetrationRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (normalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .normalModeInsufficiency)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .initialValueSolution)
    (analyticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .analyticContinuation)
    (dampingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .collectiveFieldDamping)
    (longCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelength)
    (shortCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortWavelength)
    (regularityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularityAndDistribution)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalHalfSpace)
    (penetrationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .penetrationAsymptotics) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.normalModeInsufficiency, .initialValueSolution,
        .analyticContinuation, .collectiveFieldDamping, .longWavelength,
        .shortWavelength, .regularityAndDistribution, .causalHalfSpace,
        .penetrationAsymptotics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact normalCertificate
    · exact initialCertificate
    · exact analyticCertificate
    · exact dampingCertificate
    · exact longCertificate
    · exact shortCertificate
    · exact regularityCertificate
    · exact causalCertificate
    · exact penetrationCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.normalResult, .initialResult, .analyticResult, .dampingResult,
        .longResult, .shortResult, .regularityResult, .causalResult,
        .penetrationResult]
        .completeResult .completePaperResult (by decide) (by rfl)
    intro premises
    have selectedNormal := atomOfPremiseIn context premises
      .normalResult .normalModeResult (by simp) (by rfl)
    have selectedInitial := atomOfPremiseIn context premises
      .initialResult .initialValueResult (by simp) (by rfl)
    have selectedAnalytic := atomOfPremiseIn context premises
      .analyticResult .analyticContinuationResult (by simp) (by rfl)
    have selectedDamping := atomOfPremiseIn context premises
      .dampingResult .fieldDampingResult (by simp) (by rfl)
    have selectedLong := atomOfPremiseIn context premises
      .longResult .longWaveResult (by simp) (by rfl)
    have selectedShort := atomOfPremiseIn context premises
      .shortResult .shortWaveResult (by simp) (by rfl)
    have selectedRegularity := atomOfPremiseIn context premises
      .regularityResult .regularityDistributionResult (by simp) (by rfl)
    have selectedCausal := atomOfPremiseIn context premises
      .causalResult .causalHalfSpaceResult (by simp) (by rfl)
    have selectedPenetration := atomOfPremiseIn context premises
      .penetrationResult .externalPenetrationResult (by simp) (by rfl)
    exact context.framework
      |>.paper_routes_establish_scoped_collisionless_damping_and_penetration
        selectedNormal selectedInitial selectedAnalytic selectedDamping
          selectedLong selectedShort selectedRegularity selectedCausal
            selectedPenetration
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Landau route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (collisionlessSetup :
      context.framework.CollisionlessInitialValueSetup)
    (normalAssessment : context.framework.NormalModeFailureAssessment)
    (laplaceCalculation :
      context.framework.LaplaceInitialValueCalculation)
    (entireDatum : context.framework.EntireInitialDatumSetup)
    (analyticCalculation :
      context.framework.AnalyticContinuationCalculation)
    (dampingCalculation :
      context.framework.CollectiveFieldDampingCalculation)
    (longSetup : context.framework.LongWaveSetup)
    (vlasovFrequency : context.framework.ReusedVlasovFrequencyInput)
    (longCalculation : context.framework.LongWaveDampingCalculation)
    (shortSetup : context.framework.ShortWaveSetup)
    (shortCalculation : context.framework.ShortWaveAsymptoticCalculation)
    (regularityCalculation :
      context.framework.RegularityAndDistributionCalculation)
    (halfSpaceSetup : context.framework.HalfSpaceBoundarySetup)
    (causalCalculation : context.framework.CausalHalfSpaceCalculation)
    (penetrationCalculation :
      context.framework.PenetrationAsymptoticCalculation)
    (numericalScope : context.framework.GeneralPenetrationNumericalScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have normalCertificate :=
    normal_mode_insufficiency_route_is_semantically_realized
      context collisionlessSetup normalAssessment
  have initialCertificate :=
    initial_value_solution_route_is_semantically_realized
      context normalCertificate laplaceCalculation
  have analyticCertificate :=
    analytic_continuation_route_is_semantically_realized
      context normalCertificate initialCertificate entireDatum
        analyticCalculation
  have dampingCertificate :=
    collective_field_damping_route_is_semantically_realized
      context normalCertificate initialCertificate analyticCertificate
        dampingCalculation
  have longCertificate :=
    long_wavelength_route_is_semantically_realized
      context normalCertificate initialCertificate analyticCertificate
        dampingCertificate longSetup vlasovFrequency longCalculation
  have shortCertificate :=
    short_wavelength_route_is_semantically_realized
      context normalCertificate initialCertificate analyticCertificate
        dampingCertificate shortSetup shortCalculation
  have regularityCertificate :=
    regularity_and_distribution_route_is_semantically_realized
      context normalCertificate initialCertificate analyticCertificate
        dampingCertificate regularityCalculation
  have causalCertificate :=
    causal_half_space_route_is_semantically_realized
      context halfSpaceSetup causalCalculation
  have penetrationCertificate :=
    penetration_asymptotics_route_is_semantically_realized
      context causalCertificate penetrationCalculation numericalScope
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context normalCertificate initialCertificate analyticCertificate
        dampingCertificate longCertificate shortCertificate
          regularityCertificate causalCertificate penetrationCertificate
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact normalCertificate
  · exact initialCertificate
  · exact analyticCertificate
  · exact dampingCertificate
  · exact longCertificate
  · exact shortCertificate
  · exact regularityCertificate
  · exact causalCertificate
  · exact penetrationCertificate
  · exact completeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (collisionlessSetup :
      context.framework.CollisionlessInitialValueSetup)
    (normalAssessment : context.framework.NormalModeFailureAssessment)
    (laplaceCalculation :
      context.framework.LaplaceInitialValueCalculation)
    (entireDatum : context.framework.EntireInitialDatumSetup)
    (analyticCalculation :
      context.framework.AnalyticContinuationCalculation)
    (dampingCalculation :
      context.framework.CollectiveFieldDampingCalculation)
    (longSetup : context.framework.LongWaveSetup)
    (vlasovFrequency : context.framework.ReusedVlasovFrequencyInput)
    (longCalculation : context.framework.LongWaveDampingCalculation)
    (shortSetup : context.framework.ShortWaveSetup)
    (shortCalculation : context.framework.ShortWaveAsymptoticCalculation)
    (regularityCalculation :
      context.framework.RegularityAndDistributionCalculation)
    (halfSpaceSetup : context.framework.HalfSpaceBoundarySetup)
    (causalCalculation : context.framework.CausalHalfSpaceCalculation)
    (penetrationCalculation :
      context.framework.PenetrationAsymptoticCalculation)
    (numericalScope : context.framework.GeneralPenetrationNumericalScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context collisionlessSetup
      normalAssessment laplaceCalculation entireDatum analyticCalculation
        dampingCalculation longSetup vlasovFrequency longCalculation
          shortSetup shortCalculation regularityCalculation halfSpaceSetup
            causalCalculation penetrationCalculation numericalScope
  intro routeId
  cases routeId with
  | normalModeInsufficiency =>
      exact routesCertified .normalModeInsufficiency (by native_decide)
  | initialValueSolution =>
      exact routesCertified .initialValueSolution (by native_decide)
  | analyticContinuation =>
      exact routesCertified .analyticContinuation (by native_decide)
  | collectiveFieldDamping =>
      exact routesCertified .collectiveFieldDamping (by native_decide)
  | longWavelength =>
      exact routesCertified .longWavelength (by native_decide)
  | shortWavelength =>
      exact routesCertified .shortWavelength (by native_decide)
  | regularityAndDistribution =>
      exact routesCertified .regularityAndDistribution (by native_decide)
  | causalHalfSpace =>
      exact routesCertified .causalHalfSpace (by native_decide)
  | penetrationAsymptotics =>
      exact routesCertified .penetrationAsymptotics (by native_decide)
  | completeAssessment =>
      exact routesCertified .completeAssessment (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.LandauDamping1946
