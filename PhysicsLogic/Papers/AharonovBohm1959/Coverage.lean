import PhysicsLogic.Papers.AharonovBohm1959
import PhysicsLogic.Papers.AharonovBohm1959.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Aharonov-Bohm 1959

Every source-map atom receives proposition-valued paper-local semantics and
every named route has a checked realization from explicit setup,
calculation, interpretation, approximation, and scope hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AharonovBohm1959

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : AharonovBohmTypes) where
  framework : ElectromagneticPotentialFramework T

namespace SemanticContext

variable {T : AharonovBohmTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .scalarPotentialSetup =>
      context.framework.ScalarPotentialSetup
  | .scalarPotentialCalculation =>
      context.framework.ScalarPotentialCalculation
  | .scalarObservationBridge =>
      context.framework.ScalarObservationBridge
  | .scalarPotentialInterference =>
      context.framework.ScalarPotentialResult
  | .covariantPhaseSetup =>
      context.framework.CovariantPhaseSetup
  | .covariantPhaseCalculation =>
      context.framework.CovariantPhaseCalculation
  | .covariantPhaseOrganization =>
      context.framework.CovariantPhaseResult
  | .magneticInterferenceSetup =>
      context.framework.MagneticInterferenceSetup
  | .magneticPhaseCalculation =>
      context.framework.MagneticPhaseCalculation
  | .printedShieldedFluxPhaseFormula =>
      context.framework.PrintedShieldedFluxPhaseFormulaAt
  | .magneticObservationCalculation =>
      context.framework.MagneticObservationCalculation
  | .magneticInterpretationBridge =>
      context.framework.MagneticInterpretationBridge
  | .fieldFreeMagneticInterference =>
      context.framework.MagneticInterferenceResult
  | .shieldingSetup =>
      context.framework.ShieldingSetup
  | .shieldingAssessment =>
      context.framework.ShieldingCalculation
  | .shieldingPreservesPhase =>
      context.framework.ShieldingResult
  | .gratingSetup =>
      context.framework.GratingSetup
  | .gratingCalculation =>
      context.framework.GratingCalculation
  | .diffractionMomentumShift =>
      context.framework.GratingResult
  | .practicalTestSetup =>
      context.framework.PracticalTestSetup
  | .practicalTestAssessment =>
      context.framework.PracticalTestAssessment
  | .predictedControlledFluxDependence =>
      context.framework.PredictedControlledFluxDependenceResult
  | .exactScatteringSetup =>
      context.framework.ExactScatteringSetup
  | .exactScatteringCalculation =>
      context.framework.ExactScatteringCalculation
  | .exactScatteringConfirmation =>
      context.framework.ExactScatteringResult
  | .interpretationSetup =>
      context.framework.InterpretationSetup
  | .interpretationAssessment =>
      context.framework.InterpretationAssessment
  | .unresolvedInterpretationChoice =>
      context.framework.InterpretationResult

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
The scalar-result atom retains the printed pp. 485-486 two-tube action and
relative-phase formula beside the force-free interference conclusion.
-/
theorem scalar_result_atom_retains_printed_two_tube_phase_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .scalarPotentialInterference) :
    context.framework.PrintedScalarTwoTubePhaseFormulaAt := by
  change context.framework.ScalarPotentialResult at result
  exact
    context.framework
      |>.scalar_potential_result_retains_printed_two_tube_phase_formula result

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
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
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

theorem scalar_potential_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ScalarPotentialSetup)
    (calculation : context.framework.ScalarPotentialCalculation)
    (bridge : context.framework.ScalarObservationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalarPotential := by
  have setupClaim :=
    atomClaim context .scalarSetup .scalarPotentialSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .scalarCalculation .scalarPotentialCalculation
      (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .scalarBridge .scalarObservationBridge
      (by rfl) bridge
  apply certifyRoute context .scalarPotential scalarRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateScalarSetup, .supplyScalarCalculation, .stateScalarBridge,
        .deriveScalarResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScalarSetup
        .scalarSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyScalarCalculation
        .scalarCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateScalarBridge
        .scalarBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveScalarResult
        [.scalarSetup, .scalarCalculation, .scalarBridge]
          .scalarResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.scalarSetup, .scalarCalculation, .scalarBridge] premises
          .scalarSetup .scalarPotentialSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.scalarSetup, .scalarCalculation, .scalarBridge] premises
          .scalarCalculation .scalarPotentialCalculation
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.scalarSetup, .scalarCalculation, .scalarBridge] premises
          .scalarBridge .scalarObservationBridge (by simp) (by rfl)
      exact atomClaim context .scalarResult .scalarPotentialInterference
        (by rfl)
        (context.framework
          |>.time_dependent_scalar_potentials_shift_force_free_interference
            setupFromPremises calculationFromPremises bridgeFromPremises)
  · rfl
  · rfl
  · rfl

theorem covariant_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (scalarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scalarPotential)
    (calculation : context.framework.CovariantPhaseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .covariantPhase := by
  have calculationClaim :=
    atomClaim context .covariantCalculation .covariantPhaseCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds covariantRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.scalarPotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact scalarCertificate
  apply certifyRoute context .covariantPhase
    covariantRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateCovariantSetup, .supplyCovariantCalculation,
        .deriveCovariantResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateCovariantSetup
        [.scalarResult] .covariantSetup (by decide)
      intro premises
      have scalarFromPremises := atomOfPremise context
        [.scalarResult] premises .scalarResult .scalarPotentialInterference
          (by simp) (by rfl)
      exact atomClaim context .covariantSetup .covariantPhaseSetup
        (by rfl) scalarFromPremises
    · exact certifyPremiseFreeStep context .supplyCovariantCalculation
        .covariantCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCovariantResult
        [.covariantSetup, .covariantCalculation] .covariantResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.covariantSetup, .covariantCalculation] premises .covariantSetup
          .covariantPhaseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.covariantSetup, .covariantCalculation] premises
          .covariantCalculation .covariantPhaseCalculation
            (by simp) (by rfl)
      exact atomClaim context .covariantResult .covariantPhaseOrganization
        (by rfl)
        (context.framework
          |>.scalar_phase_has_covariant_closed_loop_organization
            setupFromPremises calculationFromPremises)
  · rfl
  · rfl
  · rfl

theorem magnetic_interference_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MagneticInterferenceSetup)
    (calculation : context.framework.MagneticPhaseCalculation)
    (observation : context.framework.MagneticObservationCalculation)
    (interpretation : context.framework.MagneticInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticInterference := by
  have setupClaim :=
    atomClaim context .magneticSetup .magneticInterferenceSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .magneticCalculation .magneticPhaseCalculation
      (by rfl) calculation
  have observationClaim :=
    atomClaim context .magneticObservation .magneticObservationCalculation
      (by rfl) observation
  have bridgeClaim :=
    atomClaim context .magneticBridge .magneticInterpretationBridge
      (by rfl) interpretation
  apply certifyRoute context .magneticInterference magneticRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateMagneticSetup, .supplyMagneticCalculation,
        .retainPrintedShieldedFluxPhaseFormula,
        .supplyMagneticObservation, .stateMagneticBridge,
        .deriveMagneticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMagneticSetup
        .magneticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMagneticCalculation
        .magneticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedShieldedFluxPhaseFormula
        [.magneticSetup, .magneticCalculation]
        .magneticPhaseFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.magneticSetup, .magneticCalculation] premises .magneticSetup
          .magneticInterferenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.magneticSetup, .magneticCalculation] premises .magneticCalculation
          .magneticPhaseCalculation (by simp) (by rfl)
      exact atomClaim context .magneticPhaseFormula
        .printedShieldedFluxPhaseFormula (by rfl)
          (context.framework
            |>.magnetic_phase_calculation_retains_printed_shielded_flux_formula
              setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyMagneticObservation
        .magneticObservation (by decide) observationClaim
    · exact certifyPremiseFreeStep context .stateMagneticBridge
        .magneticBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveMagneticResult
        [.magneticSetup, .magneticCalculation, .magneticObservation,
          .magneticBridge]
          .magneticResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.magneticSetup, .magneticCalculation, .magneticObservation,
          .magneticBridge] premises .magneticSetup
            .magneticInterferenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.magneticSetup, .magneticCalculation, .magneticObservation,
          .magneticBridge] premises .magneticCalculation
            .magneticPhaseCalculation (by simp) (by rfl)
      have observationFromPremises := atomOfPremise context
        [.magneticSetup, .magneticCalculation, .magneticObservation,
          .magneticBridge] premises .magneticObservation
            .magneticObservationCalculation (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.magneticSetup, .magneticCalculation, .magneticObservation,
          .magneticBridge] premises .magneticBridge
            .magneticInterpretationBridge (by simp) (by rfl)
      exact atomClaim context .magneticResult .fieldFreeMagneticInterference
        (by rfl)
        (context.framework
          |>.shielded_flux_shifts_field_free_electron_interference
            setupFromPremises calculationFromPremises
              observationFromPremises interpretationFromPremises)
  · rfl
  · rfl
  · rfl

theorem shielding_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ShieldingSetup)
    (calculation : context.framework.ShieldingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shielding := by
  have setupClaim :=
    atomClaim context .shieldingSetup .shieldingSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .shieldingAssessment .shieldingAssessment
      (by rfl) calculation
  apply certifyRoute context .shielding shieldingRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateShieldingSetup, .supplyShieldingAssessment,
        .deriveShieldingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateShieldingSetup
        .shieldingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyShieldingAssessment
        .shieldingAssessment (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveShieldingResult
        [.shieldingSetup, .shieldingAssessment] .shieldingResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.shieldingSetup, .shieldingAssessment] premises .shieldingSetup
          .shieldingSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.shieldingSetup, .shieldingAssessment] premises
          .shieldingAssessment .shieldingAssessment
            (by simp) (by rfl)
      exact atomClaim context .shieldingResult .shieldingPreservesPhase
        (by rfl)
        (context.framework
          |>.perfect_field_exclusion_preserves_magnetic_phase
            setupFromPremises calculationFromPremises)
  · rfl
  · rfl
  · rfl

theorem grating_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GratingSetup)
    (calculation : context.framework.GratingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .grating := by
  have setupClaim :=
    atomClaim context .gratingSetup .gratingSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .gratingCalculation .gratingCalculation
      (by rfl) calculation
  apply certifyRoute context .grating gratingRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateGratingSetup, .supplyGratingCalculation, .deriveGratingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGratingSetup
        .gratingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyGratingCalculation
        .gratingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGratingResult
        [.gratingSetup, .gratingCalculation] .gratingResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.gratingSetup, .gratingCalculation] premises .gratingSetup
          .gratingSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.gratingSetup, .gratingCalculation] premises .gratingCalculation
          .gratingCalculation (by simp) (by rfl)
      exact atomClaim context .gratingResult .diffractionMomentumShift
        (by rfl)
        (context.framework
          |>.shielded_flux_grating_shifts_diffracted_momentum
            setupFromPremises calculationFromPremises)
  · rfl
  · rfl
  · rfl

theorem practical_test_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticInterference)
    (setup : context.framework.PracticalTestSetup)
    (assessment : context.framework.PracticalTestAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalTest := by
  have setupClaim :=
    atomClaim context .practicalSetup .practicalTestSetup
      (by rfl) setup
  have assessmentClaim :=
    atomClaim context .practicalAssessment .practicalTestAssessment
      (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds practicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.magneticInterference]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact magneticCertificate
  apply certifyRoute context .practicalTest
    practicalRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.statePracticalSetup, .supplyPracticalAssessment,
        .derivePracticalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePracticalSetup
        .practicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPracticalAssessment
        .practicalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .derivePracticalResult
        [.magneticResult, .practicalSetup, .practicalAssessment]
          .practicalResult (by decide)
      intro premises
      have magneticFromPremises := atomOfPremise context
        [.magneticResult, .practicalSetup, .practicalAssessment]
          premises .magneticResult .fieldFreeMagneticInterference
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.magneticResult, .practicalSetup, .practicalAssessment]
          premises .practicalSetup .practicalTestSetup
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.magneticResult, .practicalSetup, .practicalAssessment]
          premises .practicalAssessment .practicalTestAssessment
            (by simp) (by rfl)
      exact atomClaim context .practicalResult
        .predictedControlledFluxDependence (by rfl)
        (context.framework
          |>.practical_flux_variation_realizes_predicted_controlled_dependence
            magneticFromPremises setupFromPremises assessmentFromPremises)
  · rfl
  · rfl
  · rfl

theorem exact_scattering_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExactScatteringSetup)
    (calculation : context.framework.ExactScatteringCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactScattering := by
  have setupClaim :=
    atomClaim context .exactSetup .exactScatteringSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .exactCalculation .exactScatteringCalculation
      (by rfl) calculation
  apply certifyRoute context .exactScattering exactRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateExactSetup, .supplyExactCalculation, .deriveExactResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExactSetup
        .exactSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyExactCalculation
        .exactCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExactResult
        [.exactSetup, .exactCalculation] .exactResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.exactSetup, .exactCalculation] premises .exactSetup
          .exactScatteringSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exactSetup, .exactCalculation] premises .exactCalculation
          .exactScatteringCalculation (by simp) (by rfl)
      exact atomClaim context .exactResult .exactScatteringConfirmation
        (by rfl)
        (context.framework
          |>.exact_fixed_flux_scattering_confirms_the_two_path_phase
            setupFromPremises calculationFromPremises)
  · rfl
  · rfl
  · rfl

theorem interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticInterference)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactScattering)
    (gaugeInvariant :
      context.framework.gaugeInvariantQuantumTheory
        context.framework.electronSystem)
    (canonical :
      context.framework.quantumCanonicalEquationUsesPotentials
        context.framework.electronSystem)
    (assessment : context.framework.InterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretation := by
  have assessmentClaim :=
    atomClaim context .interpretationAssessment .interpretationAssessment
      (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.magneticInterference, .exactScattering]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact magneticCertificate
    · exact exactCertificate
  apply certifyRoute context .interpretation
    interpretationRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateInterpretationSetup, .supplyInterpretationAssessment,
        .retainInterpretationScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateInterpretationSetup
        [.magneticResult, .exactResult] .interpretationSetup
          (by decide)
      intro premises
      have magneticFromPremises := atomOfPremise context
        [.magneticResult, .exactResult] premises .magneticResult
          .fieldFreeMagneticInterference (by simp) (by rfl)
      have exactFromPremises := atomOfPremise context
        [.magneticResult, .exactResult] premises .exactResult
          .exactScatteringConfirmation (by simp) (by rfl)
      exact atomClaim context .interpretationSetup .interpretationSetup
        (by rfl)
        ⟨magneticFromPremises, exactFromPremises, gaugeInvariant,
          canonical⟩
    · exact certifyPremiseFreeStep context .supplyInterpretationAssessment
        .interpretationAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainInterpretationScope
        [.interpretationSetup, .interpretationAssessment]
          .interpretationResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.interpretationSetup, .interpretationAssessment] premises
          .interpretationSetup .interpretationSetup
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.interpretationSetup, .interpretationAssessment] premises
          .interpretationAssessment .interpretationAssessment
            (by simp) (by rfl)
      exact atomClaim context .interpretationResult
        .unresolvedInterpretationChoice (by rfl)
        (context.framework
          |>.field_free_effect_leaves_two_interpretive_directions_open
            setupFromPremises assessmentFromPremises)
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (scalarSetup : context.framework.ScalarPotentialSetup)
    (scalarCalculation : context.framework.ScalarPotentialCalculation)
    (scalarBridge : context.framework.ScalarObservationBridge)
    (covariantCalculation : context.framework.CovariantPhaseCalculation)
    (magneticSetup : context.framework.MagneticInterferenceSetup)
    (magneticCalculation : context.framework.MagneticPhaseCalculation)
    (magneticObservation :
      context.framework.MagneticObservationCalculation)
    (magneticInterpretation :
      context.framework.MagneticInterpretationBridge)
    (shieldingSetup : context.framework.ShieldingSetup)
    (shieldingCalculation : context.framework.ShieldingCalculation)
    (gratingSetup : context.framework.GratingSetup)
    (gratingCalculation : context.framework.GratingCalculation)
    (practicalSetup : context.framework.PracticalTestSetup)
    (practicalAssessment : context.framework.PracticalTestAssessment)
    (exactSetup : context.framework.ExactScatteringSetup)
    (exactCalculation : context.framework.ExactScatteringCalculation)
    (gaugeInvariant :
      context.framework.gaugeInvariantQuantumTheory
        context.framework.electronSystem)
    (canonical :
      context.framework.quantumCanonicalEquationUsesPotentials
        context.framework.electronSystem)
    (interpretationAssessment :
      context.framework.InterpretationAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have scalarCertificate :=
    scalar_potential_route_is_semantically_realized
      context scalarSetup scalarCalculation scalarBridge
  have covariantCertificate :=
    covariant_phase_route_is_semantically_realized
      context scalarCertificate covariantCalculation
  have magneticCertificate :=
    magnetic_interference_route_is_semantically_realized
      context magneticSetup magneticCalculation magneticObservation
        magneticInterpretation
  have shieldingCertificate :=
    shielding_route_is_semantically_realized
      context shieldingSetup shieldingCalculation
  have gratingCertificate :=
    grating_route_is_semantically_realized
      context gratingSetup gratingCalculation
  have practicalCertificate :=
    practical_test_route_is_semantically_realized
      context magneticCertificate practicalSetup practicalAssessment
  have exactCertificate :=
    exact_scattering_route_is_semantically_realized
      context exactSetup exactCalculation
  have interpretationCertificate :=
    interpretation_route_is_semantically_realized
      context magneticCertificate exactCertificate gaugeInvariant canonical
        interpretationAssessment
  change routedArgument.RoutesSemanticallyCertified
    context.interpretAtom
      [.scalarPotential, .covariantPhase, .magneticInterference, .shielding,
        .grating, .practicalTest, .exactScattering, .interpretation]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scalarCertificate
  · exact covariantCertificate
  · exact magneticCertificate
  · exact shieldingCertificate
  · exact gratingCertificate
  · exact practicalCertificate
  · exact exactCertificate
  · exact interpretationCertificate

end SemanticContext

end PhysicsLogic.Papers.AharonovBohm1959
