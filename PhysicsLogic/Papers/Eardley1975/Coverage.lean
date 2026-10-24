import PhysicsLogic.Papers.Eardley1975
import PhysicsLogic.Papers.Eardley1975.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Eardley 1975

Every source-map atom is interpreted by paper-local proposition-valued
semantics.  Dependent routes consume certified predecessor outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Eardley1975

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BinaryPulsarTypes) where
  framework : BinaryPulsarFramework T

namespace SemanticContext

variable {T : BinaryPulsarTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .generalizedEIHSetup =>
      context.framework.GeneralizedEIHSetup
  | .fieldDependentMassCalculation =>
      context.framework.FieldDependentMassCalculation
  | .sensitivityDependentNongeodeticMotion =>
      context.framework.SensitivityDependentNongeodeticMotion
  | .compactSensitivitySetup =>
      context.framework.CompactSensitivitySetup
  | .neutronStarSensitivityCalculation =>
      context.framework.NeutronStarSensitivityCalculation
  | .blackHoleAndOrdinarySensitivityCalculation =>
      context.framework.BlackHoleAndOrdinarySensitivityCalculation
  | .distinctCompactSensitivities =>
      context.framework.DistinctCompactSensitivitiesResult
  | .dipoleRadiationSetup =>
      context.framework.DipoleRadiationSetup
  | .dipoleRadiationCalculation =>
      context.framework.DipoleRadiationCalculation
  | .psrObservedParameters =>
      context.framework.PsrObservedParameters
  | .psrDipoleAssessment =>
      context.framework.PsrDipoleAssessment
  | .dipoleDecayResult =>
      context.framework.DipoleDecayResult
  | .varyingGClockSetup =>
      context.framework.VaryingGClockSetup
  | .varyingGClockCalculation =>
      context.framework.VaryingGClockCalculation
  | .ordinarySpinDownTimescaleCondition =>
      context.framework.OrdinarySpinDownTimescaleCondition
  | .timingInterpretation =>
      context.framework.TimingInterpretation
  | .localGravitationalClockInterpretation =>
      context.framework.PulsarClockVariationBridge
  | .varyingGClockResult =>
      context.framework.VaryingGClockResult
  | .complementaryAssessment =>
      context.framework.ComplementaryObservationalAssessment
  | .nongravitationalMaskingExcluded =>
      context.framework.nongravitationalMaskingExcludedAt
        context.framework.psr1913
          context.framework.weakOrbitCompactBodyRegime
  | .complementaryObservationResult =>
      context.framework.ComplementaryObservationResult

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
The compact-sensitivity source atom retains Eardley's literal equations
(8)-(9) beside the qualitative response distinctions.
-/
theorem
    distinct_compact_sensitivities_atom_retains_equations_eight_and_nine
    (context : SemanticContext T)
    (result : context.interpretAtom .distinctCompactSensitivities) :
    context.framework.EquationsEightAndNineSensitivityFormulaAt := by
  change context.framework.DistinctCompactSensitivitiesResult at result
  exact
    context.framework
      |>.distinct_compact_sensitivities_result_retains_equations_eight_and_nine
        result

theorem compact_sensitivity_atom_retains_original_neutron_star_table
    (context : SemanticContext T)
    (result : context.interpretAtom .distinctCompactSensitivities) :
    context.framework.PrintedNeutronStarTableAt := by
  change context.framework.DistinctCompactSensitivitiesResult at result
  exact result.2.2.2.2.2

theorem dipole_result_atom_retains_scalar_charge_eccentric_decay_and_psr_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .dipoleDecayResult) :
    context.framework.ScalarDipoleSourceFormulaAt /\
      context.framework.PsrDipoleSourceFormulaAt := by
  change context.framework.DipoleDecayResult at result
  exact
    context.framework
      |>.dipole_decay_result_retains_scalar_charge_eccentric_decay_and_psr_estimate
        result

theorem dipole_result_atom_proves_nonzero_scalar_dipole_and_negative_decay
    (context : SemanticContext T)
    (result : context.interpretAtom .dipoleDecayResult) :
    context.framework.scalarDipoleFormulaReadout.scalarDipoleMomentValue ≠ 0 /\
      context.framework.scalarDipoleFormulaReadout.fractionalOrbitalDecayPerYearValue <
        0 := by
  change context.framework.DipoleDecayResult at result
  exact
    context.framework
      |>.selected_dipole_result_establishes_nonzero_dipole_and_negative_decay
        result

theorem clock_result_atom_retains_printed_gravity_inertia_and_pulse_equations
    (context : SemanticContext T)
    (result : context.interpretAtom .varyingGClockResult) :
    context.framework.PulsarClockSourceFormulaAt := by
  change context.framework.VaryingGClockResult at result
  exact
    context.framework
      |>.clock_result_retains_printed_gravity_inertia_and_pulse_equations result

theorem black_hole_psr_atoms_suppress_clock_without_suppressing_orbital_decay
    (context : SemanticContext T)
    (dipole : context.interpretAtom .dipoleDecayResult)
    (clock : context.interpretAtom .varyingGClockResult)
    (blackHole :
      context.framework.bodySensitivityValueAt context.framework.companion = 1)
    (pulsarDifferent :
      context.framework.bodySensitivityValueAt context.framework.pulsar ≠ 1) :
    context.framework.psrDipoleEstimateFormulaReadout.fractionalOrbitalDecayPerYearValue <
        0 /\
      context.framework.pulsarClockFormulaReadout.fractionalLocalGravityVariationValue =
          0 /\
        context.framework.pulsarClockFormulaReadout.fractionalPulsePeriodVariationValue =
          0 := by
  change context.framework.DipoleDecayResult at dipole
  change context.framework.VaryingGClockResult at clock
  exact
    context.framework
      |>.black_hole_psr_companion_suppresses_clock_but_preserves_negative_decay
        dipole clock blackHole pulsarDifferent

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
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyDependentRoute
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

theorem generalized_EIH_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GeneralizedEIHSetup)
    (calculation : context.framework.FieldDependentMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedEIH := by
  have setupClaim :=
    atomClaim context .eihSetup .generalizedEIHSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .massCalculation .fieldDependentMassCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalizedEIHRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEIHSetup, .supplyMassCalculation, .deriveNongeodeticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEIHSetup .eihSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMassCalculation
        .massCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveNongeodeticResult
        [.eihSetup, .massCalculation] .nongeodeticResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.eihSetup, .massCalculation]
          premises .eihSetup .generalizedEIHSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.eihSetup, .massCalculation]
          premises .massCalculation .fieldDependentMassCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .nongeodeticResult
          .sensitivityDependentNongeodeticMotion (by rfl)
          (context.framework
            |>.field_dependent_mass_function_yields_sensitivity_dependent_nongeodetic_motion
              setupFromPremises calculationFromPremises)
  exact
    certifyIndependentRoute context .generalizedEIH
      generalizedEIHRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem compact_sensitivities_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CompactSensitivitySetup)
    (neutron : context.framework.NeutronStarSensitivityCalculation)
    (blackHole :
      context.framework.BlackHoleAndOrdinarySensitivityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactSensitivities := by
  have setupClaim :=
    atomClaim context .sensitivitySetup .compactSensitivitySetup
      (by rfl) setup
  have neutronClaim :=
    atomClaim context .neutronCalculation
      .neutronStarSensitivityCalculation (by rfl) neutron
  have blackHoleClaim :=
    atomClaim context .blackHoleCalculation
      .blackHoleAndOrdinarySensitivityCalculation (by rfl) blackHole
  have stepsSound :
      argument.StepsSound context.interpretAtom
        compactSensitivityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSensitivitySetup, .supplyNeutronCalculation,
        .supplyBlackHoleCalculation, .deriveSensitivityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSensitivitySetup
        .sensitivitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNeutronCalculation
        .neutronCalculation (by decide) neutronClaim
    · exact certifyPremiseFreeStep context .supplyBlackHoleCalculation
        .blackHoleCalculation (by decide) blackHoleClaim
    · apply certifyPremiseAwareStep context .deriveSensitivityResult
        [.sensitivitySetup, .neutronCalculation, .blackHoleCalculation]
          .sensitivityResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.sensitivitySetup, .neutronCalculation, .blackHoleCalculation]
          premises .sensitivitySetup .compactSensitivitySetup
            (by simp) (by rfl)
      have neutronFromPremises :=
        atomOfPremise context
          [.sensitivitySetup, .neutronCalculation, .blackHoleCalculation]
          premises .neutronCalculation .neutronStarSensitivityCalculation
            (by simp) (by rfl)
      have blackHoleFromPremises :=
        atomOfPremise context
          [.sensitivitySetup, .neutronCalculation, .blackHoleCalculation]
          premises .blackHoleCalculation
            .blackHoleAndOrdinarySensitivityCalculation
              (by simp) (by rfl)
      exact
        atomClaim context .sensitivityResult .distinctCompactSensitivities
          (by rfl)
          (context.framework
            |>.compact_object_calculations_supply_distinct_sensitivities_with_equations_eight_and_nine
              setupFromPremises neutronFromPremises blackHoleFromPremises)
  exact
    certifyIndependentRoute context .compactSensitivities
      compactSensitivityRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem dipole_radiation_route_is_semantically_realized
    (context : SemanticContext T)
    (eihCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedEIH)
    (sensitivityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactSensitivities)
    (setup : context.framework.DipoleRadiationSetup)
    (calculation : context.framework.DipoleRadiationCalculation)
    (observed : context.framework.PsrObservedParameters)
    (assessment : context.framework.PsrDipoleAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dipoleRadiation := by
  have setupClaim :=
    atomClaim context .dipoleSetup .dipoleRadiationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .dipoleCalculation .dipoleRadiationCalculation
      (by rfl) calculation
  have observedClaim :=
    atomClaim context .observedParameters .psrObservedParameters
      (by rfl) observed
  have assessmentClaim :=
    atomClaim context .psrAssessment .psrDipoleAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom dipoleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDipoleSetup, .supplyDipoleCalculation,
        .stateObservedParameters, .supplyPsrAssessment,
        .deriveDipoleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDipoleSetup
        .dipoleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDipoleCalculation
        .dipoleCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateObservedParameters
        .observedParameters (by decide) observedClaim
    · exact certifyPremiseFreeStep context .supplyPsrAssessment
        .psrAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveDipoleResult
        [.eihSetup, .massCalculation, .sensitivityResult,
          .dipoleSetup, .dipoleCalculation, .observedParameters,
          .psrAssessment]
          .dipoleResult (by decide)
      intro premises
      have eihFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .eihSetup .generalizedEIHSetup (by simp) (by rfl)
      have massFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .massCalculation .fieldDependentMassCalculation
            (by simp) (by rfl)
      have sensitivityFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .sensitivityResult .distinctCompactSensitivities
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .dipoleSetup .dipoleRadiationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .dipoleCalculation .dipoleRadiationCalculation
            (by simp) (by rfl)
      have observedFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .observedParameters .psrObservedParameters
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .sensitivityResult,
            .dipoleSetup, .dipoleCalculation, .observedParameters,
            .psrAssessment]
          premises .psrAssessment .psrDipoleAssessment
            (by simp) (by rfl)
      exact
        atomClaim context .dipoleResult .dipoleDecayResult
          (by rfl)
          (context.framework
            |>.unequal_compact_sensitivities_generate_lower_order_dipole_decay_with_stated_exceptions
              eihFromPremises massFromPremises sensitivityFromPremises.1
                setupFromPremises calculationFromPremises
                  observedFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dipoleRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.generalizedEIH, .compactSensitivities]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact eihCertificate
    · exact sensitivityCertificate
  exact
    certifyDependentRoute context .dipoleRadiation dipoleRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem varying_G_clock_route_is_semantically_realized
    (context : SemanticContext T)
    (eihCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedEIH)
    (setup : context.framework.VaryingGClockSetup)
    (calculation : context.framework.VaryingGClockCalculation)
    (interpretation : context.framework.TimingInterpretation)
    (equivalenceBridge : context.framework.PulsarClockVariationBridge)
    (timescale : context.framework.OrdinarySpinDownTimescaleCondition) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .varyingGClock := by
  have setupClaim :=
    atomClaim context .clockSetup .varyingGClockSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .clockCalculation .varyingGClockCalculation
      (by rfl) calculation
  have timescaleClaim :=
    atomClaim context .spinDownTimescale
      .ordinarySpinDownTimescaleCondition (by rfl) timescale
  have interpretationClaim :=
    atomClaim context .timingInterpretation .timingInterpretation
      (by rfl) interpretation
  have equivalenceClaim :=
    atomClaim context .equivalenceInterpretation
      .localGravitationalClockInterpretation
        (by rfl) equivalenceBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom clockRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateClockSetup, .supplyClockCalculation,
        .stateSpinDownTimescale, .stateTimingInterpretation,
        .interpretLocalGravitationalClockVariation, .deriveClockResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateClockSetup
        .clockSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyClockCalculation
        .clockCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateSpinDownTimescale
        .spinDownTimescale (by decide) timescaleClaim
    · exact certifyPremiseFreeStep context .stateTimingInterpretation
        .timingInterpretation (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context
        .interpretLocalGravitationalClockVariation
          .equivalenceInterpretation (by decide) equivalenceClaim
    · apply certifyPremiseAwareStep context .deriveClockResult
        [.eihSetup, .massCalculation, .clockSetup,
          .clockCalculation, .spinDownTimescale, .timingInterpretation,
          .equivalenceInterpretation]
          .clockResult (by decide)
      intro premises
      have eihFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .eihSetup .generalizedEIHSetup (by simp) (by rfl)
      have massFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .massCalculation .fieldDependentMassCalculation
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .clockSetup .varyingGClockSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .clockCalculation .varyingGClockCalculation
            (by simp) (by rfl)
      have timescaleFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .spinDownTimescale .ordinarySpinDownTimescaleCondition
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .timingInterpretation .timingInterpretation
            (by simp) (by rfl)
      have equivalenceFromPremises :=
        atomOfPremise context
          [.eihSetup, .massCalculation, .clockSetup,
            .clockCalculation, .spinDownTimescale, .timingInterpretation,
            .equivalenceInterpretation]
          premises .equivalenceInterpretation
            .localGravitationalClockInterpretation
              (by simp) (by rfl)
      exact
        atomClaim context .clockResult .varyingGClockResult
          (by rfl)
          (context.framework
            |>.varying_local_G_inputs_establish_clock_result
              eihFromPremises massFromPremises setupFromPremises
                calculationFromPremises interpretationFromPremises
                  equivalenceFromPremises timescaleFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds clockRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.generalizedEIH]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact eihCertificate
  exact
    certifyDependentRoute context .varyingGClock clockRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem observational_complementarity_route_is_semantically_realized
    (context : SemanticContext T)
    (dipoleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dipoleRadiation)
    (clockCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingGClock)
    (eihCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedEIH)
    (sensitivityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactSensitivities)
    (assessment :
      context.framework.ComplementaryObservationalAssessment)
    (maskingExcluded :
      context.framework.nongravitationalMaskingExcludedAt
        context.framework.psr1913
          context.framework.weakOrbitCompactBodyRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalComplementarity := by
  have assessmentClaim :=
    atomClaim context .complementaryAssessment .complementaryAssessment
      (by rfl) assessment
  have maskingClaim :=
    atomClaim context .maskingScope .nongravitationalMaskingExcluded
      (by rfl) maskingExcluded
  have stepsSound :
      argument.StepsSound context.interpretAtom
        complementaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComplementaryAssessment, .retainMaskingScope,
        .deriveComplementaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateComplementaryAssessment
        .complementaryAssessment (by decide) assessmentClaim
    · exact certifyPremiseFreeStep context .retainMaskingScope
        .maskingScope (by decide) maskingClaim
    · apply certifyPremiseAwareStep context .deriveComplementaryResult
        [.dipoleResult, .clockResult,
          .complementaryAssessment, .maskingScope]
          .complementaryResult (by decide)
      intro premises
      have dipoleFromPremises :=
        atomOfPremise context
          [.dipoleResult, .clockResult,
            .complementaryAssessment, .maskingScope]
          premises .dipoleResult .dipoleDecayResult (by simp) (by rfl)
      have clockFromPremises :=
        atomOfPremise context
          [.dipoleResult, .clockResult,
            .complementaryAssessment, .maskingScope]
          premises .clockResult .varyingGClockResult (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.dipoleResult, .clockResult,
            .complementaryAssessment, .maskingScope]
          premises .complementaryAssessment .complementaryAssessment
            (by simp) (by rfl)
      have maskingFromPremises :=
        atomOfPremise context
          [.dipoleResult, .clockResult,
            .complementaryAssessment, .maskingScope]
          premises .maskingScope .nongravitationalMaskingExcluded
            (by simp) (by rfl)
      exact
        atomClaim context .complementaryResult
          .complementaryObservationResult (by rfl)
          (context.framework
            |>.complementary_binary_effects_support_a_qualified_test_and_structure_probe
              dipoleFromPremises clockFromPremises assessmentFromPremises
                maskingFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complementaryRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.dipoleRadiation, .varyingGClock,
          .generalizedEIH, .compactSensitivities]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact dipoleCertificate
    · exact clockCertificate
    · exact eihCertificate
    · exact sensitivityCertificate
  exact
    certifyDependentRoute context .observationalComplementarity
      complementaryRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (eihCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedEIH)
    (sensitivityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactSensitivities)
    (dipoleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dipoleRadiation)
    (clockCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .varyingGClock)
    (complementaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalComplementarity) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | generalizedEIH => exact eihCertificate
  | compactSensitivities => exact sensitivityCertificate
  | dipoleRadiation => exact dipoleCertificate
  | varyingGClock => exact clockCertificate
  | observationalComplementarity => exact complementaryCertificate

end SemanticContext

end PhysicsLogic.Papers.Eardley1975
