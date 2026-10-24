import PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998
import PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Itzhaki et al. 1998

Every source-map atom is interpreted in paper-local Dp-brane semantics. Each
named route has a checked realization from explicit setup, calculation,
controlled-approximation, and physical-obstruction hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998

open PhysicsLogic.Logic

structure SemanticContext where
  framework : PaperFramework

namespace SemanticContext

variable (context : SemanticContext)

def interpretAtom : Atom → Prop
  | .generalDpSetup =>
      context.framework.GeneralDpSetup
  | .d2LocalSetup =>
      context.framework.D2LocalSetup
  | .d2Setup =>
      context.framework.D2Setup
  | .d2FieldTheoryLimit =>
      context.framework.FieldTheoryLimitAt .d2
  | .d2LimitCalculation =>
      context.framework.D2FieldTheoryLimitCalculation
  | .sharedD2WorldvolumeDecoupling =>
      context.framework.toBraneWorldvolumeDecouplingContext
        |>.EstablishedBraneWorldvolumeDecouplingAt
          context.framework.selectedD2DecouplingModel
  | .effectiveCouplingCalculation =>
      context.framework.GeneralEffectiveCouplingCalculation
  | .validityWindowCalculation =>
      context.framework.GeneralValidityWindowCalculation
  | .perturbativeSupergravityNonoverlap =>
      ∀ system energy,
        system ≠ .iiaNS5 →
          0 < energy →
            ¬(context.framework.perturbativeSYMReliableAt system energy ∧
              context.framework.typeIISupergravityReliableAt system energy)
  | .d2RegimeCalculation =>
      context.framework.D2RegimeCalculation
  | .d2DescriptionChart =>
      context.framework.ReliableAbove
          .perturbativeSYM .d2 context.framework.d2IIAUpperThreshold ∧
        context.framework.ReliableBetween
          .typeIIAD2 .d2 context.framework.d2IIALowerThreshold
            context.framework.d2IIAUpperThreshold ∧
          context.framework.ReliableBetween
            .upliftedM2 .d2
              context.framework.d2M2LocalizationThreshold
                context.framework.d2IIALowerThreshold ∧
            context.framework.ReliableBelow
              .ads4TimesS7 .d2
                context.framework.d2M2LocalizationThreshold
  | .d1RegimeCalculation =>
      context.framework.D1RegimeCalculation
  | .d1DescriptionChart =>
      context.framework.ReliableAbove
          .perturbativeSYM .d1 context.framework.d1DStringUpperThreshold ∧
        context.framework.ReliableBetween
          .typeIIBD1 .d1 context.framework.d1FStringUpperThreshold
            context.framework.d1DStringUpperThreshold ∧
          context.framework.ReliableBetween
            .fundamentalString .d1 context.framework.d1OrbifoldThreshold
              context.framework.d1FStringUpperThreshold ∧
            context.framework.ReliableBelow
              .freeOrbifoldCFT .d1 context.framework.d1OrbifoldThreshold
  | .d0RegimeCalculation =>
      context.framework.D0RegimeCalculation
  | .d0DescriptionChart =>
      context.framework.ReliableAbove
          .perturbativeSYM .d0 context.framework.d0IIAUpperThreshold ∧
        context.framework.ReliableBetween
          .typeIIAD0 .d0 context.framework.d0IIALowerThreshold
            context.framework.d0IIAUpperThreshold ∧
          context.framework.ReliableBetween
            .elevenDimensionalWave .d0
              context.framework.d0MatrixBlackHoleThreshold
                context.framework.d0IIALowerThreshold ∧
            context.framework.ReliableBelow
              .matrixBlackHole .d0
                context.framework.d0MatrixBlackHoleThreshold
  | .d4RegimeCalculation =>
      context.framework.D4RegimeCalculation
  | .d4DescriptionChart =>
      context.framework.ReliableBelow
          .perturbativeSYM .d4 context.framework.d4SYMUpperThreshold ∧
        context.framework.ReliableBetween
          .typeIIAD4 .d4 context.framework.d4SYMUpperThreshold
            context.framework.d4IIAUpperThreshold ∧
          context.framework.ReliableAbove
            .ads7TimesS4 .d4 context.framework.d4IIAUpperThreshold ∧
            context.framework.ReliableAbove
              .compactifiedSixDimensional02Theory .d4
                context.framework.d4IIAUpperThreshold
  | .d5RegimeCalculation =>
      context.framework.D5RegimeCalculation
  | .d5DescriptionChart =>
      context.framework.ReliableBelow
          .perturbativeSYM .d5 context.framework.d5SYMUpperThreshold ∧
        context.framework.ReliableBetween
          .typeIIBD5 .d5 context.framework.d5SYMUpperThreshold
            context.framework.d5D5UpperThreshold ∧
          context.framework.ReliableAbove
            .typeIIBNS5 .d5 context.framework.d5D5UpperThreshold
  | .iiaNS5LowEnergyCalculation =>
      context.framework.IIANS5LowEnergyCalculation
  | .iiaNS5LowEnergyChart =>
      context.framework.ReliableBelow
          .localizedM5 .iiaNS5
            (1 / Real.sqrt context.framework.yangMillsCouplingSquared) ∧
        context.framework.ReliableBelow
          .ads7TimesS4 .iiaNS5
            (1 / Real.sqrt context.framework.yangMillsCouplingSquared)
  | .d6RegimeCalculation =>
      context.framework.D6RegimeCalculation
  | .d6DescriptionChart =>
      context.framework.ReliableBelow
          .perturbativeSYM .d6 context.framework.d6SYMUpperThreshold ∧
        context.framework.ReliableBetween
          .typeIIAD6 .d6 context.framework.d6SYMUpperThreshold
            context.framework.d6IIAUpperThreshold ∧
          context.framework.ReliableAbove
            .aleMTheory .d6 context.framework.d6IIAUpperThreshold
  | .d6MassiveEscape =>
      context.framework.D6MassiveEscapeCalculation
  | .d6ThermalRadiationCalculation =>
      context.framework.D6ThermalRadiationCalculation
  | .d6ThermalRadiation =>
      context.framework.D6ThermalRadiation
  | .asymptoticRadiationObstruction =>
      context.framework.AsymptoticRadiationObstructsD6Decoupling
  | .noD6DecoupledLimit =>
      ¬context.framework.hasDecoupledWorldvolumeLimit .d6

def interpretFormula (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  context.certifyPremiseFreeStep id conclusion stepLookup
    (context.atomClaim conclusion atom formulaLookup holds)

private theorem atomOfPremise
    {premiseIds : List ClaimId}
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
        context.atomClaim conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route)
          route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio
        argument route.steps = true)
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

theorem d2_worldvolume_decoupling_route_is_semantically_realized
    (generalSetup : context.framework.GeneralDpSetup)
    (localSetup : context.framework.D2LocalSetup)
    (limit : context.framework.FieldTheoryLimitAt .d2)
    (calculation : context.framework.D2FieldTheoryLimitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d2WorldvolumeDecoupling := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        d2WorldvolumeDecouplingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSetup, .supplyD2LocalSetup, .deriveD2Setup,
        .stateD2Limit,
        .supplyD2DecouplingCalculation, .deriveD2Decoupling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .stateSetup
        .setup .generalDpSetup (by decide) (by rfl) generalSetup
    · exact context.certifyPremiseFreeAtomStep .supplyD2LocalSetup
        .d2Local .d2LocalSetup (by decide) (by rfl) localSetup
    · exact context.certifyPremiseAwareStep .deriveD2Setup
        [.setup, .d2Local] .d2Setup .d2Setup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.general_dp_setup_and_d2_local_setup_establish_d2_setup
                (context.atomOfPremise premises .setup
                  .generalDpSetup (by simp) (by rfl))
                (context.atomOfPremise premises .d2Local
                  .d2LocalSetup (by simp) (by rfl))
    · exact context.certifyPremiseFreeAtomStep .stateD2Limit
        .d2Limit .d2FieldTheoryLimit (by decide) (by rfl) limit
    · exact context.certifyPremiseFreeAtomStep
        .supplyD2DecouplingCalculation
        .d2DecouplingCalculation .d2LimitCalculation
          (by decide) (by rfl) calculation
    · exact context.certifyPremiseAwareStep .deriveD2Decoupling
        [.d2Setup, .d2Limit, .d2DecouplingCalculation]
          .d2DecouplingResult .sharedD2WorldvolumeDecoupling
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.d2_field_theory_limit_realizes_shared_worldvolume_decoupling
                  (context.atomOfPremise premises .d2Setup
                    .d2Setup (by simp) (by rfl))
                  (context.atomOfPremise premises .d2Limit
                    .d2FieldTheoryLimit (by simp) (by rfl))
                  (context.atomOfPremise premises .d2DecouplingCalculation
                    .d2LimitCalculation (by simp) (by rfl))
  exact context.certifyIndependentRoute
    .d2WorldvolumeDecoupling d2WorldvolumeDecouplingRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem general_validity_route_is_semantically_realized
    (effective :
      context.framework.GeneralEffectiveCouplingCalculation)
    (validity :
      context.framework.GeneralValidityWindowCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalValidity := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalValidityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyEffectiveCouplingCalculation,
        .supplyValidityWindowCalculation, .deriveNonoverlap]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact context.certifyPremiseFreeAtomStep
        .supplyEffectiveCouplingCalculation .effectiveCoupling
        .effectiveCouplingCalculation (by decide) (by rfl) effective
    · exact context.certifyPremiseFreeAtomStep
        .supplyValidityWindowCalculation .validityWindow
        .validityWindowCalculation (by decide) (by rfl) validity
    · exact context.certifyPremiseAwareStep .deriveNonoverlap
        [.validityWindow] .nonoverlap
          .perturbativeSupergravityNonoverlap
            (by decide) (by rfl) fun premises => by
              intro system energy notNS5 positive
              exact
                context.framework
                  |>.perturbative_and_typeII_supergravity_windows_do_not_overlap
                    (context.atomOfPremise premises .validityWindow
                      .validityWindowCalculation (by simp) (by rfl))
                    system notNS5 energy positive
  exact context.certifyIndependentRoute
    .generalValidity generalValidityRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem d2_flow_route_is_semantically_realized
    (calculation : context.framework.D2RegimeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d2Flow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom d2FlowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyD2RegimeCalculation, .deriveD2Chart]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .supplyD2RegimeCalculation
        .d2Calculation .d2RegimeCalculation
          (by decide) (by rfl) calculation
    · exact context.certifyPremiseAwareStep .deriveD2Chart
        [.d2Calculation] .d2Chart .d2DescriptionChart
          (by decide) (by rfl) fun premises =>
            context.framework.d2_calculation_yields_ordered_description_chart
              (context.atomOfPremise premises .d2Calculation
                .d2RegimeCalculation (by simp) (by rfl))
  exact context.certifyIndependentRoute .d2Flow d2FlowRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem d1_flow_route_is_semantically_realized
    (calculation : context.framework.D1RegimeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d1Flow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom d1FlowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyD1RegimeCalculation, .deriveD1Chart]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .supplyD1RegimeCalculation
        .d1Calculation .d1RegimeCalculation
          (by decide) (by rfl) calculation
    · exact context.certifyPremiseAwareStep .deriveD1Chart
        [.d1Calculation] .d1Chart .d1DescriptionChart
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.d1_calculation_yields_intermediate_string_description_chart
                (context.atomOfPremise premises .d1Calculation
                  .d1RegimeCalculation (by simp) (by rfl))
  exact context.certifyIndependentRoute .d1Flow d1FlowRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem d0_flow_route_is_semantically_realized
    (calculation : context.framework.D0RegimeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d0Flow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom d0FlowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyD0RegimeCalculation, .deriveD0Chart]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .supplyD0RegimeCalculation
        .d0Calculation .d0RegimeCalculation
          (by decide) (by rfl) calculation
    · exact context.certifyPremiseAwareStep .deriveD0Chart
        [.d0Calculation] .d0Chart .d0DescriptionChart
          (by decide) (by rfl) fun premises =>
            context.framework.d0_calculation_yields_matrix_description_chart
              (context.atomOfPremise premises .d0Calculation
                .d0RegimeCalculation (by simp) (by rfl))
  exact context.certifyIndependentRoute .d0Flow d0FlowRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem d4_flow_route_is_semantically_realized
    (calculation : context.framework.D4RegimeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d4Flow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom d4FlowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyD4RegimeCalculation, .deriveD4Chart]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .supplyD4RegimeCalculation
        .d4Calculation .d4RegimeCalculation
          (by decide) (by rfl) calculation
    · exact context.certifyPremiseAwareStep .deriveD4Chart
        [.d4Calculation] .d4Chart .d4DescriptionChart
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.d4_calculation_yields_compactified_six_dimensional_chart
                (context.atomOfPremise premises .d4Calculation
                  .d4RegimeCalculation (by simp) (by rfl))
  exact context.certifyIndependentRoute .d4Flow d4FlowRoute
    (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem fivebrane_flows_route_is_semantically_realized
    (d5Calculation : context.framework.D5RegimeCalculation)
    (ns5Calculation : context.framework.IIANS5LowEnergyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fivebraneFlows := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fivebraneFlowsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyD5RegimeCalculation, .deriveD5Chart,
        .supplyNS5Calculation, .deriveNS5Chart]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .supplyD5RegimeCalculation
        .d5Calculation .d5RegimeCalculation
          (by decide) (by rfl) d5Calculation
    · exact context.certifyPremiseAwareStep .deriveD5Chart
        [.d5Calculation] .d5Chart .d5DescriptionChart
          (by decide) (by rfl) fun premises =>
            context.framework.d5_calculation_yields_d5_to_ns5_chart
              (context.atomOfPremise premises .d5Calculation
                .d5RegimeCalculation (by simp) (by rfl))
    · exact context.certifyPremiseFreeAtomStep .supplyNS5Calculation
        .ns5Calculation .iiaNS5LowEnergyCalculation
          (by decide) (by rfl) ns5Calculation
    · exact context.certifyPremiseAwareStep .deriveNS5Chart
        [.ns5Calculation] .ns5Chart .iiaNS5LowEnergyChart
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.iia_ns5_low_energy_limit_uses_localized_m5_and_02_descriptions
                (context.atomOfPremise premises .ns5Calculation
                  .iiaNS5LowEnergyCalculation (by simp) (by rfl))
  exact context.certifyIndependentRoute
    .fivebraneFlows fivebraneFlowsRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem d6_nondecoupling_route_is_semantically_realized
    (regime : context.framework.D6RegimeCalculation)
    (escape : context.framework.D6MassiveEscapeCalculation)
    (radiation : context.framework.D6ThermalRadiationCalculation)
    (obstruction :
      context.framework.AsymptoticRadiationObstructsD6Decoupling) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d6Nondecoupling := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        d6NondecouplingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyD6RegimeCalculation, .deriveD6Chart,
        .stateD6Escape, .supplyD6RadiationCalculation,
        .deriveD6Radiation, .stateD6Obstruction,
        .deriveD6Nondecoupling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact context.certifyPremiseFreeAtomStep .supplyD6RegimeCalculation
        .d6Calculation .d6RegimeCalculation
          (by decide) (by rfl) regime
    · exact context.certifyPremiseAwareStep .deriveD6Chart
        [.d6Calculation] .d6Chart .d6DescriptionChart
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.d6_calculation_yields_sym_to_iia_to_m_theory_chart
                (context.atomOfPremise premises .d6Calculation
                  .d6RegimeCalculation (by simp) (by rfl))
    · exact context.certifyPremiseFreeAtomStep .stateD6Escape
        .d6Escape .d6MassiveEscape
          (by decide) (by rfl) escape
    · exact context.certifyPremiseFreeAtomStep
        .supplyD6RadiationCalculation .d6RadiationCalculation
        .d6ThermalRadiationCalculation
          (by decide) (by rfl) radiation
    · exact context.certifyPremiseAwareStep .deriveD6Radiation
        [.d6Escape, .d6RadiationCalculation] .d6Radiation
        .d6ThermalRadiation
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.d6_escape_and_thermal_radiation_calculation_establish_radiation
                (context.atomOfPremise premises .d6Escape
                  .d6MassiveEscape (by simp) (by rfl))
                (context.atomOfPremise premises .d6RadiationCalculation
                  .d6ThermalRadiationCalculation (by simp) (by rfl))
    · exact context.certifyPremiseFreeAtomStep .stateD6Obstruction
        .d6Obstruction .asymptoticRadiationObstruction
          (by decide) (by rfl) obstruction
    · exact context.certifyPremiseAwareStep .deriveD6Nondecoupling
        [.d6Radiation, .d6Obstruction] .d6Nondecoupling
        .noD6DecoupledLimit
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.d6_thermal_radiation_and_obstruction_prevent_decoupling
                (context.atomOfPremise premises .d6Radiation
                  .d6ThermalRadiation (by simp) (by rfl))
                (context.atomOfPremise premises .d6Obstruction
                  .asymptoticRadiationObstruction (by simp) (by rfl))
  exact context.certifyIndependentRoute
    .d6Nondecoupling d6NondecouplingRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (d2Decoupling :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d2WorldvolumeDecoupling)
    (validity :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalValidity)
    (d2 :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d2Flow)
    (d1 :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d1Flow)
    (d0 :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d0Flow)
    (d4 :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d4Flow)
    (fivebranes :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fivebraneFlows)
    (d6 :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d6Nondecoupling) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998
