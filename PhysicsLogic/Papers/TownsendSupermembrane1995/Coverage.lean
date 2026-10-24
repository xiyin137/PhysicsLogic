import PhysicsLogic.Papers.TownsendSupermembrane1995
import PhysicsLogic.Papers.TownsendSupermembrane1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Townsend 1995

Every source-map atom is interpreted by the paper-local reduction, membrane,
black-hole, Kaluza-Klein, sixbrane, and p-brane semantics. Every declared
route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TownsendSupermembrane1995

open PhysicsLogic.Logic

structure SemanticContext where
  framework : PaperFramework

namespace SemanticContext

def ScopeRouteAssessment (context : SemanticContext) : Prop :=
  context.framework.QualifiedMembraneIdentity ∧
    context.framework.EstablishedRegularSixbraneLift ∧
      context.framework.EstablishedBraneOriginAssessment ∧
        context.framework.ScopeAssessment

def interpretAtom (context : SemanticContext) : Atom -> Prop
  | .lowEnergySetup => context.framework.LowEnergyReductionSetup
  | .lowEnergyCalculation => context.framework.LowEnergyReductionCalculation
  | .lowEnergyResult => context.framework.EstablishedLowEnergyReduction
  | .membraneSetup => context.framework.MembraneIdentitySetup
  | .membraneAssessment => context.framework.MembraneIdentityAssessment
  | .discreteSpectrumAssumption =>
      context.framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane
  | .membraneResult => context.framework.QualifiedMembraneIdentity
  | .chargedTowerSetup => context.framework.ChargedTowerSetup
  | .chargedTowerCalculation => context.framework.ChargedTowerCalculation
  | .chargedTowerResult =>
      context.framework.EstablishedChargedBlackHoleTower
  | .kaluzaKleinSetup => context.framework.KaluzaKleinIdentificationSetup
  | .kaluzaKleinCalculation =>
      context.framework.KaluzaKleinTowerMatchingCalculation
  | .originInterpretation => context.framework.OriginInterpretation
  | .originResult =>
      context.framework.SupportedCompactifiedSupermembraneOrigin
  | .sixbraneSetup => context.framework.SixbraneLiftSetup
  | .sixbraneCalculation => context.framework.SixbraneLiftCalculation
  | .sixbraneResult => context.framework.EstablishedRegularSixbraneLift
  | .braneOriginSetup => context.framework.BraneOriginSetup
  | .braneOriginCalculation => context.framework.BraneOriginCalculation
  | .braneDemocracyInterpretation =>
      context.framework.BraneDemocracyInterpretation
  | .braneOriginResult => context.framework.EstablishedBraneOriginAssessment
  | .scopeAssessment => context.ScopeRouteAssessment
  | .completeResult => context.framework.CompleteResult

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext)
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

private theorem certifyRoute
    (context : SemanticContext)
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

theorem low_energy_reduction_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.LowEnergyReductionSetup)
    (calculation : context.framework.LowEnergyReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowEnergyReduction := by
  have setupClaim := atomClaim context .lowEnergySetup .lowEnergySetup
    (by rfl) setup
  have calculationClaim :=
    atomClaim context .lowEnergyCalculation .lowEnergyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom lowEnergyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLowEnergySetup, .supplyLowEnergyCalculation,
        .deriveLowEnergyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLowEnergySetup
        .lowEnergySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLowEnergyCalculation
        .lowEnergyCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLowEnergyResult
          [.lowEnergySetup, .lowEnergyCalculation]
          .lowEnergyResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.lowEnergySetup, .lowEnergyCalculation]
          premises .lowEnergySetup .lowEnergySetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.lowEnergySetup, .lowEnergyCalculation]
          premises .lowEnergyCalculation .lowEnergyCalculation
            (by simp) (by rfl)
      exact atomClaim context .lowEnergyResult .lowEnergyResult
        (by rfl)
          (context.framework
            |>.massless_reduction_matches_type_iia_fields_and_string_action
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lowEnergyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .lowEnergyReduction lowEnergyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem membrane_identity_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.MembraneIdentitySetup)
    (assessment : context.framework.MembraneIdentityAssessment)
    (discrete :
      context.framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .membraneIdentity := by
  have setupClaim := atomClaim context .membraneSetup .membraneSetup
    (by rfl) setup
  have assessmentClaim :=
    atomClaim context .membraneAssessment .membraneAssessment
      (by rfl) assessment
  have discreteClaim :=
    atomClaim context .discreteSpectrumAssumption .discreteSpectrumAssumption
      (by rfl) discrete
  have stepsSound :
      argument.StepsSound context.interpretAtom membraneRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMembraneSetup, .recordMembraneAssessment,
        .assumeDiscreteSpectrum, .deriveMembraneResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMembraneSetup
        .membraneSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .recordMembraneAssessment
        .membraneAssessment (by decide) assessmentClaim
    · exact certifyPremiseFreeStep context .assumeDiscreteSpectrum
        .discreteSpectrumAssumption (by decide) discreteClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMembraneResult
          [.membraneSetup, .membraneAssessment,
            .discreteSpectrumAssumption]
          .membraneResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.membraneSetup, .membraneAssessment,
            .discreteSpectrumAssumption]
          premises .membraneSetup .membraneSetup
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.membraneSetup, .membraneAssessment,
            .discreteSpectrumAssumption]
          premises .membraneAssessment .membraneAssessment
            (by simp) (by rfl)
      have discreteFromPremises :=
        atomOfPremise context
          [.membraneSetup, .membraneAssessment,
            .discreteSpectrumAssumption]
          premises .discreteSpectrumAssumption .discreteSpectrumAssumption
            (by simp) (by rfl)
      exact atomClaim context .membraneResult .membraneResult
        (by rfl)
          (context.framework
            |>.source_free_soliton_identity_supports_a_discrete_spectrum_only_with_assumption
              setupFromPremises assessmentFromPremises
                discreteFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds membraneRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .membraneIdentity membraneRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem charged_black_hole_tower_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chargedTowerRoute))
    (magneticSixbrane :
      context.framework.magneticSixbraneIncluded
        context.framework.sixbraneState)
    (calculation : context.framework.ChargedTowerCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargedBlackHoleTower := by
  have calculationClaim :=
    atomClaim context .chargedTowerCalculation .chargedTowerCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom chargedTowerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChargedTowerSetup, .supplyChargedTowerCalculation,
        .deriveChargedTowerResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateChargedTowerSetup
          [.lowEnergyResult, .discreteSpectrumAssumption]
          .chargedTowerSetup (by decide) (by decide)
      intro premises
      have lowEnergyFromPremises :=
        atomOfPremise context
          [.lowEnergyResult, .discreteSpectrumAssumption]
          premises .lowEnergyResult .lowEnergyResult
            (by simp) (by rfl)
      have discreteFromPremises :=
        atomOfPremise context
          [.lowEnergyResult, .discreteSpectrumAssumption]
          premises .discreteSpectrumAssumption .discreteSpectrumAssumption
            (by simp) (by rfl)
      exact atomClaim context .chargedTowerSetup .chargedTowerSetup
        (by rfl)
          ⟨lowEnergyFromPremises, discreteFromPremises, magneticSixbrane⟩
    · exact certifyPremiseFreeStep context .supplyChargedTowerCalculation
        .chargedTowerCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveChargedTowerResult
          [.chargedTowerSetup, .chargedTowerCalculation]
          .chargedTowerResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.chargedTowerSetup, .chargedTowerCalculation]
          premises .chargedTowerSetup .chargedTowerSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.chargedTowerSetup, .chargedTowerCalculation]
          premises .chargedTowerCalculation .chargedTowerCalculation
            (by simp) (by rfl)
      exact atomClaim context .chargedTowerResult .chargedTowerResult
        (by rfl)
          (context.framework
            |>.regular_magnetic_dual_and_bps_quantization_supply_the_charged_tower
              setupFromPremises calculationFromPremises)
  exact certifyRoute context .chargedBlackHoleTower
    chargedTowerRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem kaluza_klein_identification_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kaluzaKleinRoute))
    (calculation : context.framework.KaluzaKleinTowerMatchingCalculation)
    (interpretation : context.framework.OriginInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kaluzaKleinIdentification := by
  have calculationClaim :=
    atomClaim context .kaluzaKleinCalculation .kaluzaKleinCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .originInterpretation .originInterpretation
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom kaluzaKleinRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKaluzaKleinSetup, .supplyKaluzaKleinCalculation,
        .interpretCompactifiedOrigin, .deriveOriginResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateKaluzaKleinSetup
          [.lowEnergyResult, .chargedTowerResult]
          .kaluzaKleinSetup (by decide) (by decide)
      intro premises
      have lowEnergyFromPremises :=
        atomOfPremise context [.lowEnergyResult, .chargedTowerResult]
          premises .lowEnergyResult .lowEnergyResult
            (by simp) (by rfl)
      have towerFromPremises :=
        atomOfPremise context [.lowEnergyResult, .chargedTowerResult]
          premises .chargedTowerResult .chargedTowerResult
            (by simp) (by rfl)
      exact atomClaim context .kaluzaKleinSetup .kaluzaKleinSetup
        (by rfl) ⟨towerFromPremises, lowEnergyFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyKaluzaKleinCalculation
        .kaluzaKleinCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretCompactifiedOrigin
        .originInterpretation (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOriginResult
          [.kaluzaKleinSetup, .kaluzaKleinCalculation,
            .originInterpretation]
          .originResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.kaluzaKleinSetup, .kaluzaKleinCalculation,
            .originInterpretation]
          premises .kaluzaKleinSetup .kaluzaKleinSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.kaluzaKleinSetup, .kaluzaKleinCalculation,
            .originInterpretation]
          premises .kaluzaKleinCalculation .kaluzaKleinCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.kaluzaKleinSetup, .kaluzaKleinCalculation,
            .originInterpretation]
          premises .originInterpretation .originInterpretation
            (by simp) (by rfl)
      exact atomClaim context .originResult .originResult
        (by rfl)
          (context.framework
            |>.matching_quantized_towers_support_the_compactified_origin_only_through_identification
              setupFromPremises calculationFromPremises
                interpretationFromPremises)
  exact certifyRoute context .kaluzaKleinIdentification
    kaluzaKleinRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem regular_sixbrane_lift_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.SixbraneLiftSetup)
    (calculation : context.framework.SixbraneLiftCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularSixbraneLift := by
  have setupClaim := atomClaim context .sixbraneSetup .sixbraneSetup
    (by rfl) setup
  have calculationClaim :=
    atomClaim context .sixbraneCalculation .sixbraneCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom sixbraneRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSixbraneSetup, .supplySixbraneCalculation,
        .deriveSixbraneResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSixbraneSetup
        .sixbraneSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySixbraneCalculation
        .sixbraneCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSixbraneResult
          [.sixbraneSetup, .sixbraneCalculation]
          .sixbraneResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.sixbraneSetup, .sixbraneCalculation]
          premises .sixbraneSetup .sixbraneSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.sixbraneSetup, .sixbraneCalculation]
          premises .sixbraneCalculation .sixbraneCalculation
            (by simp) (by rfl)
      exact atomClaim context .sixbraneResult .sixbraneResult
        (by rfl)
          (context.framework
            |>.eleven_dimensional_taub_nut_lift_makes_the_sixbrane_regular
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sixbraneRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .regularSixbraneLift sixbraneRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem brane_origin_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds braneOriginRoute))
    (calculation : context.framework.BraneOriginCalculation)
    (interpretation : context.framework.BraneDemocracyInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .braneOriginAssessment := by
  have calculationClaim :=
    atomClaim context .braneOriginCalculation .braneOriginCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .braneDemocracyInterpretation
      .braneDemocracyInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom braneOriginRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBraneOriginSetup, .supplyBraneOriginCalculation,
        .interpretBraneDemocracy, .deriveBraneOriginResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateBraneOriginSetup
          [.membraneResult, .sixbraneResult]
          .braneOriginSetup (by decide) (by decide)
      intro premises
      have membraneFromPremises :=
        atomOfPremise context [.membraneResult, .sixbraneResult]
          premises .membraneResult .membraneResult
            (by simp) (by rfl)
      have sixbraneFromPremises :=
        atomOfPremise context [.membraneResult, .sixbraneResult]
          premises .sixbraneResult .sixbraneResult
            (by simp) (by rfl)
      exact atomClaim context .braneOriginSetup .braneOriginSetup
        (by rfl) ⟨sixbraneFromPremises, membraneFromPremises⟩
    · exact certifyPremiseFreeStep context .supplyBraneOriginCalculation
        .braneOriginCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretBraneDemocracy
        .braneDemocracyInterpretation (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBraneOriginResult
          [.braneOriginSetup, .braneOriginCalculation,
            .braneDemocracyInterpretation]
          .braneOriginResult (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.braneOriginSetup, .braneOriginCalculation,
            .braneDemocracyInterpretation]
          premises .braneOriginSetup .braneOriginSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.braneOriginSetup, .braneOriginCalculation,
            .braneDemocracyInterpretation]
          premises .braneOriginCalculation .braneOriginCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.braneOriginSetup, .braneOriginCalculation,
            .braneDemocracyInterpretation]
          premises .braneDemocracyInterpretation
            .braneDemocracyInterpretation
              (by simp) (by rfl)
      exact atomClaim context .braneOriginResult .braneOriginResult
        (by rfl)
          (context.framework
            |>.eleven_dimensional_lifts_and_soliton_identifications_support_brane_democracy
              setupFromPremises calculationFromPremises
                interpretationFromPremises)
  exact certifyRoute context .braneOriginAssessment
    braneOriginRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.recordScopeAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .recordScopeAssessment
        [.membraneResult, .sixbraneResult, .braneOriginResult]
        .scopeAssessment (by decide) (by decide)
    intro premises
    have membraneFromPremises :=
      atomOfPremise context
        [.membraneResult, .sixbraneResult, .braneOriginResult]
        premises .membraneResult .membraneResult
          (by simp) (by rfl)
    have sixbraneFromPremises :=
      atomOfPremise context
        [.membraneResult, .sixbraneResult, .braneOriginResult]
        premises .sixbraneResult .sixbraneResult
          (by simp) (by rfl)
    have braneFromPremises :=
      atomOfPremise context
        [.membraneResult, .sixbraneResult, .braneOriginResult]
        premises .braneOriginResult .braneOriginResult
          (by simp) (by rfl)
    exact atomClaim context .scopeAssessment .scopeAssessment
      (by rfl)
        ⟨membraneFromPremises, sixbraneFromPremises,
          braneFromPremises, scope⟩
  exact certifyRoute context .scope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompleteResult
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        .completeResult (by decide) (by decide)
    intro premises
    have reductionFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .lowEnergyResult .lowEnergyResult
          (by simp) (by rfl)
    have membraneFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .membraneResult .membraneResult
          (by simp) (by rfl)
    have towerFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .chargedTowerResult .chargedTowerResult
          (by simp) (by rfl)
    have originFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .originResult .originResult
          (by simp) (by rfl)
    have sixbraneFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .sixbraneResult .sixbraneResult
          (by simp) (by rfl)
    have branesFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .braneOriginResult .braneOriginResult
          (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremise context
        [.lowEnergyResult, .membraneResult, .chargedTowerResult,
          .originResult, .sixbraneResult, .braneOriginResult,
          .scopeAssessment]
        premises .scopeAssessment .scopeAssessment
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult
      (by rfl)
        (context.framework.complete_townsend_1995_logic
          reductionFromPremises membraneFromPremises
            towerFromPremises originFromPremises
              sixbraneFromPremises branesFromPremises
                scopeFromPremises.2.2.2)
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext)
    (lowEnergySetup : context.framework.LowEnergyReductionSetup)
    (lowEnergyCalculation : context.framework.LowEnergyReductionCalculation)
    (membraneSetup : context.framework.MembraneIdentitySetup)
    (membraneAssessment : context.framework.MembraneIdentityAssessment)
    (discrete :
      context.framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane)
    (magneticSixbrane :
      context.framework.magneticSixbraneIncluded
        context.framework.sixbraneState)
    (towerCalculation : context.framework.ChargedTowerCalculation)
    (kkCalculation : context.framework.KaluzaKleinTowerMatchingCalculation)
    (originInterpretation : context.framework.OriginInterpretation)
    (sixbraneSetup : context.framework.SixbraneLiftSetup)
    (sixbraneCalculation : context.framework.SixbraneLiftCalculation)
    (braneCalculation : context.framework.BraneOriginCalculation)
    (braneInterpretation : context.framework.BraneDemocracyInterpretation)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have lowEnergy := context.low_energy_reduction_route_is_semantically_realized
    lowEnergySetup lowEnergyCalculation
  have membrane := context.membrane_identity_route_is_semantically_realized
    membraneSetup membraneAssessment discrete
  have towerDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chargedTowerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowEnergyReduction, .membraneIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact lowEnergy
    · exact membrane
  have tower := context.charged_black_hole_tower_route_is_semantically_realized
    towerDependencies magneticSixbrane towerCalculation
  have originDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kaluzaKleinRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowEnergyReduction, .chargedBlackHoleTower, .membraneIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact lowEnergy
    · exact tower
    · exact membrane
  have origin :=
    context.kaluza_klein_identification_route_is_semantically_realized
      originDependencies kkCalculation originInterpretation
  have sixbrane := context.regular_sixbrane_lift_route_is_semantically_realized
    sixbraneSetup sixbraneCalculation
  have braneDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds braneOriginRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.membraneIdentity, .regularSixbraneLift]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact membrane
    · exact sixbrane
  have branes := context.brane_origin_assessment_route_is_semantically_realized
    braneDependencies braneCalculation braneInterpretation
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.membraneIdentity, .regularSixbraneLift, .braneOriginAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact membrane
    · exact sixbrane
    · exact branes
  have scopeRouteCertificate := context.scope_route_is_semantically_realized
    scopeDependencies scope
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowEnergyReduction, .membraneIdentity, .chargedBlackHoleTower,
        .kaluzaKleinIdentification, .regularSixbraneLift,
        .braneOriginAssessment, .scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lowEnergy
    · exact membrane
    · exact tower
    · exact origin
    · exact sixbrane
    · exact branes
    · exact scopeRouteCertificate
  have complete := context.complete_assessment_route_is_semantically_realized
    completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.lowEnergyReduction, .membraneIdentity, .chargedBlackHoleTower,
      .kaluzaKleinIdentification, .regularSixbraneLift,
      .braneOriginAssessment, .scope, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowEnergy
  · exact membrane
  · exact tower
  · exact origin
  · exact sixbrane
  · exact branes
  · exact scopeRouteCertificate
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.TownsendSupermembrane1995
