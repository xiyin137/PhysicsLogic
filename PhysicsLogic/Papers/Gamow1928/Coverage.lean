import PhysicsLogic.Papers.Gamow1928
import PhysicsLogic.Papers.Gamow1928.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Gamow 1928

Every source-map atom is interpreted through the paper-local barrier,
quasistationary-decay, radial-transfer, Geiger-Nuttall, and qualification
semantics. Every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Gamow1928

open PhysicsLogic.Logic

structure SemanticContext (T : GamowTypes) where
  framework : AlphaDecayFramework T

namespace SemanticContext

variable {T : GamowTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .classicalBarrierSetup =>
      context.framework.ClassicalObstructionAndRejectedAlternative
  | .rectangularBarrierCalculation =>
      context.framework.RectangularBarrierCalculation
  | .establishedRectangularPenetration =>
      context.framework.EstablishedRectangularBarrierPenetration
  | .simpleBarrierWaveFormula =>
      context.framework.SimpleBarrierWaveFormulaAt
  | .orderedFiniteBarrierTransmission =>
      context.framework.DerivedRectangularTransmissionAt
  | .dampedOutgoingCalculation =>
      context.framework.DampedOutgoingDecayCalculation
  | .establishedDampedDecay =>
      context.framework.EstablishedDampedOutgoingDecay
  | .simpleBarrierDecayFormula =>
      context.framework.SimpleBarrierDecayFormulaAt
  | .lowerRadialSetup =>
      context.framework.PotentialBarrierSetupAt
        context.framework.lowerSelection
  | .lowerRadialCalculation =>
      context.framework.RadialDecayCalculationAt
        context.framework.lowerSelection
  | .lowerRadialDecay =>
      context.framework.EstablishedRadialDecayAt
        context.framework.lowerSelection
  | .lowerEquationSixFormula =>
      context.framework.EquationSixRadialDecayFormulaAt
        context.framework.lowerSelection
  | .higherRadialSetup =>
      context.framework.PotentialBarrierSetupAt
        context.framework.higherSelection
  | .higherRadialCalculation =>
      context.framework.RadialDecayCalculationAt
        context.framework.higherSelection
  | .higherRadialDecay =>
      context.framework.EstablishedRadialDecayAt
        context.framework.higherSelection
  | .higherEquationSixFormula =>
      context.framework.EquationSixRadialDecayFormulaAt
        context.framework.higherSelection
  | .geigerNuttallCalculation =>
      context.framework.GeigerNuttallCalculation
  | .establishedGeigerNuttall =>
      context.framework.EstablishedGeigerNuttallComparison
  | .equationSevenFormula =>
      context.framework.EquationSevenApproximateLogSlopeFormulaAt
  | .unknownExactPotential =>
      context.framework.exactNuclearPotentialUnknownAt
        context.framework.lowerSystem context.framework.nuclearDecayRegime
  | .gammaAccompaniment =>
      context.framework.gammaRadiationAccompaniesAlphaEmissionAt
        context.framework.lowerSystem context.framework.nuclearDecayRegime
  | .expectedTransitionGammaAssociation =>
      context.framework.preparationTransitionMayCauseGammaRadiationAt
        context.framework.sWavePreparationTransition
          context.framework.lowerSystem context.framework.nuclearDecayRegime
  | .openTransitionGammaMechanism =>
      ¬context.framework.preparationTransitionGammaMechanismEstablishedAt
        context.framework.sWavePreparationTransition context.framework.lowerSystem
  | .qualifiedScope => context.framework.QualifiedScope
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

/--
The rectangular-result atom retains the selected pp. 206-208 wave equation,
region solutions, matching equation, and transmitted-amplitude factor.
-/
theorem rectangular_result_atom_retains_simple_barrier_wave_formulas
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedRectangularPenetration) :
    context.framework.SimpleBarrierWaveFormulaAt := by
  change context.framework.EstablishedRectangularBarrierPenetration at result
  exact
    context.framework
      |>.rectangular_penetration_retains_simple_barrier_wave_formulas result

/--
The damped-result atom retains the complex-energy, damping, and equation-(5)
formula package beside the qualitative positive-decay conclusion.
-/
theorem damped_result_atom_retains_simple_barrier_source_formulas
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedDampedDecay) :
    context.framework.SimpleBarrierDecayFormulaAt := by
  change context.framework.EstablishedDampedOutgoingDecay at result
  exact
    context.framework
      |>.damped_decay_retains_simple_barrier_source_formulas result

theorem lower_radial_result_atom_retains_equation_six_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .lowerRadialDecay) :
    context.framework.EquationSixRadialDecayFormulaAt
      context.framework.lowerSelection := by
  change context.framework.EstablishedRadialDecayAt
    context.framework.lowerSelection at result
  exact
    context.framework
      |>.radial_decay_retains_equation_six_formula
        context.framework.lowerSelection result

theorem higher_radial_result_atom_retains_equation_six_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .higherRadialDecay) :
    context.framework.EquationSixRadialDecayFormulaAt
      context.framework.higherSelection := by
  change context.framework.EstablishedRadialDecayAt
    context.framework.higherSelection at result
  exact
    context.framework
      |>.radial_decay_retains_equation_six_formula
        context.framework.higherSelection result

theorem geiger_result_atom_retains_equation_seven_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedGeigerNuttall) :
    context.framework.EquationSevenApproximateLogSlopeFormulaAt := by
  change context.framework.EstablishedGeigerNuttallComparison at result
  exact
    context.framework
      |>.geiger_nuttall_result_retains_equation_seven_formula result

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

theorem rectangular_penetration_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.ClassicalObstructionAndRejectedAlternative)
    (calculation : context.framework.RectangularBarrierCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rectangularPenetration := by
  have setupClaim :=
    atomClaim context .classicalSetup .classicalBarrierSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .rectangularCalculation
      .rectangularBarrierCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom rectangularRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateClassicalBarrier, .calculateRectangularBarrier,
        .deriveRectangularPenetration, .retainSimpleBarrierWaveFormula,
        .deriveOrderedFiniteBarrierTransmission]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateClassicalBarrier
        .classicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateRectangularBarrier
        .rectangularCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRectangularPenetration
          [.classicalSetup, .rectangularCalculation] .rectangularResult
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .classicalSetup
          .classicalBarrierSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .rectangularCalculation
          .rectangularBarrierCalculation (by simp) (by rfl)
      exact atomClaim context .rectangularResult
        .establishedRectangularPenetration (by rfl)
          (context.framework
            |>.finite_barrier_wave_matching_establishes_nonzero_attenuated_penetration
              selectedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainSimpleBarrierWaveFormula
          [.rectangularResult] .rectangularFormula
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .rectangularResult
          .establishedRectangularPenetration (by simp) (by rfl)
      exact atomClaim context .rectangularFormula
        .simpleBarrierWaveFormula (by rfl)
          (rectangular_result_atom_retains_simple_barrier_wave_formulas
            context result)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOrderedFiniteBarrierTransmission
          [.rectangularResult] .rectangularTransmission
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .rectangularResult
          .establishedRectangularPenetration (by simp) (by rfl)
      exact atomClaim context .rectangularTransmission
        .orderedFiniteBarrierTransmission (by rfl)
          (context.framework
            |>.rectangular_penetration_derives_ordered_finite_barrier_transmission
              result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rectangularRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .rectangularPenetration rectangularRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem damped_outgoing_decay_route_is_semantically_realized
    (context : SemanticContext T)
    (rectangularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rectangularPenetration)
    (calculation : context.framework.DampedOutgoingDecayCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dampedOutgoingDecay := by
  have calculationClaim :=
    atomClaim context .dampedCalculation .dampedOutgoingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dampedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateDampedOutgoingState, .deriveDampedDecay,
        .retainSimpleBarrierDecayFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateDampedOutgoingState
        .dampedCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDampedDecay
          [.rectangularResult, .dampedCalculation] .dampedResult
          (by decide) (by decide)
      intro premises
      have rectangular :=
        atomOfPremiseIn context premises .rectangularResult
          .establishedRectangularPenetration (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .dampedCalculation
          .dampedOutgoingCalculation (by simp) (by rfl)
      exact atomClaim context .dampedResult .establishedDampedDecay
        (by rfl)
          (context.framework
            |>.outgoing_flux_and_damping_establish_a_positive_decay_constant
              rectangular selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainSimpleBarrierDecayFormula
          [.dampedResult] .dampedFormula
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .dampedResult
          .establishedDampedDecay (by simp) (by rfl)
      exact atomClaim context .dampedFormula
        .simpleBarrierDecayFormula (by rfl)
          (damped_result_atom_retains_simple_barrier_source_formulas
            context result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dampedRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.rectangularPenetration]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ rectangularCertificate
  exact
    certifyRoute context .dampedOutgoingDecay dampedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem lower_radial_decay_route_is_semantically_realized
    (context : SemanticContext T)
    (rectangularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rectangularPenetration)
    (dampedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dampedOutgoingDecay)
    (setup :
      context.framework.PotentialBarrierSetupAt
        context.framework.lowerSelection)
    (calculation :
      context.framework.RadialDecayCalculationAt
        context.framework.lowerSelection) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerRadialDecay := by
  have setupClaim :=
    atomClaim context .lowerRadialSetup .lowerRadialSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .lowerRadialCalculation .lowerRadialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom lowerRadialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLowerRadialSetup, .calculateLowerRadialDecay,
        .deriveLowerRadialDecay, .retainLowerEquationSixFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLowerRadialSetup
        .lowerRadialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateLowerRadialDecay
        .lowerRadialCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLowerRadialDecay
          [.dampedResult, .lowerRadialSetup, .lowerRadialCalculation]
          .lowerRadialResult (by decide) (by decide)
      intro premises
      have damped :=
        atomOfPremiseIn context premises .dampedResult
          .establishedDampedDecay (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .lowerRadialSetup
          .lowerRadialSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .lowerRadialCalculation
          .lowerRadialCalculation (by simp) (by rfl)
      exact atomClaim context .lowerRadialResult .lowerRadialDecay
        (by rfl)
          (context.framework
            |>.radial_barrier_integral_establishes_alpha_decay
              damped context.framework.lowerSelection
                selectedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainLowerEquationSixFormula
          [.lowerRadialResult] .lowerRadialFormula
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .lowerRadialResult
          .lowerRadialDecay (by simp) (by rfl)
      exact atomClaim context .lowerRadialFormula
        .lowerEquationSixFormula (by rfl)
          (lower_radial_result_atom_retains_equation_six_formula
            context result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lowerRadialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.dampedOutgoingDecay, .rectangularPenetration]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dampedCertificate
    · exact rectangularCertificate
  exact
    certifyRoute context .lowerRadialDecay lowerRadialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem higher_radial_decay_route_is_semantically_realized
    (context : SemanticContext T)
    (rectangularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rectangularPenetration)
    (dampedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dampedOutgoingDecay)
    (setup :
      context.framework.PotentialBarrierSetupAt
        context.framework.higherSelection)
    (calculation :
      context.framework.RadialDecayCalculationAt
        context.framework.higherSelection) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherRadialDecay := by
  have setupClaim :=
    atomClaim context .higherRadialSetup .higherRadialSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .higherRadialCalculation .higherRadialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom higherRadialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHigherRadialSetup, .calculateHigherRadialDecay,
        .deriveHigherRadialDecay, .retainHigherEquationSixFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHigherRadialSetup
        .higherRadialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateHigherRadialDecay
        .higherRadialCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveHigherRadialDecay
          [.dampedResult, .higherRadialSetup, .higherRadialCalculation]
          .higherRadialResult (by decide) (by decide)
      intro premises
      have damped :=
        atomOfPremiseIn context premises .dampedResult
          .establishedDampedDecay (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .higherRadialSetup
          .higherRadialSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .higherRadialCalculation
          .higherRadialCalculation (by simp) (by rfl)
      exact atomClaim context .higherRadialResult .higherRadialDecay
        (by rfl)
          (context.framework
            |>.radial_barrier_integral_establishes_alpha_decay
              damped context.framework.higherSelection
                selectedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainHigherEquationSixFormula
          [.higherRadialResult] .higherRadialFormula
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .higherRadialResult
          .higherRadialDecay (by simp) (by rfl)
      exact atomClaim context .higherRadialFormula
        .higherEquationSixFormula (by rfl)
          (higher_radial_result_atom_retains_equation_six_formula
            context result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds higherRadialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.dampedOutgoingDecay, .rectangularPenetration]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dampedCertificate
    · exact rectangularCertificate
  exact
    certifyRoute context .higherRadialDecay higherRadialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem geiger_nuttall_route_is_semantically_realized
    (context : SemanticContext T)
    (rectangularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rectangularPenetration)
    (dampedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dampedOutgoingDecay)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowerRadialDecay)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherRadialDecay)
    (calculation : context.framework.GeigerNuttallCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .geigerNuttallComparison := by
  have calculationClaim :=
    atomClaim context .geigerCalculation .geigerNuttallCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom geigerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateGeigerNuttallRelation, .deriveGeigerNuttallResult,
        .retainEquationSevenFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateGeigerNuttallRelation
        .geigerCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeigerNuttallResult
          [.lowerRadialResult, .higherRadialResult, .geigerCalculation]
          .geigerResult (by decide) (by decide)
      intro premises
      have lower :=
        atomOfPremiseIn context premises .lowerRadialResult
          .lowerRadialDecay (by simp) (by rfl)
      have higher :=
        atomOfPremiseIn context premises .higherRadialResult
          .higherRadialDecay (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .geigerCalculation
          .geigerNuttallCalculation (by simp) (by rfl)
      exact atomClaim context .geigerResult .establishedGeigerNuttall
        (by rfl)
          (context.framework
            |>.comparable_radial_barriers_establish_the_qualified_geiger_nuttall_result
              lower higher selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainEquationSevenFormula
          [.geigerResult] .geigerFormula
          (by decide) (by decide)
      intro premises
      have result :=
        atomOfPremiseIn context premises .geigerResult
          .establishedGeigerNuttall (by simp) (by rfl)
      exact atomClaim context .geigerFormula .equationSevenFormula
        (by rfl)
          (geiger_result_atom_retains_equation_seven_formula
            context result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds geigerRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lowerRadialDecay, .higherRadialDecay,
          .dampedOutgoingDecay, .rectangularPenetration]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact lowerCertificate
    · exact higherCertificate
    · exact dampedCertificate
    · exact rectangularCertificate
  exact
    certifyRoute context .geigerNuttallComparison geigerRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (unknown :
      context.framework.exactNuclearPotentialUnknownAt
        context.framework.lowerSystem context.framework.nuclearDecayRegime)
    (accompanies :
      context.framework.gammaRadiationAccompaniesAlphaEmissionAt
        context.framework.lowerSystem context.framework.nuclearDecayRegime)
    (expectation :
      context.framework.preparationTransitionMayCauseGammaRadiationAt
        context.framework.sWavePreparationTransition
          context.framework.lowerSystem context.framework.nuclearDecayRegime)
    (mechanismOpen :
      ¬context.framework.preparationTransitionGammaMechanismEstablishedAt
        context.framework.sWavePreparationTransition
          context.framework.lowerSystem) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have unknownClaim :=
    atomClaim context .potentialUnknown .unknownExactPotential
      (by rfl) unknown
  have expectedClaim :=
    atomClaim context .transitionGammaExpectation
      .expectedTransitionGammaAssociation
      (by rfl) expectation
  have accompanimentClaim :=
    atomClaim context .gammaAccompaniment .gammaAccompaniment
      (by rfl) accompanies
  have openClaim :=
    atomClaim context .transitionGammaMechanismOpen
      .openTransitionGammaMechanism
      (by rfl) mechanismOpen
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainUnknownPotential, .retainGammaAccompaniment,
        .retainTransitionGammaExpectation, .retainOpenTransitionGammaMechanism,
        .assembleQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .retainUnknownPotential
        .potentialUnknown (by decide) unknownClaim
    · exact certifyPremiseFreeStep context .retainGammaAccompaniment
        .gammaAccompaniment (by decide) accompanimentClaim
    · exact certifyPremiseFreeStep context .retainTransitionGammaExpectation
        .transitionGammaExpectation (by decide) expectedClaim
    · exact certifyPremiseFreeStep context .retainOpenTransitionGammaMechanism
        .transitionGammaMechanismOpen (by decide) openClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleQualifiedScope
          [.potentialUnknown, .gammaAccompaniment,
            .transitionGammaExpectation, .transitionGammaMechanismOpen]
          .qualifiedScope (by decide) (by decide)
      intro premises
      have selectedUnknown :=
        atomOfPremiseIn context premises .potentialUnknown
          .unknownExactPotential (by simp) (by rfl)
      have selectedAccompaniment :=
        atomOfPremiseIn context premises .gammaAccompaniment
          .gammaAccompaniment (by simp) (by rfl)
      have selectedExpectation :=
        atomOfPremiseIn context premises .transitionGammaExpectation
          .expectedTransitionGammaAssociation (by simp) (by rfl)
      have selectedOpen :=
        atomOfPremiseIn context premises .transitionGammaMechanismOpen
          .openTransitionGammaMechanism (by simp) (by rfl)
      exact atomClaim context .qualifiedScope .qualifiedScope
        (by rfl)
          ⟨selectedUnknown, selectedAccompaniment, selectedExpectation,
            selectedOpen⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .qualifiedScope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (rectangularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rectangularPenetration)
    (dampedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dampedOutgoingDecay)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowerRadialDecay)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherRadialDecay)
    (geigerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .geigerNuttallComparison)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompleteResult
        [.rectangularResult, .dampedResult,
          .lowerRadialResult, .higherRadialResult,
          .geigerResult, .qualifiedScope]
        .completeResult (by decide) (by decide)
    intro premises
    have rectangular :=
      atomOfPremiseIn context premises .rectangularResult
        .establishedRectangularPenetration (by simp) (by rfl)
    have damped :=
      atomOfPremiseIn context premises .dampedResult
        .establishedDampedDecay (by simp) (by rfl)
    have lower :=
      atomOfPremiseIn context premises .lowerRadialResult
        .lowerRadialDecay (by simp) (by rfl)
    have higher :=
      atomOfPremiseIn context premises .higherRadialResult
        .higherRadialDecay (by simp) (by rfl)
    have geiger :=
      atomOfPremiseIn context premises .geigerResult
        .establishedGeigerNuttall (by simp) (by rfl)
    have scope :=
      atomOfPremiseIn context premises .qualifiedScope
        .qualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
        (context.framework
          |>.independent_calculations_establish_complete_gamow_result
            rectangular damped lower higher geiger scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.rectangularPenetration, .dampedOutgoingDecay,
          .lowerRadialDecay, .higherRadialDecay,
          .geigerNuttallComparison, .qualifiedScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rectangularCertificate
    · exact dampedCertificate
    · exact lowerCertificate
    · exact higherCertificate
    · exact geigerCertificate
    · exact scopeCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (rectangularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rectangularPenetration)
    (dampedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dampedOutgoingDecay)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowerRadialDecay)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherRadialDecay)
    (geigerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .geigerNuttallComparison)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeScopedResult) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | rectangularPenetration => exact rectangularCertificate
  | dampedOutgoingDecay => exact dampedCertificate
  | lowerRadialDecay => exact lowerCertificate
  | higherRadialDecay => exact higherCertificate
  | geigerNuttallComparison => exact geigerCertificate
  | qualifiedScope => exact scopeCertificate
  | completeScopedResult => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.Gamow1928
