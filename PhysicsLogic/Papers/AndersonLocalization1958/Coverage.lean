import PhysicsLogic.Papers.AndersonLocalization1958
import PhysicsLogic.Papers.AndersonLocalization1958.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Anderson Localization 1958

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonLocalization1958

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : AndersonLocalizationTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : AndersonLocalizationTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .randomLatticeLocalSetup => context.framework.RandomLatticeLocalSetup
  | .equationOneAmplitudeEvolution =>
      context.framework.equationOneAmplitudeEvolutionValueAt
        context.framework.initialLocalizedState
  | .singleSiteInitialAmplitude =>
      context.framework.singleSiteInitialAmplitudeValueAt
        context.framework.initialLocalizedState
  | .randomLatticeSetup => context.framework.RandomLatticeSetup
  | .shortRangeFirstOrderLocalSetup =>
      context.framework.ShortRangeFirstOrderLocalSetup
  | .shortRangeFirstOrderSetup =>
      context.framework.ShortRangeFirstOrderSetup
  | .firstOrderLocatorCalculation =>
      context.framework.FirstOrderLocatorCalculation
  | .firstOrderLocatorSourceFormula =>
      context.framework.FirstOrderLocatorSourceFormulaAt
  | .firstOrderProbabilitySourceFormula =>
      context.framework.FirstOrderProbabilitySourceFormulaAt
  | .establishedTypicalFirstOrderNontransport =>
      context.framework.EstablishedTypicalFirstOrderNontransport
  | .interactionRangeLocalSetup =>
      context.framework.InteractionRangeLocalSetup
  | .interactionRangeSetup =>
      context.framework.InteractionRangeSetup
  | .interactionRangeCalculation =>
      context.framework.InteractionRangeCalculation
  | .establishedShortRangeBoundary =>
      context.framework.EstablishedShortRangeBoundary
  | .highOrderPathLocalSetup => context.framework.HighOrderPathLocalSetup
  | .highOrderPathSetup => context.framework.HighOrderPathSetup
  | .coherentReturnSeparationCalculation =>
      context.framework.CoherentReturnSeparationCalculation
  | .multipleScatteringPathCalculation =>
      context.framework.MultipleScatteringPathCalculation
  | .establishedHighOrderPathConvergence =>
      context.framework.EstablishedHighOrderPathConvergence
  | .localizationInterpretationLocalSetup =>
      context.framework.LocalizationInterpretationLocalSetup
  | .localizationInterpretationSetup =>
      context.framework.LocalizationInterpretationSetup
  | .localizationInterpretationCalculation =>
      context.framework.LocalizationInterpretationCalculation
  | .establishedProbabilisticLocalization =>
      context.framework.EstablishedProbabilisticLocalization
  | .noDiffusionInterpretationCalculation =>
      context.framework.NoDiffusionInterpretationCalculation
  | .establishedShortRangeNoDiffusion =>
      context.framework.EstablishedShortRangeNoDiffusion
  | .inverseCubeBoundaryLocalSetup =>
      context.framework.InverseCubeBoundaryLocalSetup
  | .inverseCubeBoundarySetup =>
      context.framework.InverseCubeBoundarySetup
  | .inverseCubeBoundaryCalculation =>
      context.framework.InverseCubeBoundaryCalculation
  | .establishedInverseCubeQualifiedTransport =>
      context.framework.EstablishedInverseCubeQualifiedTransport
  | .scopeAssessment => context.framework.ScopeAssessment
  | .establishedQualifiedScope =>
      context.framework.EstablishedQualifiedScope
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

theorem random_lattice_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (localSetup : context.framework.RandomLatticeLocalSetup)
    (equationOne :
      context.framework.equationOneAmplitudeEvolutionValueAt
        context.framework.initialLocalizedState)
    (initialAmplitudes :
      context.framework.singleSiteInitialAmplitudeValueAt
        context.framework.initialLocalizedState) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .randomLatticeSetup := by
  have localSetupClaim :=
    atomClaim context .localSetup .randomLatticeLocalSetup
      (by rfl) localSetup
  have equationOneClaim :=
    atomClaim context .equationOne .equationOneAmplitudeEvolution
      (by rfl) equationOne
  have initialAmplitudeClaim :=
    atomClaim context .singleSiteInitialAmplitude
      .singleSiteInitialAmplitude (by rfl) initialAmplitudes
  have stepsSound :
      argument.StepsSound context.interpretAtom setupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectRandomLatticeLocalSetup,
        .stateEquationOneAmplitudeEvolution,
        .stateSingleSiteInitialAmplitude, .assembleRandomLatticeSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .selectRandomLatticeLocalSetup
        .localSetup (by decide) localSetupClaim
    · exact certifyPremiseFreeStep context
        .stateEquationOneAmplitudeEvolution .equationOne
          (by decide) equationOneClaim
    · exact certifyPremiseFreeStep context
        .stateSingleSiteInitialAmplitude .singleSiteInitialAmplitude
          (by decide) initialAmplitudeClaim
    · apply certifyPremiseAwareStep context .assembleRandomLatticeSetup
        [.localSetup, .equationOne, .singleSiteInitialAmplitude]
          .setup (by decide)
      intro premises
      have localSetupFromPremises := atomOfPremise context
        [.localSetup, .equationOne, .singleSiteInitialAmplitude]
          premises .localSetup .randomLatticeLocalSetup
            (by simp) (by rfl)
      have equationOneFromPremises := atomOfPremise context
        [.localSetup, .equationOne, .singleSiteInitialAmplitude]
          premises .equationOne .equationOneAmplitudeEvolution
            (by simp) (by rfl)
      have initialAmplitudesFromPremises := atomOfPremise context
        [.localSetup, .equationOne, .singleSiteInitialAmplitude]
          premises .singleSiteInitialAmplitude .singleSiteInitialAmplitude
            (by simp) (by rfl)
      exact atomClaim context .setup .randomLatticeSetup (by rfl)
        (context.framework
          |>.random_lattice_local_setup_equation_one_and_initial_amplitudes_establish_setup
            localSetupFromPremises equationOneFromPremises
              initialAmplitudesFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds setupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .randomLatticeSetup setupRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem short_range_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (localSetup : context.framework.ShortRangeFirstOrderLocalSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortRangeRegimeSetup := by
  have localSetupClaim :=
    atomClaim context .shortRangeLocalSetup
      .shortRangeFirstOrderLocalSetup (by rfl) localSetup
  have stepsSound :
      argument.StepsSound context.interpretAtom
        shortRangeSetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectShortRangeFirstOrderLocalSetup,
        .assembleShortRangeFirstOrderSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .selectShortRangeFirstOrderLocalSetup .shortRangeLocalSetup
          (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context
        .assembleShortRangeFirstOrderSetup
          [.setup, .shortRangeLocalSetup] .shortRangeSetup
            (by decide)
      intro premises
      have randomLatticeFromPremises := atomOfPremise context
        [.setup, .shortRangeLocalSetup] premises .setup
          .randomLatticeSetup (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.setup, .shortRangeLocalSetup] premises .shortRangeLocalSetup
          .shortRangeFirstOrderLocalSetup (by simp) (by rfl)
      exact atomClaim context .shortRangeSetup
        .shortRangeFirstOrderSetup (by rfl)
        (context.framework
          |>.random_lattice_and_short_range_local_setup_establish_short_range_setup
            randomLatticeFromPremises localSetupFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds shortRangeSetupRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .shortRangeRegimeSetup shortRangeSetupRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem first_order_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (shortRangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeRegimeSetup)
    (calculation : context.framework.FirstOrderLocatorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .typicalFirstOrderNontransport := by
  have calculationClaim :=
    atomClaim context .firstOrderCalculation .firstOrderLocatorCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom firstOrderRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateFirstOrderLocatorDistribution,
        .retainFirstOrderLocatorSourceFormula,
        .retainFirstOrderProbabilitySourceFormula,
        .deriveTypicalFirstOrderNontransport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateFirstOrderLocatorDistribution .firstOrderCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainFirstOrderLocatorSourceFormula
          [.firstOrderCalculation] .firstOrderLocatorSourceFormula
            (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.firstOrderCalculation] premises
          .firstOrderCalculation .firstOrderLocatorCalculation
            (by simp) (by rfl)
      exact atomClaim context .firstOrderLocatorSourceFormula
        .firstOrderLocatorSourceFormula (by rfl)
        (context.framework
          |>.first_order_locator_calculation_retains_source_formula
            calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainFirstOrderProbabilitySourceFormula
          [.firstOrderCalculation] .firstOrderProbabilitySourceFormula
            (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.firstOrderCalculation] premises
          .firstOrderCalculation .firstOrderLocatorCalculation
            (by simp) (by rfl)
      exact atomClaim context .firstOrderProbabilitySourceFormula
        .firstOrderProbabilitySourceFormula (by rfl)
        (context.framework
          |>.first_order_locator_calculation_retains_probability_source_formula
            calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveTypicalFirstOrderNontransport
          [.shortRangeSetup, .firstOrderCalculation] .firstOrderResult
            (by decide)
      intro premises
      have shortRangeFromPremises := atomOfPremise context
        [.shortRangeSetup, .firstOrderCalculation] premises
          .shortRangeSetup .shortRangeFirstOrderSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.shortRangeSetup, .firstOrderCalculation] premises
          .firstOrderCalculation .firstOrderLocatorCalculation
            (by simp) (by rfl)
      exact atomClaim context .firstOrderResult
        .establishedTypicalFirstOrderNontransport (by rfl)
        (context.framework
          |>.typical_locator_distribution_establishes_first_order_nontransport
            shortRangeFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds firstOrderRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.shortRangeRegimeSetup, .randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact shortRangeCertificate
    · exact setupCertificate
  exact certifyRoute context .typicalFirstOrderNontransport firstOrderRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem first_order_route_exposes_locator_source_formula
    (context : SemanticContext T)
    (calculation : context.framework.FirstOrderLocatorCalculation) :
    context.interpretAtom .firstOrderLocatorSourceFormula :=
  context.framework
    |>.first_order_locator_calculation_retains_source_formula calculation

theorem first_order_route_exposes_probability_source_formula
    (context : SemanticContext T)
    (calculation : context.framework.FirstOrderLocatorCalculation) :
    context.interpretAtom .firstOrderProbabilitySourceFormula :=
  context.framework
    |>.first_order_locator_calculation_retains_probability_source_formula
      calculation

theorem first_order_route_exposes_exact_gamma_half_coefficient
    (context : SemanticContext T)
    (calculation : context.framework.FirstOrderLocatorCalculation) :
    context.framework.selectedMarkoffHoltsmarkFormulaReadout.gammaHalfValue =
      Real.sqrt Real.pi :=
  context.framework.first_order_probability_source_formula_retains_exact_gamma_half
    (context.framework
      |>.first_order_locator_calculation_retains_probability_source_formula
        calculation)

theorem interaction_range_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (localSetup : context.framework.InteractionRangeLocalSetup)
    (calculation : context.framework.InteractionRangeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interactionRangeBoundary := by
  have localSetupClaim :=
    atomClaim context .rangeLocalSetup .interactionRangeLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .rangeCalculation .interactionRangeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom rangeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectInteractionRangeLocalSetup, .assembleInteractionRangeSetup,
        .calculateInteractionRangeBoundary, .deriveShortRangeBoundary]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .selectInteractionRangeLocalSetup .rangeLocalSetup
          (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleInteractionRangeSetup
        [.setup, .rangeLocalSetup] .rangeSetup (by decide)
      intro premises
      have randomLatticeFromPremises := atomOfPremise context
        [.setup, .rangeLocalSetup] premises .setup .randomLatticeSetup
          (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.setup, .rangeLocalSetup] premises .rangeLocalSetup
          .interactionRangeLocalSetup (by simp) (by rfl)
      exact atomClaim context .rangeSetup .interactionRangeSetup
        (by rfl)
        (context.framework
          |>.random_lattice_and_range_local_setup_establish_range_setup
            randomLatticeFromPremises localSetupFromPremises)
    · exact certifyPremiseFreeStep context
        .calculateInteractionRangeBoundary .rangeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveShortRangeBoundary
        [.rangeSetup, .rangeCalculation] .rangeBoundary (by decide)
      intro premises
      have rangeSetupFromPremises := atomOfPremise context
        [.rangeSetup, .rangeCalculation] premises .rangeSetup
          .interactionRangeSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.rangeSetup, .rangeCalculation] premises .rangeCalculation
          .interactionRangeCalculation (by simp) (by rfl)
      exact atomClaim context .rangeBoundary .establishedShortRangeBoundary
        (by rfl)
        (context.framework
          |>.random_distance_calculation_establishes_only_range_boundary
            rangeSetupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rangeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .interactionRangeBoundary rangeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem high_order_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (shortRangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeRegimeSetup)
    (firstOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalFirstOrderNontransport)
    (rangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interactionRangeBoundary)
    (localSetup : context.framework.HighOrderPathLocalSetup)
    (separation :
      context.framework.CoherentReturnSeparationCalculation)
    (calculation : context.framework.MultipleScatteringPathCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .highOrderPathConvergence := by
  have localSetupClaim :=
    atomClaim context .highOrderLocalSetup .highOrderPathLocalSetup
      (by rfl) localSetup
  have separationClaim :=
    atomClaim context .coherentSeparationCalculation
      .coherentReturnSeparationCalculation (by rfl) separation
  have calculationClaim :=
    atomClaim context .highOrderCalculation
      .multipleScatteringPathCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom highOrderRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectHighOrderPathLocalSetup, .assembleHighOrderPathSetup,
        .separateCoherentReturnsFromRealTransitions,
        .calculateMultipleScatteringPaths,
        .deriveHighOrderConvergence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .selectHighOrderPathLocalSetup
        .highOrderLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleHighOrderPathSetup
        [.firstOrderResult, .rangeBoundary, .highOrderLocalSetup]
          .highOrderSetup (by decide)
      intro premises
      have firstOrderFromPremises := atomOfPremise context
        [.firstOrderResult, .rangeBoundary, .highOrderLocalSetup]
          premises .firstOrderResult
            .establishedTypicalFirstOrderNontransport (by simp) (by rfl)
      have rangeBoundaryFromPremises := atomOfPremise context
        [.firstOrderResult, .rangeBoundary, .highOrderLocalSetup]
          premises .rangeBoundary .establishedShortRangeBoundary
            (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.firstOrderResult, .rangeBoundary, .highOrderLocalSetup]
          premises .highOrderLocalSetup .highOrderPathLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .highOrderSetup .highOrderPathSetup
        (by rfl)
        (context.framework
          |>.first_order_range_and_local_setup_establish_high_order_path_setup
            firstOrderFromPremises rangeBoundaryFromPremises
              localSetupFromPremises)
    · exact certifyPremiseFreeStep context
        .separateCoherentReturnsFromRealTransitions
          .coherentSeparationCalculation (by decide) separationClaim
    · exact certifyPremiseFreeStep context
        .calculateMultipleScatteringPaths .highOrderCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveHighOrderConvergence
        [.highOrderSetup, .coherentSeparationCalculation,
          .highOrderCalculation]
        .highOrderResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.highOrderSetup, .coherentSeparationCalculation,
          .highOrderCalculation]
          premises .highOrderSetup .highOrderPathSetup
            (by simp) (by rfl)
      have separationFromPremises := atomOfPremise context
        [.highOrderSetup, .coherentSeparationCalculation,
          .highOrderCalculation]
          premises .coherentSeparationCalculation
            .coherentReturnSeparationCalculation (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.highOrderSetup, .coherentSeparationCalculation,
          .highOrderCalculation]
          premises .highOrderCalculation .multipleScatteringPathCalculation
            (by simp) (by rfl)
      exact atomClaim context .highOrderResult
        .establishedHighOrderPathConvergence (by rfl)
        (context.framework
          |>.resummation_and_path_statistics_establish_high_order_convergence
            setupFromPremises separationFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds highOrderRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.typicalFirstOrderNontransport, .interactionRangeBoundary,
          .shortRangeRegimeSetup, .randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact firstOrderCertificate
    · exact rangeCertificate
    · exact shortRangeCertificate
    · exact setupCertificate
  exact certifyRoute context .highOrderPathConvergence highOrderRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem high_order_route_exposes_normalized_finite_width_disorder_box
    (context : SemanticContext T)
    (highOrder : context.framework.EstablishedHighOrderPathConvergence) :
    (context.framework.selectedMarkoffHoltsmarkFormulaReadout
        |>.EquationNineteenFlatEnergyDensityAt) ∧
      context.framework.selectedMarkoffHoltsmarkFormulaReadout.disorderWidthValue *
          context.framework.selectedMarkoffHoltsmarkFormulaReadout.energyDensityValueAt
            0 = 1 := by
  exact
    ⟨context.framework
        |>.high_order_convergence_retains_equation_nineteen_flat_disorder
          highOrder,
      context.framework
        |>.high_order_convergence_retains_normalized_disorder_width_and_height
          highOrder⟩

theorem localization_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (shortRangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeRegimeSetup)
    (firstOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalFirstOrderNontransport)
    (rangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interactionRangeBoundary)
    (highOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highOrderPathConvergence)
    (localSetup : context.framework.LocalizationInterpretationLocalSetup)
    (calculation :
      context.framework.LocalizationInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilisticLocalization := by
  have localSetupClaim :=
    atomClaim context .localizationLocalSetup
      .localizationInterpretationLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .localizationCalculation
      .localizationInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom localizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectLocalizationInterpretationLocalSetup,
        .assembleLocalizationInterpretationSetup,
        .interpretGreenFunctionConvergence,
        .deriveProbabilisticLocalization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .selectLocalizationInterpretationLocalSetup
          .localizationLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context
        .assembleLocalizationInterpretationSetup
          [.highOrderResult, .localizationLocalSetup]
            .localizationSetup (by decide)
      intro premises
      have highOrderFromPremises := atomOfPremise context
        [.highOrderResult, .localizationLocalSetup] premises
          .highOrderResult .establishedHighOrderPathConvergence
            (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.highOrderResult, .localizationLocalSetup] premises
          .localizationLocalSetup .localizationInterpretationLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .localizationSetup
        .localizationInterpretationSetup (by rfl)
        (context.framework
          |>.high_order_and_local_setup_establish_localization_setup
            highOrderFromPremises localSetupFromPremises)
    · exact certifyPremiseFreeStep context
        .interpretGreenFunctionConvergence .localizationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveProbabilisticLocalization
          [.localizationSetup, .localizationCalculation]
            .localizationResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.localizationSetup, .localizationCalculation] premises
          .localizationSetup .localizationInterpretationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.localizationSetup, .localizationCalculation] premises
          .localizationCalculation .localizationInterpretationCalculation
            (by simp) (by rfl)
      exact atomClaim context .localizationResult
        .establishedProbabilisticLocalization (by rfl)
        (context.framework
          |>.convergent_green_function_establishes_probabilistic_localization
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds localizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.highOrderPathConvergence, .typicalFirstOrderNontransport,
          .interactionRangeBoundary, .shortRangeRegimeSetup,
          .randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact highOrderCertificate
    · exact firstOrderCertificate
    · exact rangeCertificate
    · exact shortRangeCertificate
    · exact setupCertificate
  exact certifyRoute context .probabilisticLocalization localizationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem localization_route_exposes_computed_finite_pole_weights
    (context : SemanticContext T)
    (setup : context.framework.LocalizationInterpretationSetup)
    (calculation : context.framework.LocalizationInterpretationCalculation) :
    context.framework.selectedSpectralPoleFamily.FinitePoleWeightsAt :=
  context.framework.established_localization_retains_the_computed_finite_pole_weights
    (context.framework.convergent_green_function_establishes_probabilistic_localization setup calculation)

theorem no_diffusion_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (shortRangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeRegimeSetup)
    (firstOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalFirstOrderNontransport)
    (rangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interactionRangeBoundary)
    (highOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highOrderPathConvergence)
    (localizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .probabilisticLocalization)
    (calculation :
      context.framework.NoDiffusionInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortRangeNoDiffusion := by
  have calculationClaim :=
    atomClaim context .noDiffusionCalculation
      .noDiffusionInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom noDiffusionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.interpretLocalizationAsNoDiffusion,
        .deriveShortRangeNoDiffusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .interpretLocalizationAsNoDiffusion .noDiffusionCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveShortRangeNoDiffusion
        [.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation]
        .noDiffusionResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation]
          premises .setup .randomLatticeSetup (by simp) (by rfl)
      have firstOrderFromPremises := atomOfPremise context
        [.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation]
          premises .firstOrderResult
            .establishedTypicalFirstOrderNontransport (by simp) (by rfl)
      have highOrderFromPremises := atomOfPremise context
        [.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation]
          premises .highOrderResult .establishedHighOrderPathConvergence
            (by simp) (by rfl)
      have localizationFromPremises := atomOfPremise context
        [.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation]
          premises .localizationResult
            .establishedProbabilisticLocalization (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.setup, .firstOrderResult, .highOrderResult,
          .localizationResult, .noDiffusionCalculation]
          premises .noDiffusionCalculation
            .noDiffusionInterpretationCalculation (by simp) (by rfl)
      exact atomClaim context .noDiffusionResult
        .establishedShortRangeNoDiffusion (by rfl)
        (context.framework
          |>.probabilistic_localization_establishes_model_internal_no_diffusion
            setupFromPremises firstOrderFromPremises highOrderFromPremises
              localizationFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds noDiffusionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.randomLatticeSetup, .typicalFirstOrderNontransport,
          .highOrderPathConvergence, .probabilisticLocalization,
          .shortRangeRegimeSetup, .interactionRangeBoundary]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact setupCertificate
    · exact firstOrderCertificate
    · exact highOrderCertificate
    · exact localizationCertificate
    · exact shortRangeCertificate
    · exact rangeCertificate
  exact certifyRoute context .shortRangeNoDiffusion noDiffusionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem no_diffusion_route_derives_spectral_persistence_and_the_interpreted_rate
    (context : SemanticContext T)
    (setup : context.framework.RandomLatticeSetup)
    (firstOrder : context.framework.EstablishedTypicalFirstOrderNontransport)
    (highOrder : context.framework.EstablishedHighOrderPathConvergence)
    (localized : context.framework.EstablishedProbabilisticLocalization)
    (calculation : context.framework.NoDiffusionInterpretationCalculation) :
    (0 < context.framework.selectedSpectralPoleFamily.limitingPoleWeight ∧
      context.framework.selectedSpectralPoleFamily.limitingPoleWeight ≤ 1) ∧
      context.framework.transportRateValueAt context.framework.shortRangeTransportRate = 0 := by
  have result := context.framework.probabilistic_localization_establishes_model_internal_no_diffusion
    setup firstOrder highOrder localized calculation
  exact ⟨context.framework.established_no_diffusion_retains_nonzero_initial_site_spectral_weight result,
    context.framework.established_no_diffusion_has_zero_isolated_transport_rate result⟩

/-- The setup route now entails the actual local current equation, not a derivative readout. -/
theorem random_lattice_source_inputs_derive_actual_probability_flow
    (context : SemanticContext T)
    (localSetup : context.framework.RandomLatticeLocalSetup)
    (equationOne : context.framework.equationOneAmplitudeEvolutionValueAt context.framework.initialLocalizedState)
    (initial : context.framework.singleSiteInitialAmplitudeValueAt context.framework.initialLocalizedState)
    (site : T.Site) (time : Real) (future : 0 ≤ time) :
    HasDerivWithinAt
      ((context.framework.siteEvolutionReadout context.framework.initialLocalizedState).probability site)
      ((context.framework.siteEvolutionReadout context.framework.initialLocalizedState).incomingCurrent site time)
      (Set.Ici 0) time := by
  have setup := context.framework.random_lattice_local_setup_equation_one_and_initial_amplitudes_establish_setup
    localSetup equationOne initial
  exact context.framework.random_lattice_setup_derives_the_actual_local_probability_flow setup site time future

theorem finite_random_lattice_source_inputs_derive_probability_conservation
    [Fintype T.Site] (context : SemanticContext T)
    (localSetup : context.framework.RandomLatticeLocalSetup)
    (equationOne : context.framework.equationOneAmplitudeEvolutionValueAt context.framework.initialLocalizedState)
    (initial : context.framework.singleSiteInitialAmplitudeValueAt context.framework.initialLocalizedState)
    (time : Real) (future : 0 ≤ time) :
    (context.framework.siteEvolutionReadout context.framework.initialLocalizedState).totalProbability time = 1 := by
  have setup := context.framework.random_lattice_local_setup_equation_one_and_initial_amplitudes_establish_setup
    localSetup equationOne initial
  exact context.framework.finite_random_lattice_setup_derives_unit_total_probability setup time future

theorem inverse_cube_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (localSetup : context.framework.InverseCubeBoundaryLocalSetup)
    (calculation : context.framework.InverseCubeBoundaryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inverseCubeQualifiedTransport := by
  have localSetupClaim :=
    atomClaim context .inverseCubeLocalSetup
      .inverseCubeBoundaryLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .inverseCubeCalculation
      .inverseCubeBoundaryCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom inverseCubeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectInverseCubeBoundaryLocalSetup,
        .assembleInverseCubeBoundarySetup, .calculateInverseCubeBoundary,
        .deriveInverseCubeTransport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .selectInverseCubeBoundaryLocalSetup .inverseCubeLocalSetup
          (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context
        .assembleInverseCubeBoundarySetup
          [.setup, .inverseCubeLocalSetup] .inverseCubeSetup
            (by decide)
      intro premises
      have randomLatticeFromPremises := atomOfPremise context
        [.setup, .inverseCubeLocalSetup] premises .setup
          .randomLatticeSetup (by simp) (by rfl)
      have localSetupFromPremises := atomOfPremise context
        [.setup, .inverseCubeLocalSetup] premises .inverseCubeLocalSetup
          .inverseCubeBoundaryLocalSetup (by simp) (by rfl)
      exact atomClaim context .inverseCubeSetup .inverseCubeBoundarySetup
        (by rfl)
        (context.framework
          |>.random_lattice_and_inverse_cube_local_setup_establish_boundary_setup
            randomLatticeFromPremises localSetupFromPremises)
    · exact certifyPremiseFreeStep context .calculateInverseCubeBoundary
        .inverseCubeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveInverseCubeTransport
        [.inverseCubeSetup, .inverseCubeCalculation]
          .inverseCubeResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.inverseCubeSetup, .inverseCubeCalculation] premises
          .inverseCubeSetup .inverseCubeBoundarySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.inverseCubeSetup, .inverseCubeCalculation] premises
          .inverseCubeCalculation .inverseCubeBoundaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .inverseCubeResult
        .establishedInverseCubeQualifiedTransport (by rfl)
        (context.framework
          |>.inverse_cube_boundary_establishes_slow_nonexponential_transport
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds inverseCubeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .inverseCubeQualifiedTransport inverseCubeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (shortRangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeRegimeSetup)
    (firstOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalFirstOrderNontransport)
    (rangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interactionRangeBoundary)
    (highOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highOrderPathConvergence)
    (localizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .probabilisticLocalization)
    (noDiffusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeNoDiffusion)
    (inverseCubeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inverseCubeQualifiedTransport)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have assessmentClaim :=
    atomClaim context .scopeCalculation .scopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assessBathDensityAndCriterionScope, .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .assessBathDensityAndCriterionScope .scopeCalculation
          (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedScope
        [.noDiffusionResult, .inverseCubeResult, .scopeCalculation]
          .scopeResult (by decide)
      intro premises
      have noDiffusionFromPremises := atomOfPremise context
        [.noDiffusionResult, .inverseCubeResult, .scopeCalculation]
          premises .noDiffusionResult .establishedShortRangeNoDiffusion
            (by simp) (by rfl)
      have inverseCubeFromPremises := atomOfPremise context
        [.noDiffusionResult, .inverseCubeResult, .scopeCalculation]
          premises .inverseCubeResult
            .establishedInverseCubeQualifiedTransport (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.noDiffusionResult, .inverseCubeResult, .scopeCalculation]
          premises .scopeCalculation .scopeAssessment (by simp) (by rfl)
      have scopeSetup : context.framework.ScopeAssessmentSetup :=
        ⟨noDiffusionFromPremises, inverseCubeFromPremises⟩
      exact atomClaim context .scopeResult .establishedQualifiedScope
        (by rfl)
        (context.framework
          |>.baths_density_and_range_limit_the_no_diffusion_result
            scopeSetup assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.shortRangeNoDiffusion, .inverseCubeQualifiedTransport,
          .randomLatticeSetup, .typicalFirstOrderNontransport,
          .highOrderPathConvergence, .probabilisticLocalization,
          .shortRangeRegimeSetup, .interactionRangeBoundary]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noDiffusionCertificate
    · exact inverseCubeCertificate
    · exact setupCertificate
    · exact firstOrderCertificate
    · exact highOrderCertificate
    · exact localizationCertificate
    · exact shortRangeCertificate
    · exact rangeCertificate
  exact certifyRoute context .qualifiedScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .randomLatticeSetup)
    (shortRangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeRegimeSetup)
    (firstOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .typicalFirstOrderNontransport)
    (rangeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interactionRangeBoundary)
    (highOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .highOrderPathConvergence)
    (localizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .probabilisticLocalization)
    (noDiffusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .shortRangeNoDiffusion)
    (inverseCubeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inverseCubeQualifiedTransport)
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
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      .completeResult (by decide)
    intro premises
    have firstOrderFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .firstOrderResult .establishedTypicalFirstOrderNontransport
        (by simp) (by rfl)
    have rangeBoundaryFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .rangeBoundary .establishedShortRangeBoundary
        (by simp) (by rfl)
    have highOrderFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .highOrderResult .establishedHighOrderPathConvergence
        (by simp) (by rfl)
    have localizationFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .localizationResult .establishedProbabilisticLocalization
        (by simp) (by rfl)
    have noDiffusionFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .noDiffusionResult .establishedShortRangeNoDiffusion
        (by simp) (by rfl)
    have inverseCubeFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .inverseCubeResult .establishedInverseCubeQualifiedTransport
        (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.firstOrderResult, .rangeBoundary, .highOrderResult,
        .localizationResult, .noDiffusionResult, .inverseCubeResult,
        .scopeResult]
      premises .scopeResult .establishedQualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.all_routes_establish_complete_scoped_result
          firstOrderFromPremises rangeBoundaryFromPremises
            highOrderFromPremises localizationFromPremises
              noDiffusionFromPremises inverseCubeFromPremises
                scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.typicalFirstOrderNontransport, .interactionRangeBoundary,
          .highOrderPathConvergence, .probabilisticLocalization,
          .shortRangeNoDiffusion, .inverseCubeQualifiedTransport,
          .qualifiedScope, .shortRangeRegimeSetup, .randomLatticeSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact firstOrderCertificate
    · exact rangeCertificate
    · exact highOrderCertificate
    · exact localizationCertificate
    · exact noDiffusionCertificate
    · exact inverseCubeCertificate
    · exact scopeCertificate
    · exact shortRangeCertificate
    · exact setupCertificate
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (localSetup : context.framework.RandomLatticeLocalSetup)
    (equationOne :
      context.framework.equationOneAmplitudeEvolutionValueAt
        context.framework.initialLocalizedState)
    (initialAmplitudes :
      context.framework.singleSiteInitialAmplitudeValueAt
        context.framework.initialLocalizedState)
    (shortRangeLocalSetup :
      context.framework.ShortRangeFirstOrderLocalSetup)
    (firstOrderCalculation : context.framework.FirstOrderLocatorCalculation)
    (rangeLocalSetup : context.framework.InteractionRangeLocalSetup)
    (rangeCalculation : context.framework.InteractionRangeCalculation)
    (highOrderLocalSetup : context.framework.HighOrderPathLocalSetup)
    (separation : context.framework.CoherentReturnSeparationCalculation)
    (highOrderCalculation :
      context.framework.MultipleScatteringPathCalculation)
    (localizationLocalSetup :
      context.framework.LocalizationInterpretationLocalSetup)
    (localizationCalculation :
      context.framework.LocalizationInterpretationCalculation)
    (noDiffusionCalculation :
      context.framework.NoDiffusionInterpretationCalculation)
    (inverseCubeLocalSetup :
      context.framework.InverseCubeBoundaryLocalSetup)
    (inverseCubeCalculation :
      context.framework.InverseCubeBoundaryCalculation)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have setupCertificate :=
    random_lattice_setup_route_is_semantically_realized
      context localSetup equationOne initialAmplitudes
  have shortRangeCertificate :=
    short_range_setup_route_is_semantically_realized
      context setupCertificate shortRangeLocalSetup
  have firstOrderCertificate :=
    first_order_route_is_semantically_realized
      context setupCertificate shortRangeCertificate firstOrderCalculation
  have rangeCertificate :=
    interaction_range_route_is_semantically_realized
      context setupCertificate rangeLocalSetup rangeCalculation
  have highOrderCertificate :=
    high_order_route_is_semantically_realized
      context setupCertificate shortRangeCertificate firstOrderCertificate
        rangeCertificate highOrderLocalSetup separation highOrderCalculation
  have localizationCertificate :=
    localization_route_is_semantically_realized
      context setupCertificate shortRangeCertificate firstOrderCertificate
        rangeCertificate highOrderCertificate localizationLocalSetup
          localizationCalculation
  have noDiffusionCertificate :=
    no_diffusion_route_is_semantically_realized
      context setupCertificate shortRangeCertificate firstOrderCertificate
        rangeCertificate highOrderCertificate localizationCertificate
          noDiffusionCalculation
  have inverseCubeCertificate :=
    inverse_cube_route_is_semantically_realized
      context setupCertificate inverseCubeLocalSetup inverseCubeCalculation
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context setupCertificate shortRangeCertificate firstOrderCertificate
        rangeCertificate highOrderCertificate localizationCertificate
          noDiffusionCertificate inverseCubeCertificate assessment
  have completeCertificate :=
    complete_route_is_semantically_realized
      context setupCertificate shortRangeCertificate firstOrderCertificate
        rangeCertificate highOrderCertificate localizationCertificate
          noDiffusionCertificate inverseCubeCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.randomLatticeSetup, .shortRangeRegimeSetup,
      .typicalFirstOrderNontransport, .interactionRangeBoundary,
      .highOrderPathConvergence, .probabilisticLocalization,
      .shortRangeNoDiffusion, .inverseCubeQualifiedTransport,
      .qualifiedScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact setupCertificate
  · exact shortRangeCertificate
  · exact firstOrderCertificate
  · exact rangeCertificate
  · exact highOrderCertificate
  · exact localizationCertificate
  · exact noDiffusionCertificate
  · exact inverseCubeCertificate
  · exact scopeCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (localSetup : context.framework.RandomLatticeLocalSetup)
    (equationOne :
      context.framework.equationOneAmplitudeEvolutionValueAt
        context.framework.initialLocalizedState)
    (initialAmplitudes :
      context.framework.singleSiteInitialAmplitudeValueAt
        context.framework.initialLocalizedState)
    (shortRangeLocalSetup :
      context.framework.ShortRangeFirstOrderLocalSetup)
    (firstOrderCalculation : context.framework.FirstOrderLocatorCalculation)
    (rangeLocalSetup : context.framework.InteractionRangeLocalSetup)
    (rangeCalculation : context.framework.InteractionRangeCalculation)
    (highOrderLocalSetup : context.framework.HighOrderPathLocalSetup)
    (separation : context.framework.CoherentReturnSeparationCalculation)
    (highOrderCalculation :
      context.framework.MultipleScatteringPathCalculation)
    (localizationLocalSetup :
      context.framework.LocalizationInterpretationLocalSetup)
    (localizationCalculation :
      context.framework.LocalizationInterpretationCalculation)
    (noDiffusionCalculation :
      context.framework.NoDiffusionInterpretationCalculation)
    (inverseCubeLocalSetup :
      context.framework.InverseCubeBoundaryLocalSetup)
    (inverseCubeCalculation :
      context.framework.InverseCubeBoundaryCalculation)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context localSetup equationOne
    initialAmplitudes shortRangeLocalSetup firstOrderCalculation rangeLocalSetup
      rangeCalculation highOrderLocalSetup separation highOrderCalculation
        localizationLocalSetup localizationCalculation
          noDiffusionCalculation inverseCubeLocalSetup
            inverseCubeCalculation assessment

end SemanticContext

end PhysicsLogic.Papers.AndersonLocalization1958
