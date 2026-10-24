import PhysicsLogic.Papers.Bekenstein1973
import PhysicsLogic.Papers.Bekenstein1973.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bekenstein 1973

Every source-map atom is interpreted by Bekenstein's paper-local semantics,
and every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bekenstein1973

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BekensteinTypes) where
  framework : BlackHoleEntropyFramework T

namespace SemanticContext

variable {T : BekensteinTypes}

open BlackHoleEntropyFramework

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .mechanicalSetup => context.framework.MechanicalAnalogySetup
  | .mechanicalCalculation =>
      context.framework.MechanicalAnalogyCalculation
  | .mechanicalInterpretation =>
      context.framework.MechanicalAnalogyInterpretation
  | .mechanicalResult => context.framework.MechanicalAnalogyResult
  | .informationSetup => context.framework.InformationSetup
  | .informationInterpretation =>
      context.framework.InformationInterpretation
  | .informationResult => context.framework.InformationResult
  | .functionalFormSetup => context.framework.FunctionalFormSetup
  | .mergerDimensionalCalculation =>
      context.framework.MergerAndDimensionalCalculation
  | .functionalFormInterpretation =>
      context.framework.FunctionalFormInterpretation
  | .equationFourteenFormula =>
      context.framework.EquationFourteenAreaEntropyFormulaAt
  | .functionalFormResult => context.framework.FunctionalFormResult
  | .oneBitSetup => context.framework.OneBitSetup
  | .particleCaptureCalculation =>
      context.framework.ParticleCaptureCalculation
  | .oneBitMatchingCalculation =>
      context.framework.OneBitMatchingCalculation
  | .equationsFifteenSixteenFormula =>
      context.framework.EquationFifteenMinimumAreaIncreaseFormulaAt ∧
        context.framework.EquationSixteenSemiclassicalEntropyFormulaAt
  | .coefficientAssessment => context.framework.CoefficientAssessment
  | .coefficientResult => context.framework.CoefficientResult
  | .generalizedLawSetup =>
      context.framework.GeneralizedSecondLawSetup
  | .informationCompensationCalculation =>
      context.framework.InformationCompensationCalculation
  | .generalizedLawInterpretation =>
      context.framework.GeneralizedSecondLawInterpretation
  | .equationNineteenFormula =>
      context.framework.EquationNineteenGeneralizedEntropyBalanceFormulaAt
  | .generalizedLawResult =>
      context.framework.GeneralizedSecondLawResult
  | .oscillatorSetup => context.framework.OscillatorSetup
  | .oscillatorCalculation => context.framework.OscillatorCalculation
  | .oscillatorInterpretation =>
      context.framework.OscillatorInterpretation
  | .oscillatorResult => context.framework.OscillatorResult
  | .thermalBeamSetup => context.framework.ThermalBeamSetup
  | .thermalBeamCalculation => context.framework.ThermalBeamCalculation
  | .thermalBeamInterpretation =>
      context.framework.ThermalBeamInterpretation
  | .thermalBeamResult => context.framework.ThermalBeamResult
  | .filteredBeamSetup => context.framework.FilteredBeamSetup
  | .filteredBeamCalculation => context.framework.FilteredBeamCalculation
  | .filteredBeamAssessment => context.framework.FilteredBeamAssessment
  | .filteredBeamResult => context.framework.FilteredBeamResult
  | .singleQuantumSetup => context.framework.SingleQuantumSetup
  | .singleQuantumCalculation =>
      context.framework.SingleQuantumCalculation
  | .singleQuantumInterpretation =>
      context.framework.SingleQuantumInterpretation
  | .singleQuantumResult => context.framework.SingleQuantumResult
  | .gerochSetup => context.framework.GerochSetup
  | .gerochCalculation => context.framework.GerochCalculation
  | .gerochInterpretation => context.framework.GerochInterpretation
  | .gerochResult => context.framework.GerochResult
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
The mechanical-result atom retains the selected pp. 2334-2335 equations
(1)-(9) readout beside the qualitative thermodynamic analogy.
-/
theorem mechanical_result_atom_retains_selected_kerr_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .mechanicalResult) :
    context.framework.SelectedKerrMechanicalFormulaAt := by
  change context.framework.MechanicalAnalogyResult at result
  exact
    context.framework
      |>.mechanical_result_retains_selected_kerr_formula result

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
    (stepId : StepId) (claimId : ClaimId)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (holds : argument.ClaimHolds context.interpretAtom claimId) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom stepId claimId
      (by decide) stepLookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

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
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom stepId premiseIds claimId
      (by decide) stepLookup (fun premises =>
        atomClaim context claimId atom formulaLookup (derive premises))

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

theorem mechanical_analogy_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MechanicalAnalogySetup)
    (calculation : context.framework.MechanicalAnalogyCalculation)
    (interpretation : context.framework.MechanicalAnalogyInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mechanicalAnalogy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom mechanicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMechanicalSetup, .supplyMechanicalCalculation,
        .supplyMechanicalInterpretation, .interpretMechanicalAnalogy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMechanicalSetup
        .mechanicalSetup .mechanicalSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyMechanicalCalculation
        .mechanicalCalculation .mechanicalCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyMechanicalInterpretation .mechanicalInterpretation
          .mechanicalInterpretation (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context .interpretMechanicalAnalogy
        [.mechanicalSetup, .mechanicalCalculation, .mechanicalInterpretation]
          .mechanicalResult .mechanicalResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .mechanicalSetup .mechanicalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .mechanicalCalculation .mechanicalCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .mechanicalInterpretation .mechanicalInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.black_hole_mechanics_has_a_formal_thermodynamic_analogy
          selectedSetup selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mechanicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .mechanicalAnalogy mechanicalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem information_entropy_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (setup : context.framework.InformationSetup)
    (interpretation : context.framework.InformationInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .informationEntropy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom informationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInformationSetup, .supplyInformationInterpretation,
        .deriveInformationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateInformationSetup
        .informationSetup .informationSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyInformationInterpretation
        .informationInterpretation .informationInterpretation
          (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context .deriveInformationResult
        [.mechanicalResult, .informationSetup, .informationInterpretation]
          .informationResult .informationResult (by decide) (by rfl)
      intro premises
      have mechanicalResult := atomOfPremiseIn context premises
        .mechanicalResult .mechanicalResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .informationSetup .informationSetup (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .informationInterpretation .informationInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.inaccessible_interior_information_motivates_black_hole_entropy
          mechanicalResult selectedSetup selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds informationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact mechanical
  exact certifyRoute context .informationEntropy informationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem area_entropy_form_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (setup : context.framework.FunctionalFormSetup)
    (calculation : context.framework.MergerAndDimensionalCalculation)
    (interpretation : context.framework.FunctionalFormInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .areaEntropyFunctionalForm := by
  have stepsSound :
      argument.StepsSound context.interpretAtom functionalFormRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
        .supplyFunctionalFormInterpretation, .retainEquationFourteenFormula,
        .interpretFunctionalForm]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFunctionalFormSetup
        .functionalFormSetup .functionalFormSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyMergerDimensionalCalculation .mergerDimensionalCalculation
          .mergerDimensionalCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyFunctionalFormInterpretation .functionalFormInterpretation
          .functionalFormInterpretation
          (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context
        .retainEquationFourteenFormula
        [.informationResult, .functionalFormSetup,
          .mergerDimensionalCalculation, .functionalFormInterpretation]
          .equationFourteenFormula .equationFourteenFormula
          (by decide) (by rfl)
      intro premises
      have informationResult := atomOfPremiseIn context premises
        .informationResult .informationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .functionalFormSetup .functionalFormSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .mergerDimensionalCalculation .mergerDimensionalCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .functionalFormInterpretation .functionalFormInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.functional_form_route_retains_equation_fourteen
          informationResult selectedSetup selectedCalculation
            selectedInterpretation
    · apply certifyPremiseAwareAtomStep context .interpretFunctionalForm
        [.informationResult, .functionalFormSetup,
          .mergerDimensionalCalculation, .functionalFormInterpretation]
          .functionalFormResult .functionalFormResult
          (by decide) (by rfl)
      intro premises
      have informationResult := atomOfPremiseIn context premises
        .informationResult .informationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .functionalFormSetup .functionalFormSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .mergerDimensionalCalculation .mergerDimensionalCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .functionalFormInterpretation .functionalFormInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.merger_consistency_and_dimensions_select_linear_planck_area_scaling
          informationResult selectedSetup selectedCalculation
            selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds functionalFormRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.informationEntropy, .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact information
    · exact mechanical
  exact certifyRoute context .areaEntropyFunctionalForm functionalFormRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem one_bit_coefficient_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (setup : context.framework.OneBitSetup)
    (capture : context.framework.ParticleCaptureCalculation)
    (matching : context.framework.OneBitMatchingCalculation)
    (assessment : context.framework.CoefficientAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneBitCoefficient := by
  have stepsSound :
      argument.StepsSound context.interpretAtom coefficientRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOneBitSetup, .supplyParticleCaptureCalculation,
        .supplyOneBitMatching, .supplyCoefficientAssessment,
        .retainEquationsFifteenSixteenFormula, .assessCoefficient]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOneBitSetup
        .oneBitSetup .oneBitSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyParticleCaptureCalculation .particleCaptureCalculation
          .particleCaptureCalculation (by decide) (by rfl) capture
    · exact certifyPremiseFreeAtomStep context .supplyOneBitMatching
        .oneBitMatchingCalculation .oneBitMatchingCalculation
          (by decide) (by rfl) matching
    · exact certifyPremiseFreeAtomStep context .supplyCoefficientAssessment
        .coefficientAssessment .coefficientAssessment
          (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context
        .retainEquationsFifteenSixteenFormula
        [.functionalFormResult, .oneBitSetup, .particleCaptureCalculation,
          .oneBitMatchingCalculation, .coefficientAssessment]
          .equationsFifteenSixteenFormula .equationsFifteenSixteenFormula
          (by decide) (by rfl)
      intro premises
      have functionalFormResult := atomOfPremiseIn context premises
        .functionalFormResult .functionalFormResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .oneBitSetup .oneBitSetup (by simp) (by rfl)
      have selectedCapture := atomOfPremiseIn context premises
        .particleCaptureCalculation .particleCaptureCalculation
          (by simp) (by rfl)
      have selectedMatching := atomOfPremiseIn context premises
        .oneBitMatchingCalculation .oneBitMatchingCalculation
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .coefficientAssessment .coefficientAssessment (by simp) (by rfl)
      exact context.framework
        |>.coefficient_route_retains_equations_fifteen_and_sixteen
          functionalFormResult selectedSetup selectedCapture
            selectedMatching selectedAssessment
    · apply certifyPremiseAwareAtomStep context .assessCoefficient
        [.functionalFormResult, .oneBitSetup, .particleCaptureCalculation,
          .oneBitMatchingCalculation, .coefficientAssessment]
          .coefficientResult .coefficientResult (by decide) (by rfl)
      intro premises
      have functionalFormResult := atomOfPremiseIn context premises
        .functionalFormResult .functionalFormResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .oneBitSetup .oneBitSetup (by simp) (by rfl)
      have selectedCapture := atomOfPremiseIn context premises
        .particleCaptureCalculation .particleCaptureCalculation
          (by simp) (by rfl)
      have selectedMatching := atomOfPremiseIn context premises
        .oneBitMatchingCalculation .oneBitMatchingCalculation
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .coefficientAssessment .coefficientAssessment (by simp) (by rfl)
      exact context.framework
        |>.one_bit_capture_gives_a_semiclassical_coefficient_not_an_exact_one
          functionalFormResult selectedSetup selectedCapture
            selectedMatching selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coefficientRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.areaEntropyFunctionalForm, .informationEntropy,
          .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact functionalForm
    · exact information
    · exact mechanical
  exact certifyRoute context .oneBitCoefficient coefficientRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem generalized_second_law_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (setup : context.framework.GeneralizedSecondLawSetup)
    (calculation : context.framework.InformationCompensationCalculation)
    (interpretation : context.framework.GeneralizedSecondLawInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedSecondLaw := by
  have stepsSound :
      argument.StepsSound context.interpretAtom generalizedLawRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralizedLawSetup, .supplyInformationCompensation,
        .supplyGeneralizedLawInterpretation, .retainEquationNineteenFormula,
        .interpretGeneralizedLaw]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGeneralizedLawSetup
        .generalizedLawSetup .generalizedLawSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyInformationCompensation .informationCompensationCalculation
          .informationCompensationCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyGeneralizedLawInterpretation .generalizedLawInterpretation
          .generalizedLawInterpretation
          (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context
        .retainEquationNineteenFormula
        [.informationResult, .generalizedLawSetup,
          .informationCompensationCalculation, .generalizedLawInterpretation]
          .equationNineteenFormula .equationNineteenFormula
          (by decide) (by rfl)
      intro premises
      have informationResult := atomOfPremiseIn context premises
        .informationResult .informationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .generalizedLawSetup .generalizedLawSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .informationCompensationCalculation .informationCompensationCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .generalizedLawInterpretation .generalizedLawInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.generalized_law_route_retains_equation_nineteen
          informationResult selectedSetup selectedCalculation
            selectedInterpretation
    · apply certifyPremiseAwareAtomStep context .interpretGeneralizedLaw
        [.informationResult, .generalizedLawSetup,
          .informationCompensationCalculation, .generalizedLawInterpretation]
          .generalizedLawResult .generalizedLawResult
          (by decide) (by rfl)
      intro premises
      have informationResult := atomOfPremiseIn context premises
        .informationResult .informationResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .generalizedLawSetup .generalizedLawSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .informationCompensationCalculation .informationCompensationCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .generalizedLawInterpretation .generalizedLawInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.inaccessible_information_supports_the_generalized_second_law
          informationResult selectedSetup selectedCalculation
            selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalizedLawRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.informationEntropy, .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact information
    · exact mechanical
  exact certifyRoute context .generalizedSecondLaw generalizedLawRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem oscillator_test_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (coefficient :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneBitCoefficient)
    (generalizedLaw :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedSecondLaw)
    (setup : context.framework.OscillatorSetup)
    (calculation : context.framework.OscillatorCalculation)
    (interpretation : context.framework.OscillatorInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oscillatorTest := by
  have stepsSound :
      argument.StepsSound context.interpretAtom oscillatorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOscillatorSetup, .supplyOscillatorCalculation,
        .supplyOscillatorInterpretation, .deriveOscillatorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOscillatorSetup
        .oscillatorSetup .oscillatorSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyOscillatorCalculation
        .oscillatorCalculation .oscillatorCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyOscillatorInterpretation .oscillatorInterpretation
          .oscillatorInterpretation (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context .deriveOscillatorResult
        [.generalizedLawResult, .coefficientResult, .oscillatorSetup,
          .oscillatorCalculation, .oscillatorInterpretation]
          .oscillatorResult .oscillatorResult (by decide) (by rfl)
      intro premises
      have generalizedLawResult := atomOfPremiseIn context premises
        .generalizedLawResult .generalizedLawResult (by simp) (by rfl)
      have coefficientResult := atomOfPremiseIn context premises
        .coefficientResult .coefficientResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .oscillatorSetup .oscillatorSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .oscillatorCalculation .oscillatorCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .oscillatorInterpretation .oscillatorInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.thermal_oscillator_capture_obeys_the_generalized_second_law
          generalizedLawResult coefficientResult selectedSetup
            selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oscillatorRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedSecondLaw, .oneBitCoefficient,
          .areaEntropyFunctionalForm, .informationEntropy,
          .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact generalizedLaw
    · exact coefficient
    · exact functionalForm
    · exact information
    · exact mechanical
  exact certifyRoute context .oscillatorTest oscillatorRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem thermal_beam_test_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (coefficient :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneBitCoefficient)
    (generalizedLaw :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedSecondLaw)
    (setup : context.framework.ThermalBeamSetup)
    (calculation : context.framework.ThermalBeamCalculation)
    (interpretation : context.framework.ThermalBeamInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalBeamTest := by
  have stepsSound :
      argument.StepsSound context.interpretAtom thermalBeamRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermalBeamSetup, .supplyThermalBeamCalculation,
        .supplyThermalBeamInterpretation, .deriveThermalBeamResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateThermalBeamSetup
        .thermalBeamSetup .thermalBeamSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyThermalBeamCalculation .thermalBeamCalculation
          .thermalBeamCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyThermalBeamInterpretation .thermalBeamInterpretation
          .thermalBeamInterpretation (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context .deriveThermalBeamResult
        [.generalizedLawResult, .coefficientResult, .thermalBeamSetup,
          .thermalBeamCalculation, .thermalBeamInterpretation]
          .thermalBeamResult .thermalBeamResult (by decide) (by rfl)
      intro premises
      have generalizedLawResult := atomOfPremiseIn context premises
        .generalizedLawResult .generalizedLawResult (by simp) (by rfl)
      have coefficientResult := atomOfPremiseIn context premises
        .coefficientResult .coefficientResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .thermalBeamSetup .thermalBeamSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .thermalBeamCalculation .thermalBeamCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .thermalBeamInterpretation .thermalBeamInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.thermal_beam_capture_obeys_the_law_in_geometrical_optics
          generalizedLawResult coefficientResult selectedSetup
            selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermalBeamRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedSecondLaw, .oneBitCoefficient,
          .areaEntropyFunctionalForm, .informationEntropy,
          .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact generalizedLaw
    · exact coefficient
    · exact functionalForm
    · exact information
    · exact mechanical
  exact certifyRoute context .thermalBeamTest thermalBeamRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem filtered_beam_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (coefficient :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneBitCoefficient)
    (generalizedLaw :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedSecondLaw)
    (thermalBeam :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalBeamTest)
    (setup : context.framework.FilteredBeamSetup)
    (calculation : context.framework.FilteredBeamCalculation)
    (assessment : context.framework.FilteredBeamAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .filteredBeamFluctuationResolution := by
  have stepsSound :
      argument.StepsSound context.interpretAtom filteredBeamRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFilteredBeamSetup, .supplyFilteredBeamCalculation,
        .supplyFilteredBeamAssessment, .assessFilteredBeam]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFilteredBeamSetup
        .filteredBeamSetup .filteredBeamSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyFilteredBeamCalculation .filteredBeamCalculation
          .filteredBeamCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .supplyFilteredBeamAssessment
        .filteredBeamAssessment .filteredBeamAssessment
          (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .assessFilteredBeam
        [.thermalBeamResult, .filteredBeamSetup, .filteredBeamCalculation,
          .filteredBeamAssessment]
          .filteredBeamResult .filteredBeamResult (by decide) (by rfl)
      intro premises
      have thermalBeamResult := atomOfPremiseIn context premises
        .thermalBeamResult .thermalBeamResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .filteredBeamSetup .filteredBeamSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .filteredBeamCalculation .filteredBeamCalculation
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .filteredBeamAssessment .filteredBeamAssessment
          (by simp) (by rfl)
      exact context.framework
        |>.filtered_low_temperature_beam_exits_the_continuous_statistical_regime
          thermalBeamResult selectedSetup selectedCalculation
            selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds filteredBeamRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.thermalBeamTest, .generalizedSecondLaw, .oneBitCoefficient,
          .areaEntropyFunctionalForm, .informationEntropy,
          .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact thermalBeam
    · exact generalizedLaw
    · exact coefficient
    · exact functionalForm
    · exact information
    · exact mechanical
  exact certifyRoute context .filteredBeamFluctuationResolution
    filteredBeamRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem individual_quantum_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (coefficient :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneBitCoefficient)
    (generalizedLaw :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedSecondLaw)
    (thermalBeam :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalBeamTest)
    (filteredBeam :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .filteredBeamFluctuationResolution)
    (setup : context.framework.SingleQuantumSetup)
    (calculation : context.framework.SingleQuantumCalculation)
    (interpretation : context.framework.SingleQuantumInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .individualQuantumTest := by
  have stepsSound :
      argument.StepsSound context.interpretAtom singleQuantumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSingleQuantumSetup, .supplySingleQuantumCalculation,
        .supplySingleQuantumInterpretation, .deriveSingleQuantumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSingleQuantumSetup
        .singleQuantumSetup .singleQuantumSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplySingleQuantumCalculation .singleQuantumCalculation
          .singleQuantumCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplySingleQuantumInterpretation .singleQuantumInterpretation
          .singleQuantumInterpretation (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context .deriveSingleQuantumResult
        [.filteredBeamResult, .thermalBeamResult, .singleQuantumSetup,
          .singleQuantumCalculation, .singleQuantumInterpretation]
          .singleQuantumResult .singleQuantumResult (by decide) (by rfl)
      intro premises
      have filteredBeamResult := atomOfPremiseIn context premises
        .filteredBeamResult .filteredBeamResult (by simp) (by rfl)
      have thermalBeamResult := atomOfPremiseIn context premises
        .thermalBeamResult .thermalBeamResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .singleQuantumSetup .singleQuantumSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .singleQuantumCalculation .singleQuantumCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .singleQuantumInterpretation .singleQuantumInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.individual_quantum_accounting_restores_the_entropy_test
          filteredBeamResult thermalBeamResult selectedSetup
            selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds singleQuantumRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.filteredBeamFluctuationResolution, .thermalBeamTest,
          .generalizedSecondLaw, .oneBitCoefficient,
          .areaEntropyFunctionalForm, .informationEntropy,
          .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact filteredBeam
    · exact thermalBeam
    · exact generalizedLaw
    · exact coefficient
    · exact functionalForm
    · exact information
    · exact mechanical
  exact certifyRoute context .individualQuantumTest singleQuantumRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem geroch_engine_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (coefficient :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneBitCoefficient)
    (generalizedLaw :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedSecondLaw)
    (setup : context.framework.GerochSetup)
    (calculation : context.framework.GerochCalculation)
    (interpretation : context.framework.GerochInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gerochEngine := by
  have stepsSound :
      argument.StepsSound context.interpretAtom gerochRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGerochSetup, .supplyGerochCalculation,
        .supplyGerochInterpretation, .interpretGerochResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGerochSetup
        .gerochSetup .gerochSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyGerochCalculation
        .gerochCalculation .gerochCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .supplyGerochInterpretation
        .gerochInterpretation .gerochInterpretation
          (by decide) (by rfl) interpretation
    · apply certifyPremiseAwareAtomStep context .interpretGerochResult
        [.generalizedLawResult, .coefficientResult, .gerochSetup,
          .gerochCalculation, .gerochInterpretation]
          .gerochResult .gerochResult (by decide) (by rfl)
      intro premises
      have generalizedLawResult := atomOfPremiseIn context premises
        .generalizedLawResult .generalizedLawResult (by simp) (by rfl)
      have coefficientResult := atomOfPremiseIn context premises
        .coefficientResult .coefficientResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .gerochSetup .gerochSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .gerochCalculation .gerochCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .gerochInterpretation .gerochInterpretation (by simp) (by rfl)
      exact context.framework
        |>.finite_box_size_blocks_the_geroch_perpetual_motion_machine
          generalizedLawResult coefficientResult selectedSetup
            selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gerochRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedSecondLaw, .oneBitCoefficient,
          .areaEntropyFunctionalForm, .informationEntropy,
          .mechanicalAnalogy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact generalizedLaw
    · exact coefficient
    · exact functionalForm
    · exact information
    · exact mechanical
  exact certifyRoute context .gerochEngine gerochRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (mechanical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mechanicalAnalogy)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .informationEntropy)
    (functionalForm :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaEntropyFunctionalForm)
    (coefficient :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneBitCoefficient)
    (generalizedLaw :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedSecondLaw)
    (oscillator :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oscillatorTest)
    (thermalBeam :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalBeamTest)
    (filteredBeam :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .filteredBeamFluctuationResolution)
    (quantum :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .individualQuantumTest)
    (geroch :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gerochEngine) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.mechanicalResult, .informationResult, .functionalFormResult,
        .coefficientResult, .generalizedLawResult, .oscillatorResult,
        .thermalBeamResult, .filteredBeamResult, .singleQuantumResult,
        .gerochResult]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have mechanicalResult := atomOfPremiseIn context premises
      .mechanicalResult .mechanicalResult (by simp) (by rfl)
    have informationResult := atomOfPremiseIn context premises
      .informationResult .informationResult (by simp) (by rfl)
    have functionalFormResult := atomOfPremiseIn context premises
      .functionalFormResult .functionalFormResult (by simp) (by rfl)
    have coefficientResult := atomOfPremiseIn context premises
      .coefficientResult .coefficientResult (by simp) (by rfl)
    have generalizedLawResult := atomOfPremiseIn context premises
      .generalizedLawResult .generalizedLawResult (by simp) (by rfl)
    have oscillatorResult := atomOfPremiseIn context premises
      .oscillatorResult .oscillatorResult (by simp) (by rfl)
    have thermalBeamResult := atomOfPremiseIn context premises
      .thermalBeamResult .thermalBeamResult (by simp) (by rfl)
    have filteredBeamResult := atomOfPremiseIn context premises
      .filteredBeamResult .filteredBeamResult (by simp) (by rfl)
    have quantumResult := atomOfPremiseIn context premises
      .singleQuantumResult .singleQuantumResult (by simp) (by rfl)
    have gerochResult := atomOfPremiseIn context premises
      .gerochResult .gerochResult (by simp) (by rfl)
    exact context.framework
      |>.independent_routes_establish_the_complete_scoped_result
        mechanicalResult informationResult functionalFormResult
          coefficientResult generalizedLawResult oscillatorResult
            thermalBeamResult filteredBeamResult quantumResult gerochResult
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.mechanicalAnalogy, .informationEntropy,
          .areaEntropyFunctionalForm, .oneBitCoefficient,
          .generalizedSecondLaw, .oscillatorTest, .thermalBeamTest,
          .filteredBeamFluctuationResolution, .individualQuantumTest,
          .gerochEngine]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mechanical
    · exact information
    · exact functionalForm
    · exact coefficient
    · exact generalizedLaw
    · exact oscillator
    · exact thermalBeam
    · exact filteredBeam
    · exact quantum
    · exact geroch
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (mechanicalSetup : context.framework.MechanicalAnalogySetup)
    (mechanicalCalculation :
      context.framework.MechanicalAnalogyCalculation)
    (mechanicalInterpretation :
      context.framework.MechanicalAnalogyInterpretation)
    (informationSetup : context.framework.InformationSetup)
    (informationInterpretation :
      context.framework.InformationInterpretation)
    (functionalFormSetup : context.framework.FunctionalFormSetup)
    (mergerCalculation :
      context.framework.MergerAndDimensionalCalculation)
    (functionalFormInterpretation :
      context.framework.FunctionalFormInterpretation)
    (oneBitSetup : context.framework.OneBitSetup)
    (particleCapture : context.framework.ParticleCaptureCalculation)
    (oneBitMatching : context.framework.OneBitMatchingCalculation)
    (coefficientAssessment : context.framework.CoefficientAssessment)
    (generalizedLawSetup :
      context.framework.GeneralizedSecondLawSetup)
    (informationCompensation :
      context.framework.InformationCompensationCalculation)
    (generalizedLawInterpretation :
      context.framework.GeneralizedSecondLawInterpretation)
    (oscillatorSetup : context.framework.OscillatorSetup)
    (oscillatorCalculation : context.framework.OscillatorCalculation)
    (oscillatorInterpretation :
      context.framework.OscillatorInterpretation)
    (thermalBeamSetup : context.framework.ThermalBeamSetup)
    (thermalBeamCalculation :
      context.framework.ThermalBeamCalculation)
    (thermalBeamInterpretation :
      context.framework.ThermalBeamInterpretation)
    (filteredBeamSetup : context.framework.FilteredBeamSetup)
    (filteredBeamCalculation :
      context.framework.FilteredBeamCalculation)
    (filteredBeamAssessment :
      context.framework.FilteredBeamAssessment)
    (singleQuantumSetup : context.framework.SingleQuantumSetup)
    (singleQuantumCalculation :
      context.framework.SingleQuantumCalculation)
    (singleQuantumInterpretation :
      context.framework.SingleQuantumInterpretation)
    (gerochSetup : context.framework.GerochSetup)
    (gerochCalculation : context.framework.GerochCalculation)
    (gerochInterpretation : context.framework.GerochInterpretation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have mechanical :=
    mechanical_analogy_route_is_semantically_realized
      context mechanicalSetup mechanicalCalculation mechanicalInterpretation
  have information :=
    information_entropy_route_is_semantically_realized
      context mechanical informationSetup informationInterpretation
  have functionalForm :=
    area_entropy_form_route_is_semantically_realized
      context mechanical information functionalFormSetup mergerCalculation
        functionalFormInterpretation
  have coefficient :=
    one_bit_coefficient_route_is_semantically_realized
      context mechanical information functionalForm oneBitSetup
        particleCapture oneBitMatching coefficientAssessment
  have generalizedLaw :=
    generalized_second_law_route_is_semantically_realized
      context mechanical information generalizedLawSetup
        informationCompensation generalizedLawInterpretation
  have oscillator :=
    oscillator_test_route_is_semantically_realized
      context mechanical information functionalForm coefficient
        generalizedLaw oscillatorSetup oscillatorCalculation
          oscillatorInterpretation
  have thermalBeam :=
    thermal_beam_test_route_is_semantically_realized
      context mechanical information functionalForm coefficient
        generalizedLaw thermalBeamSetup thermalBeamCalculation
          thermalBeamInterpretation
  have filteredBeam :=
    filtered_beam_route_is_semantically_realized
      context mechanical information functionalForm coefficient
        generalizedLaw thermalBeam filteredBeamSetup
          filteredBeamCalculation filteredBeamAssessment
  have quantum :=
    individual_quantum_route_is_semantically_realized
      context mechanical information functionalForm coefficient
        generalizedLaw thermalBeam filteredBeam singleQuantumSetup
          singleQuantumCalculation singleQuantumInterpretation
  have geroch :=
    geroch_engine_route_is_semantically_realized
      context mechanical information functionalForm coefficient
        generalizedLaw gerochSetup gerochCalculation gerochInterpretation
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context mechanical information functionalForm coefficient
        generalizedLaw oscillator thermalBeam filteredBeam quantum geroch
  intro routeId
  cases routeId with
  | mechanicalAnalogy => exact mechanical
  | informationEntropy => exact information
  | areaEntropyFunctionalForm => exact functionalForm
  | oneBitCoefficient => exact coefficient
  | generalizedSecondLaw => exact generalizedLaw
  | oscillatorTest => exact oscillator
  | thermalBeamTest => exact thermalBeam
  | filteredBeamFluctuationResolution => exact filteredBeam
  | individualQuantumTest => exact quantum
  | gerochEngine => exact geroch
  | completeScopedResult => exact complete

end SemanticContext

end PhysicsLogic.Papers.Bekenstein1973
