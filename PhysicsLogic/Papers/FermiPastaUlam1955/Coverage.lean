import PhysicsLogic.Papers.FermiPastaUlam1955
import PhysicsLogic.Papers.FermiPastaUlam1955.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Fermi-Pasta-Ulam 1955

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every route has a checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FermiPastaUlam1955

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : FPUTypes) where
  framework : NonlinearChainFramework T

namespace SemanticContext

variable {T : FPUTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .selectedRunFamilySetup =>
      context.framework.SelectedRunFamilySetup
  | .runFamilyValidationPremises =>
      context.framework.RunFamilyValidationPremises
  | .validatedRunFamily =>
      context.framework.ValidatedRunFamily
  | .familyHamiltonianEnergyValidation =>
      context.framework.FamilyHamiltonianEnergyValidationAt
  | .quadraticPureModeSetup =>
      context.framework.QuadraticPureModeSetup
  | .quadraticRunCalculation =>
      context.framework.QuadraticRunCalculation
  | .modalEnergyFormulaCalculation =>
      context.framework.ModalEnergyFormulaCalculation
  | .figureOneQuadraticRunParameters =>
      context.framework.FigureOneQuadraticRunParameters
  | .printedFourierModalEnergyFormula =>
      context.framework.SelectedModalEnergyFormulaAt
  | .numericFirstModeOnePercentReturn =>
      context.framework.modalEnergyFormulaReadout.FirstModeOnePercentReturnAt
  | .calibratedFirstModeOnePercentReturn =>
      context.framework.modalEnergyFormulaReadout.CalibratedFirstModeOnePercentReturnAt
  | .equipartitionInterpretationBridge =>
      context.framework.EquipartitionInterpretationBridge
  | .quadraticModalReturnResult =>
      context.framework.QuadraticModalReturnResult
  | .equationOneQuadraticChainFormula =>
      context.framework.EquationOneQuadraticChainFormulaAt
        context.framework.quadraticPureModeRun
  | .familyObservationCalculation =>
      context.framework.FamilyObservationCalculation
  | .finiteMixingInterpretationBridge =>
      context.framework.FiniteMixingInterpretationBridge
  | .finiteRunFamilyEvidence =>
      context.framework.FiniteRunFamilyEvidence
  | .figureNineKineticAverageDisagreement =>
      context.framework.FigureNineKineticAverageDisagreementAt
  | .universalRapidEquipartitionRejected =>
      ¬context.framework.UniversalRapidEquipartitionOnSelectedRuns
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedFiniteTimeConclusion =>
      context.framework.QualifiedFiniteTimeConclusion
  | .positiveMatrixSetup => context.framework.linearComparison.PositiveAt
  | .perronDirectionInput => context.framework.linearComparison.PerronDirectionInputAt
  | .linearDirectionConclusion => context.framework.linearComparison.DirectionConclusionAt
  | .quasiStateInterpretation =>
      context.framework.QuasiStateInterpretation
  | .quasiStateConjecture =>
      context.framework.QuasiStateConjecture
  | .conewiseQuasiStateConjecture => context.framework.ConewiseQuasiStateConjecture

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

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

theorem finite_chain_and_validation_route_is_semantically_realized
    (context : SemanticContext T)
    (familySetup : context.framework.SelectedRunFamilySetup)
    (validationPremises :
      context.framework.RunFamilyValidationPremises) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteChainAndValidation := by
  have familySetupClaim :=
    atomClaim context .familySetup .selectedRunFamilySetup
      (by rfl) familySetup
  have premisesClaim :=
    atomClaim context .validationPremises
      .runFamilyValidationPremises (by rfl) validationPremises
  have stepsSound :
      argument.StepsSound context.interpretAtom
        validationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFamilySetup, .stateValidationPremises,
        .establishValidatedFamily, .deriveHamiltonianValidation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFamilySetup
        .familySetup (by decide) familySetupClaim
    · exact certifyPremiseFreeStep context .stateValidationPremises
        .validationPremises
          (by decide) premisesClaim
    · apply certifyPremiseAwareStep context .establishValidatedFamily
        [.familySetup, .validationPremises] .validatedFamily
          (by decide)
      intro premises
      have selectedFamilySetup := atomOfPremise context
        [.familySetup, .validationPremises] premises
          .familySetup .selectedRunFamilySetup (by simp) (by rfl)
      have selectedValidationPremises := atomOfPremise context
        [.familySetup, .validationPremises] premises
          .validationPremises .runFamilyValidationPremises
            (by simp) (by rfl)
      exact atomClaim context .validatedFamily .validatedRunFamily
        (by rfl)
        (context.framework
          |>.run_family_validation_premises_establish_validated_family
            selectedFamilySetup selectedValidationPremises)
    · apply certifyPremiseAwareStep context .deriveHamiltonianValidation
        [.validatedFamily] .hamiltonianValidation (by decide)
      intro premises
      have selectedValidated := atomOfPremise context [.validatedFamily] premises
        .validatedFamily .validatedRunFamily (by simp) (by rfl)
      exact atomClaim context .hamiltonianValidation .familyHamiltonianEnergyValidation (by rfl)
        (context.framework.the_validated_run_family_retains_force_derived_energy_checks selectedValidated)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds validationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .finiteChainAndValidation validationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quadratic_near_return_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quadraticRoute))
    (quadraticSetup : context.framework.QuadraticPureModeSetup)
    (figureOne : context.framework.FigureOneQuadraticRunParameters)
    (calculation : context.framework.QuadraticRunCalculation)
    (modal : context.framework.ModalEnergyFormulaCalculation)
    (interpretation :
      context.framework.EquipartitionInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quadraticNearReturn := by
  have setupClaim :=
    atomClaim context .quadraticSetup .quadraticPureModeSetup
      (by rfl) quadraticSetup
  have figureOneClaim :=
    atomClaim context .figureOneParameters .figureOneQuadraticRunParameters
      (by rfl) figureOne
  have calculationClaim :=
    atomClaim context .quadraticCalculation .quadraticRunCalculation
      (by rfl) calculation
  have modalClaim :=
    atomClaim context .modalFormulaCalculation .modalEnergyFormulaCalculation
      (by rfl) modal
  have bridgeClaim :=
    atomClaim context .equipartitionBridge
      .equipartitionInterpretationBridge (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom quadraticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuadraticSetup, .stateFigureOneParameters,
        .supplyQuadraticCalculation, .supplyModalFormulaCalculation,
        .supplyEquipartitionBridge, .deriveModalEnergyFormula,
        .deriveNumericFirstModeReturn, .deriveCalibratedFirstModeReturn, .deriveQuadraticResult,
        .deriveQuadraticEquation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateQuadraticSetup
        .quadraticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateFigureOneParameters
        .figureOneParameters (by decide) figureOneClaim
    · exact certifyPremiseFreeStep context .supplyQuadraticCalculation
        .quadraticCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyModalFormulaCalculation
        .modalFormulaCalculation
          (by decide) modalClaim
    · exact certifyPremiseFreeStep context .supplyEquipartitionBridge
        .equipartitionBridge
          (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveModalEnergyFormula
        [.quadraticSetup, .modalFormulaCalculation]
          .modalEnergyFormula (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.quadraticSetup, .modalFormulaCalculation]
          premises .quadraticSetup .quadraticPureModeSetup
            (by simp) (by rfl)
      have selectedModalCalculation := atomOfPremise context
        [.quadraticSetup, .modalFormulaCalculation]
          premises .modalFormulaCalculation .modalEnergyFormulaCalculation
            (by simp) (by rfl)
      exact atomClaim context .modalEnergyFormula
        .printedFourierModalEnergyFormula (by rfl)
          (context.framework
            |>.quadratic_setup_and_modal_calculation_retain_printed_fourier_energy_formulas
              selectedSetup selectedModalCalculation)
    · apply certifyPremiseAwareStep context .deriveNumericFirstModeReturn
        [.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation]
          .numericFirstModeReturn (by decide)
      intro premises
      have selectedValidated := atomOfPremise context
        [.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation]
          premises .validatedFamily .validatedRunFamily
            (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation]
          premises .quadraticSetup .quadraticPureModeSetup
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation]
          premises .quadraticCalculation .quadraticRunCalculation
            (by simp) (by rfl)
      have selectedModalCalculation := atomOfPremise context
        [.validatedFamily, .quadraticSetup,
          .quadraticCalculation, .modalFormulaCalculation]
          premises .modalFormulaCalculation .modalEnergyFormulaCalculation
            (by simp) (by rfl)
      exact atomClaim context .numericFirstModeReturn
        .numericFirstModeOnePercentReturn (by rfl)
          (context.framework
            |>.validated_quadratic_run_proves_numeric_one_percent_energy_return
              selectedValidated.1 selectedSetup selectedCalculation
                selectedModalCalculation)
    · apply certifyPremiseAwareStep context .deriveCalibratedFirstModeReturn
        [.modalEnergyFormula, .numericFirstModeReturn] .calibratedFirstModeReturn (by decide)
      intro premises
      have selectedFormula := atomOfPremise context [.modalEnergyFormula, .numericFirstModeReturn]
        premises .modalEnergyFormula .printedFourierModalEnergyFormula (by simp) (by rfl)
      have selectedReturn := atomOfPremise context [.modalEnergyFormula, .numericFirstModeReturn]
        premises .numericFirstModeReturn .numericFirstModeOnePercentReturn (by simp) (by rfl)
      exact atomClaim context .calibratedFirstModeReturn .calibratedFirstModeOnePercentReturn (by rfl)
        (context.framework.modalEnergyFormulaReadout.a_calibrated_source_formula_preserves_the_numeric_first_mode_return
          selectedFormula.2 selectedReturn)
    · apply certifyPremiseAwareStep context .deriveQuadraticResult
        [.validatedFamily, .quadraticSetup, .quadraticCalculation,
          .equipartitionBridge] .quadraticResult
          (by decide)
      intro premises
      have selectedValidated := atomOfPremise context
        [.validatedFamily, .quadraticSetup, .quadraticCalculation,
          .equipartitionBridge]
        premises .validatedFamily .validatedRunFamily (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.validatedFamily, .quadraticSetup, .quadraticCalculation,
          .equipartitionBridge]
        premises .quadraticSetup .quadraticPureModeSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.validatedFamily, .quadraticSetup, .quadraticCalculation,
          .equipartitionBridge]
        premises .quadraticCalculation .quadraticRunCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremise context
        [.validatedFamily, .quadraticSetup, .quadraticCalculation,
          .equipartitionBridge]
        premises .equipartitionBridge .equipartitionInterpretationBridge
          (by simp) (by rfl)
      exact atomClaim context .quadraticResult .quadraticModalReturnResult
        (by rfl)
        (context.framework
          |>.quadratic_run_establishes_few_mode_exchange_and_modal_near_return
            selectedValidated.1 selectedSetup selectedCalculation
              selectedInterpretation)
    · apply certifyPremiseAwareStep context .deriveQuadraticEquation
        [.quadraticResult] .quadraticEquation (by decide)
      intro premises
      have selectedResult := atomOfPremise context [.quadraticResult]
        premises .quadraticResult .quadraticModalReturnResult
          (by simp) (by rfl)
      exact atomClaim context .quadraticEquation
        .equationOneQuadraticChainFormula (by rfl)
          (context.framework
            |>.quadratic_modal_return_result_retains_equation_one_formula
              selectedResult)
  exact certifyRoute context .quadraticNearReturn quadraticRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_family_nonmixing_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds familyRoute))
    (calculation : context.framework.FamilyObservationCalculation)
    (interpretation : context.framework.FiniteMixingInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteFamilyNonmixing := by
  have calculationClaim :=
    atomClaim context .familyCalculation .familyObservationCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .finiteMixingInterpretation .finiteMixingInterpretationBridge
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom familyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyFamilyCalculation, .supplyFiniteMixingInterpretation,
        .deriveFamilyEvidence, .deriveFigureNineKineticAverages,
        .rejectUniversalRapidEquipartition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyFamilyCalculation
        .familyCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyFiniteMixingInterpretation
        .finiteMixingInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveFamilyEvidence
        [.familySetup, .validatedFamily, .familyCalculation, .finiteMixingInterpretation]
          .familyEvidence (by decide)
      intro premises
      have selectedFamilySetup := atomOfPremise context
        [.familySetup, .validatedFamily, .familyCalculation, .finiteMixingInterpretation]
        premises .familySetup .selectedRunFamilySetup (by simp) (by rfl)
      have selectedValidated := atomOfPremise context
        [.familySetup, .validatedFamily, .familyCalculation, .finiteMixingInterpretation]
        premises .validatedFamily .validatedRunFamily (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.familySetup, .validatedFamily, .familyCalculation, .finiteMixingInterpretation]
        premises .familyCalculation .familyObservationCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremise context
        [.familySetup, .validatedFamily, .familyCalculation, .finiteMixingInterpretation]
        premises .finiteMixingInterpretation .finiteMixingInterpretationBridge (by simp) (by rfl)
      exact atomClaim context .familyEvidence .finiteRunFamilyEvidence
        (by rfl)
        (context.framework
          |>.quadratic_cubic_and_broken_linear_runs_share_finite_nonmixing_evidence
            selectedFamilySetup selectedValidated.1
              selectedValidated.2.1 selectedValidated.2.2
                selectedCalculation selectedInterpretation)
    · apply certifyPremiseAwareStep context .deriveFigureNineKineticAverages
        [.validatedFamily, .familyCalculation] .figureNineKineticAverages (by decide)
      intro premises
      have selectedValidated := atomOfPremise context [.validatedFamily, .familyCalculation] premises
        .validatedFamily .validatedRunFamily (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context [.validatedFamily, .familyCalculation] premises
        .familyCalculation .familyObservationCalculation (by simp) (by rfl)
      exact atomClaim context .figureNineKineticAverages .figureNineKineticAverageDisagreement (by rfl)
        (context.framework.the_broken_linear_calculation_derives_the_figure_nine_kinetic_average_test
          selectedValidated.2.2 selectedCalculation)
    · apply certifyPremiseAwareStep context
        .rejectUniversalRapidEquipartition
        [.familyEvidence] .rapidEquipartitionRejected
          (by decide)
      intro premises
      have selectedEvidence := atomOfPremise context
        [.familyEvidence] premises .familyEvidence .finiteRunFamilyEvidence
          (by simp) (by rfl)
      exact atomClaim context .rapidEquipartitionRejected
        .universalRapidEquipartitionRejected (by rfl)
        (context.framework
          |>.finite_run_family_evidence_refutes_universal_rapid_equipartition_claim
            selectedEvidence)
  exact certifyRoute context .finiteFamilyNonmixing familyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute))
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.familyEvidence, .rapidEquipartitionRejected,
          .scopeAssessment] .qualifiedConclusion
          (by decide)
      intro premises
      have selectedEvidence := atomOfPremise context
        [.familyEvidence, .rapidEquipartitionRejected,
          .scopeAssessment]
        premises .familyEvidence .finiteRunFamilyEvidence
          (by simp) (by rfl)
      have selectedRejection := atomOfPremise context
        [.familyEvidence, .rapidEquipartitionRejected,
          .scopeAssessment]
        premises .rapidEquipartitionRejected
          .universalRapidEquipartitionRejected (by simp) (by rfl)
      have selectedScope := atomOfPremise context
        [.familyEvidence, .rapidEquipartitionRejected,
          .scopeAssessment]
        premises .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .qualifiedConclusion
        .qualifiedFiniteTimeConclusion (by rfl)
        (context.framework
          |>.finite_numerical_evidence_retains_exact_and_asymptotic_scope
            selectedEvidence selectedRejection selectedScope)
  exact certifyRoute context .scope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem positive_linear_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (positive : context.framework.linearComparison.PositiveAt)
    (perron : context.framework.linearComparison.PerronDirectionInputAt) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .positiveLinearComparison := by
  have positiveClaim := atomClaim context .positiveMatrixSetup .positiveMatrixSetup (by rfl) positive
  have perronClaim := atomClaim context .perronDirectionInput .perronDirectionInput (by rfl) perron
  have stepsSound : argument.StepsSound context.interpretAtom linearComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePositiveMatrixSetup, .supplyPerronDirectionInput, .deriveLinearDirectionConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePositiveMatrixSetup .positiveMatrixSetup (by decide) positiveClaim
    · exact certifyPremiseFreeStep context .supplyPerronDirectionInput .perronDirectionInput (by decide) perronClaim
    · apply certifyPremiseAwareStep context .deriveLinearDirectionConclusion
        [.positiveMatrixSetup, .perronDirectionInput] .linearDirectionConclusion (by decide)
      intro premises
      have selectedPositive := atomOfPremise context [.positiveMatrixSetup, .perronDirectionInput]
        premises .positiveMatrixSetup .positiveMatrixSetup (by simp) (by rfl)
      have selectedPerron := atomOfPremise context [.positiveMatrixSetup, .perronDirectionInput]
        premises .perronDirectionInput .perronDirectionInput (by simp) (by rfl)
      exact atomClaim context .linearDirectionConclusion .linearDirectionConclusion (by rfl)
        (context.framework.linearComparison.the_imported_positive_matrix_result_supplies_a_normalized_attracting_eigenray
          selectedPositive selectedPerron)
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds linearComparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .positiveLinearComparison linearComparisonRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quasi_state_proposal_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiStateRoute))
    (interpretation : context.framework.QuasiStateInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiStateProposal := by
  have interpretationClaim :=
    atomClaim context .quasiStateInterpretation
      .quasiStateInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasiStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyQuasiStateInterpretation,
        .formulateQuasiStateConjecture, .deriveConewiseQuasiStateProposal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyQuasiStateInterpretation
        .quasiStateInterpretation
          (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context
        .formulateQuasiStateConjecture
        [.qualifiedConclusion, .linearDirectionConclusion, .quasiStateInterpretation]
          .quasiStateConjecture (by decide)
      intro premises
      have selectedConclusion := atomOfPremise context
        [.qualifiedConclusion, .linearDirectionConclusion, .quasiStateInterpretation]
        premises .qualifiedConclusion .qualifiedFiniteTimeConclusion
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremise context
        [.qualifiedConclusion, .linearDirectionConclusion, .quasiStateInterpretation]
        premises .quasiStateInterpretation .quasiStateInterpretation
          (by simp) (by rfl)
      have selectedLinear := atomOfPremise context
        [.qualifiedConclusion, .linearDirectionConclusion, .quasiStateInterpretation]
        premises .linearDirectionConclusion .linearDirectionConclusion (by simp) (by rfl)
      exact atomClaim context .quasiStateConjecture .quasiStateConjecture
        (by rfl)
        (context.framework
          |>.finite_nonmixing_evidence_supports_only_the_declared_quasi_state_conjecture
            selectedConclusion selectedLinear selectedInterpretation)
    · apply certifyPremiseAwareStep context .deriveConewiseQuasiStateProposal
        [.quasiStateConjecture] .conewiseQuasiStateConjecture (by decide)
      intro premises
      have selectedProposal := atomOfPremise context [.quasiStateConjecture]
        premises .quasiStateConjecture .quasiStateConjecture (by simp) (by rfl)
      exact atomClaim context .conewiseQuasiStateConjecture .conewiseQuasiStateConjecture (by rfl)
        (context.framework.the_uniform_quasi_state_proposal_supplies_the_conewise_proposal selectedProposal)
  exact certifyRoute context .quasiStateProposal quasiStateRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (familySetup : context.framework.SelectedRunFamilySetup)
    (validationPremises :
      context.framework.RunFamilyValidationPremises)
    (quadraticSetup : context.framework.QuadraticPureModeSetup)
    (figureOne : context.framework.FigureOneQuadraticRunParameters)
    (quadraticCalculation : context.framework.QuadraticRunCalculation)
    (modalCalculation : context.framework.ModalEnergyFormulaCalculation)
    (equipartitionBridge :
      context.framework.EquipartitionInterpretationBridge)
    (familyCalculation : context.framework.FamilyObservationCalculation)
    (finiteMixingInterpretation : context.framework.FiniteMixingInterpretationBridge)
    (scopeAssessment : context.framework.ScopeAssessment)
    (positiveMatrix : context.framework.linearComparison.PositiveAt)
    (perronDirection : context.framework.linearComparison.PerronDirectionInputAt)
    (quasiStateInterpretation :
      context.framework.QuasiStateInterpretation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have validationCertificate :=
    finite_chain_and_validation_route_is_semantically_realized
      context familySetup validationPremises
  have quadraticDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quadraticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteChainAndValidation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact validationCertificate
  have quadraticCertificate :=
    quadratic_near_return_route_is_semantically_realized
      context quadraticDependencies quadraticSetup figureOne
        quadraticCalculation modalCalculation equipartitionBridge
  have familyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds familyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteChainAndValidation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact validationCertificate
  have familyCertificate :=
    finite_family_nonmixing_route_is_semantically_realized
      context familyDependencies familyCalculation finiteMixingInterpretation
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteFamilyNonmixing, .finiteChainAndValidation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact familyCertificate
    · exact validationCertificate
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context scopeDependencies scopeAssessment
  have linearCertificate := positive_linear_comparison_route_is_semantically_realized context positiveMatrix perronDirection
  have quasiStateDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiStateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.scope, .positiveLinearComparison, .finiteFamilyNonmixing,
        .finiteChainAndValidation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact scopeCertificate
    · exact linearCertificate
    · exact familyCertificate
    · exact validationCertificate
  have quasiStateCertificate :=
    quasi_state_proposal_route_is_semantically_realized
      context quasiStateDependencies quasiStateInterpretation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.finiteChainAndValidation, .quadraticNearReturn,
      .finiteFamilyNonmixing, .scope, .positiveLinearComparison, .quasiStateProposal]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact validationCertificate
  · exact quadraticCertificate
  · exact familyCertificate
  · exact scopeCertificate
  · exact linearCertificate
  · exact quasiStateCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (familySetup : context.framework.SelectedRunFamilySetup)
    (validationPremises :
      context.framework.RunFamilyValidationPremises)
    (quadraticSetup : context.framework.QuadraticPureModeSetup)
    (figureOne : context.framework.FigureOneQuadraticRunParameters)
    (quadraticCalculation : context.framework.QuadraticRunCalculation)
    (modalCalculation : context.framework.ModalEnergyFormulaCalculation)
    (equipartitionBridge :
      context.framework.EquipartitionInterpretationBridge)
    (familyCalculation : context.framework.FamilyObservationCalculation)
    (finiteMixingInterpretation : context.framework.FiniteMixingInterpretationBridge)
    (scopeAssessment : context.framework.ScopeAssessment)
    (positiveMatrix : context.framework.linearComparison.PositiveAt)
    (perronDirection : context.framework.linearComparison.PerronDirectionInputAt)
    (quasiStateInterpretation :
      context.framework.QuasiStateInterpretation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context familySetup
    validationPremises quadraticSetup figureOne quadraticCalculation
      modalCalculation equipartitionBridge familyCalculation finiteMixingInterpretation
        scopeAssessment positiveMatrix perronDirection quasiStateInterpretation

end SemanticContext

end PhysicsLogic.Papers.FermiPastaUlam1955
