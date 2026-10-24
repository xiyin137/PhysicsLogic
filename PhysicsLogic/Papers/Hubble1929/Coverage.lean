import PhysicsLogic.Papers.Hubble1929
import PhysicsLogic.Papers.Hubble1929.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Hubble 1929

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hubble1929

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : Hubble1929Types) where
  framework : NebularRelationFramework T

namespace SemanticContext

variable {T : Hubble1929Types}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .observationalDataSetup =>
      context.framework.ObservationalDataSetup
  | .proportionalModelSelectionCalculation =>
      context.framework.ProportionalModelSelectionCalculation
  | .establishedProportionalModel =>
      context.framework.EstablishedProportionalModel
  | .equationOfConditionFormula =>
      context.framework.IndividualEquationOfConditionFormulaAt
  | .individualAndGroupedFitCalculation =>
      context.framework.IndividualAndGroupedFitCalculation
  | .establishedIndividualAndGroupedFit =>
      context.framework.EstablishedIndividualAndGroupedFit
  | .reportedFitBandCompatibility =>
      context.framework.ReportedFitBandCompatibility
  | .adoptedCoefficientCalculation =>
      context.framework.AdoptedCoefficientCalculation
  | .establishedProportionalFit =>
      context.framework.EstablishedProportionalFit
  | .independentValidationCalculation =>
      context.framework.IndependentValidationCalculation
  | .establishedIndependentValidation =>
      context.framework.EstablishedIndependentValidation
  | .openCoefficientUncertaintyScope =>
      context.framework.OpenCoefficientUncertaintyScope
  | .qualifiedConclusionAssessment =>
      context.framework.QualifiedConclusionAssessment
  | .establishedQualifiedConclusion =>
      context.framework.EstablishedQualifiedConclusion
  | .distantObjectConsistencyCalculation =>
      context.framework.DistantObjectConsistencyCalculation
  | .establishedDistantObjectConsistency =>
      context.framework.EstablishedDistantObjectConsistency
  | .cosmologicalInterpretationScope =>
      context.framework.CosmologicalInterpretationScope
  | .qualifiedCosmologicalInterpretationScope =>
      context.framework.QualifiedCosmologicalInterpretationScope
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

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

theorem observational_data_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ObservationalDataSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalData := by
  have setupClaim :=
    atomClaim context .observationalData .observationalDataSetup
      (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom
        observationalDataRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservationalData]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateObservationalData
      .observationalData (by decide) setupClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationalDataRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .observationalData
      observationalDataRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem proportional_fit_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalData)
    (modelCalculation :
      context.framework.ProportionalModelSelectionCalculation)
    (fitCalculation :
      context.framework.IndividualAndGroupedFitCalculation)
    (adoptionCalculation :
      context.framework.AdoptedCoefficientCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proportionalFit := by
  have modelCalculationClaim :=
    atomClaim context .modelSelectionCalculation
      .proportionalModelSelectionCalculation (by rfl) modelCalculation
  have fitCalculationClaim :=
    atomClaim context .individualAndGroupedFitCalculation
      .individualAndGroupedFitCalculation (by rfl) fitCalculation
  have adoptionCalculationClaim :=
    atomClaim context .adoptedCoefficientCalculation
      .adoptedCoefficientCalculation (by rfl) adoptionCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        proportionalFitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyProportionalModelSelectionCalculation,
        .deriveProportionalModel,
        .retainEquationOfConditionFormula,
        .supplyIndividualAndGroupedFitCalculation,
        .deriveIndividualAndGroupedFit,
        .deriveReportedFitBandCompatibility,
        .supplyAdoptedCoefficientCalculation, .deriveProportionalFit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyProportionalModelSelectionCalculation
          .modelSelectionCalculation (by decide) modelCalculationClaim
    · apply certifyPremiseAwareStep context .deriveProportionalModel
        [.observationalData, .modelSelectionCalculation]
          .proportionalModelResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.observationalData, .modelSelectionCalculation] premises
          .observationalData .observationalDataSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.observationalData, .modelSelectionCalculation] premises
          .modelSelectionCalculation .proportionalModelSelectionCalculation
            (by simp) (by rfl)
      exact atomClaim context .proportionalModelResult
        .establishedProportionalModel (by rfl)
        (context.framework
          |>.indicated_correlation_selects_distance_weighted_solar_motion_model
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainEquationOfConditionFormula [.proportionalModelResult]
          .equationFormula (by decide)
      intro premises
      have modelFromPremises := atomOfPremise context
        [.proportionalModelResult] premises .proportionalModelResult
          .establishedProportionalModel (by simp) (by rfl)
      exact atomClaim context .equationFormula
        .equationOfConditionFormula (by rfl)
          (context.framework
            |>.established_proportional_model_retains_equation_of_condition_formula
              modelFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyIndividualAndGroupedFitCalculation
          .individualAndGroupedFitCalculation (by decide) fitCalculationClaim
    · apply certifyPremiseAwareStep context .deriveIndividualAndGroupedFit
        [.proportionalModelResult, .individualAndGroupedFitCalculation]
          .individualAndGroupedFitResult (by decide)
      intro premises
      have modelFromPremises := atomOfPremise context
        [.proportionalModelResult, .individualAndGroupedFitCalculation]
          premises .proportionalModelResult .establishedProportionalModel
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.proportionalModelResult, .individualAndGroupedFitCalculation]
          premises .individualAndGroupedFitCalculation
            .individualAndGroupedFitCalculation (by simp) (by rfl)
      exact atomClaim context .individualAndGroupedFitResult
        .establishedIndividualAndGroupedFit (by rfl)
        (context.framework
          |>.individual_and_grouped_solar_motion_solutions_establish_two_coefficients
            modelFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveReportedFitBandCompatibility [.individualAndGroupedFitResult]
          .reportedFitBandCompatibility (by decide)
      intro premises
      have fitsFromPremises := atomOfPremise context
        [.individualAndGroupedFitResult] premises
          .individualAndGroupedFitResult .establishedIndividualAndGroupedFit
            (by simp) (by rfl)
      exact atomClaim context .reportedFitBandCompatibility
        .reportedFitBandCompatibility (by rfl)
        (context.framework
          |>.established_individual_and_grouped_fit_derives_reported_band_compatibility
            fitsFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyAdoptedCoefficientCalculation .adoptedCoefficientCalculation
          (by decide) adoptionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveProportionalFit
        [.individualAndGroupedFitResult, .reportedFitBandCompatibility,
          .adoptedCoefficientCalculation]
          .fitResult (by decide)
      intro premises
      have fitsFromPremises := atomOfPremise context
        [.individualAndGroupedFitResult, .reportedFitBandCompatibility,
          .adoptedCoefficientCalculation]
          premises .individualAndGroupedFitResult
            .establishedIndividualAndGroupedFit (by simp) (by rfl)
      have compatibilityFromPremises := atomOfPremise context
        [.individualAndGroupedFitResult, .reportedFitBandCompatibility,
          .adoptedCoefficientCalculation]
          premises .reportedFitBandCompatibility
            .reportedFitBandCompatibility (by simp) (by rfl)
      have adoptionFromPremises := atomOfPremise context
        [.individualAndGroupedFitResult, .reportedFitBandCompatibility,
          .adoptedCoefficientCalculation]
          premises .adoptedCoefficientCalculation
            .adoptedCoefficientCalculation (by simp) (by rfl)
      exact atomClaim context .fitResult .establishedProportionalFit
        (by rfl)
        (context.framework
          |>.established_individual_and_grouped_fit_and_adoption_calibrate_distance_coefficient
            fitsFromPremises compatibilityFromPremises adoptionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds proportionalFitRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.observationalData]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact
    certifyRoute context .proportionalFit
      proportionalFitRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem independent_validation_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalData)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proportionalFit)
    (calculation : context.framework.IndependentValidationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .independentValidation := by
  have calculationClaim :=
    atomClaim context .validationCalculation
      .independentValidationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom validationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateIndependentValidation, .deriveIndependentValidation,
        .deriveOpenCoefficientUncertaintyScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateIndependentValidation
        .validationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveIndependentValidation
        [.fitResult, .validationCalculation] .validationResult
          (by decide)
      intro premises
      have fitFromPremises := atomOfPremise context
        [.fitResult, .validationCalculation] premises .fitResult
          .establishedProportionalFit (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fitResult, .validationCalculation] premises
          .validationCalculation .independentValidationCalculation
            (by simp) (by rfl)
      exact atomClaim context .validationResult
        .establishedIndependentValidation (by rfl)
        (context.framework
          |>.residual_and_independent_checks_support_the_fitted_relation
            fitFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveOpenCoefficientUncertaintyScope [.validationResult]
          .coefficientUncertaintyScope (by decide)
      intro premises
      have validationFromPremises := atomOfPremise context
        [.validationResult] premises .validationResult
          .establishedIndependentValidation (by simp) (by rfl)
      exact atomClaim context .coefficientUncertaintyScope
        .openCoefficientUncertaintyScope (by rfl)
        (context.framework
          |>.validation_establishes_open_coefficient_uncertainty_scope
            validationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds validationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.proportionalFit, .observationalData]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact fitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .independentValidation
      validationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem qualified_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalData)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proportionalFit)
    (validationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentValidation)
    (assessment : context.framework.QualifiedConclusionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion := by
  have assessmentClaim :=
    atomClaim context .conclusionAssessment
      .qualifiedConclusionAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom conclusionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assessQualifiedConclusion, .deriveQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .assessQualifiedConclusion
        .conclusionAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedConclusion
        [.validationResult, .conclusionAssessment]
        .qualifiedConclusion (by decide)
      intro premises
      have validationFromPremises := atomOfPremise context
        [.validationResult, .conclusionAssessment] premises
          .validationResult .establishedIndependentValidation
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.validationResult, .conclusionAssessment] premises
          .conclusionAssessment .qualifiedConclusionAssessment
            (by simp) (by rfl)
      exact atomClaim context .qualifiedConclusion
        .establishedQualifiedConclusion (by rfl)
        (context.framework
          |>.checks_establish_only_a_qualified_rough_linear_relation
            validationFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conclusionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.independentValidation, .proportionalFit, .observationalData]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact validationCertificate
    · exact fitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .qualifiedConclusion
      conclusionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem distant_object_consistency_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalData)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proportionalFit)
    (validationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentValidation)
    (conclusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedConclusion)
    (calculation : context.framework.DistantObjectConsistencyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .distantObjectConsistency := by
  have calculationClaim :=
    atomClaim context .distantCheckCalculation
      .distantObjectConsistencyCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom distantCheckRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateDistantObjectConsistency, .deriveDistantObjectConsistency]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateDistantObjectConsistency .distantCheckCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDistantObjectConsistency
        [.qualifiedConclusion, .distantCheckCalculation]
          .distantCheckResult (by decide)
      intro premises
      have conclusionFromPremises := atomOfPremise context
        [.qualifiedConclusion, .distantCheckCalculation] premises
          .qualifiedConclusion .establishedQualifiedConclusion
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.qualifiedConclusion, .distantCheckCalculation] premises
          .distantCheckCalculation .distantObjectConsistencyCalculation
            (by simp) (by rfl)
      exact atomClaim context .distantCheckResult
        .establishedDistantObjectConsistency (by rfl)
        (context.framework
          |>.ngc_7619_check_is_consistent_with_established_rough_relation
            conclusionFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds distantCheckRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.qualifiedConclusion, .independentValidation,
          .proportionalFit, .observationalData]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact conclusionCertificate
    · exact validationCertificate
    · exact fitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .distantObjectConsistency
      distantCheckRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem cosmological_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalData)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proportionalFit)
    (validationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentValidation)
    (conclusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedConclusion)
    (scope : context.framework.CosmologicalInterpretationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalInterpretation := by
  have scopeClaim :=
    atomClaim context .interpretationScope
      .cosmologicalInterpretationScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInterpretationScope, .retainInterpretationScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateInterpretationScope
        .interpretationScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainInterpretationScope
        [.qualifiedConclusion, .interpretationScope]
          .qualifiedInterpretation (by decide)
      intro premises
      have conclusionFromPremises := atomOfPremise context
        [.qualifiedConclusion, .interpretationScope] premises
          .qualifiedConclusion .establishedQualifiedConclusion
            (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.qualifiedConclusion, .interpretationScope] premises
          .interpretationScope .cosmologicalInterpretationScope
            (by simp) (by rfl)
      exact atomClaim context .qualifiedInterpretation
        .qualifiedCosmologicalInterpretationScope (by rfl)
        (context.framework
          |>.qualified_conclusion_and_scope_establish_cosmological_interpretation
            conclusionFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.qualifiedConclusion, .independentValidation,
          .proportionalFit, .observationalData]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact conclusionCertificate
    · exact validationCertificate
    · exact fitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .cosmologicalInterpretation
      interpretationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalData)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proportionalFit)
    (validationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentValidation)
    (conclusionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedConclusion)
    (distantCheckCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .distantObjectConsistency)
    (interpretationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cosmologicalInterpretation) :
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
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
      .completeResult (by decide)
    intro premises
    have setupFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .observationalData .observationalDataSetup
          (by simp) (by rfl)
    have fitFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .fitResult .establishedProportionalFit
          (by simp) (by rfl)
    have validationFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .validationResult .establishedIndependentValidation
          (by simp) (by rfl)
    have uncertaintyFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .coefficientUncertaintyScope .openCoefficientUncertaintyScope
          (by simp) (by rfl)
    have conclusionFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .qualifiedConclusion .establishedQualifiedConclusion
          (by simp) (by rfl)
    have distantCheckFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .distantCheckResult .establishedDistantObjectConsistency
          (by simp) (by rfl)
    have interpretationFromPremises := atomOfPremise context
      [.observationalData, .fitResult, .validationResult,
        .coefficientUncertaintyScope, .qualifiedConclusion,
        .distantCheckResult, .qualifiedInterpretation]
        premises .qualifiedInterpretation
          .qualifiedCosmologicalInterpretationScope
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_hubble_1929_result
          setupFromPremises fitFromPremises validationFromPremises
            uncertaintyFromPremises conclusionFromPremises
              distantCheckFromPremises
              interpretationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.observationalData, .proportionalFit, .independentValidation,
          .qualifiedConclusion, .distantObjectConsistency,
          .cosmologicalInterpretation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact setupCertificate
    · exact fitCertificate
    · exact validationCertificate
    · exact conclusionCertificate
    · exact distantCheckCertificate
    · exact interpretationCertificate
  exact
    certifyRoute context .completeScopedResult
      completeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.ObservationalDataSetup)
    (modelCalculation :
      context.framework.ProportionalModelSelectionCalculation)
    (fitCalculation :
      context.framework.IndividualAndGroupedFitCalculation)
    (adoptionCalculation :
      context.framework.AdoptedCoefficientCalculation)
    (validationCalculation :
      context.framework.IndependentValidationCalculation)
    (assessment : context.framework.QualifiedConclusionAssessment)
    (distantCalculation :
      context.framework.DistantObjectConsistencyCalculation)
    (scope : context.framework.CosmologicalInterpretationScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have setupCertificate :=
    observational_data_route_is_semantically_realized context setup
  have fitCertificate :=
    proportional_fit_route_is_semantically_realized
      context setupCertificate modelCalculation fitCalculation
        adoptionCalculation
  have validationCertificate :=
    independent_validation_route_is_semantically_realized
      context setupCertificate fitCertificate validationCalculation
  have conclusionCertificate :=
    qualified_conclusion_route_is_semantically_realized
      context setupCertificate fitCertificate validationCertificate assessment
  have distantCheckCertificate :=
    distant_object_consistency_route_is_semantically_realized
      context setupCertificate fitCertificate validationCertificate
        conclusionCertificate distantCalculation
  have interpretationCertificate :=
    cosmological_interpretation_route_is_semantically_realized
      context setupCertificate fitCertificate validationCertificate
        conclusionCertificate scope
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context setupCertificate fitCertificate validationCertificate
        conclusionCertificate distantCheckCertificate interpretationCertificate
  intro routeId
  cases routeId with
  | observationalData => exact setupCertificate
  | proportionalFit => exact fitCertificate
  | independentValidation => exact validationCertificate
  | qualifiedConclusion => exact conclusionCertificate
  | distantObjectConsistency => exact distantCheckCertificate
  | cosmologicalInterpretation => exact interpretationCertificate
  | completeScopedResult => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.Hubble1929
