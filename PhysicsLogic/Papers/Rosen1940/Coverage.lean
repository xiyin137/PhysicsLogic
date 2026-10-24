import PhysicsLogic.Papers.Rosen1940
import PhysicsLogic.Papers.Rosen1940.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Rosen 1940

Every source-map atom is interpreted by Rosen's paper-local propositions.
Every named route has a checked semantic realization theorem. Calculations,
interpretive assessments, and open programs remain explicit inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rosen1940

open PhysicsLogic.Logic

structure SemanticContext (T : Rosen1940Types) where
  framework : RosenFramework T

namespace SemanticContext

variable {T : Rosen1940Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .formalTwoMetricSetup =>
      context.framework.FormalTwoMetricSetup
  | .covarianceCalculation =>
      context.framework.CovarianceCalculation
  | .formalTwoMetricResult =>
      context.framework.FormalTwoMetricResult
  | .tensorReformulationCalculation =>
      context.framework.TensorReformulationCalculation
  | .partITensorFormula =>
      context.framework.SelectedPartITensorFormulaAt
  | .tensorReformulationResult =>
      context.framework.TensorReformulationResult
  | .covariantConditionCalculation =>
      context.framework.CovariantConditionCalculation
  | .covariantConditionResult =>
      context.framework.CovariantConditionResult
  | .physicalReinterpretationAssessment =>
      context.framework.PhysicalReinterpretationAssessment
  | .physicalReinterpretationResult =>
      context.framework.PhysicalReinterpretationResult
  | .covariantFixedBackgroundResult =>
      context.framework.CovariantFixedBackgroundResult
  | .flatSpaceMotionCalculation =>
      context.framework.FlatSpaceMotionCalculation
  | .flatSpaceMotionResult =>
      context.framework.FlatSpaceMotionResult
  | .partIIMotionFormula =>
      context.framework.SelectedPartIIMotionFormulaAt
  | .scopedEmpiricalAgreementCalculation =>
      context.framework.ScopedEmpiricalAgreementCalculation
  | .scopedEmpiricalAgreementResult =>
      context.framework.ScopedEmpiricalAgreementResult
  | .discriminatingPredictionAssessment =>
      context.framework.DiscriminatingPredictionAssessment
  | .discriminatingPredictionResult =>
      context.framework.DiscriminatingPredictionResult
  | .millerExplanationSuggested =>
      context.framework.millerResultExplanationSuggested
        context.framework.absoluteFramePrediction
  | .millerAnalysisDeferred =>
      context.framework.millerResultAnalysisDeferred
        context.framework.absoluteFramePrediction
  | .cosmologicalAssessment =>
      context.framework.CosmologicalAssessment
  | .cosmologicalResult =>
      context.framework.CosmologicalResult
  | .alternativeEquationsDeferred =>
      context.framework.alternativeFieldEquationsBecomeAvailable
          context.framework.flatMetric /\
        context.framework.alternativeFieldEquationInvestigationDeferred
          context.framework.flatMetric
  | .independentFoundationsOpen =>
      context.framework.independentPostulatesNotYetSupplied
          context.framework.flatSpaceInterpretation /\
        context.framework.independentConstructionDeferred
          context.framework.flatSpaceInterpretation
  | .openFoundationalResult =>
      context.framework.OpenFoundationalResult
  | .completePaperResult =>
      context.framework.CompletePaperResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (Prod ClaimId Prop) :=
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

theorem formal_two_metric_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FormalTwoMetricSetup)
    (calculation : context.framework.CovarianceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .formalTwoMetric := by
  have setupClaim :=
    atomClaim context .formalSetup .formalTwoMetricSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .covarianceCalculation .covarianceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom formalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFormalSetup, .supplyCovarianceCalculation,
        .deriveFormalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFormalSetup .formalSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCovarianceCalculation
        .covarianceCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFormalResult
        [.formalSetup, .covarianceCalculation] .formalResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.formalSetup, .covarianceCalculation]
          premises .formalSetup .formalTwoMetricSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.formalSetup, .covarianceCalculation]
          premises .covarianceCalculation .covarianceCalculation
            (by simp) (by rfl)
      exact atomClaim context .formalResult .formalTwoMetricResult
        (by rfl)
          (context.framework
            |>.formal_flat_metric_and_covariance_establish_two_metric_result
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds formalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .formalTwoMetric formalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem tensor_reformulation_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (calculation : context.framework.TensorReformulationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tensorReformulation := by
  have calculationClaim :=
    atomClaim context .tensorCalculation .tensorReformulationCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds tensorRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom tensorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyTensorCalculation, .retainTensorFormula,
        .deriveTensorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyTensorCalculation
        .tensorCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainTensorFormula
        [.formalResult, .tensorCalculation] .tensorFormula
          (by decide)
      intro premises
      have formalFromPremises :=
        atomOfPremise context [.formalResult, .tensorCalculation]
          premises .formalResult .formalTwoMetricResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.formalResult, .tensorCalculation]
          premises .tensorCalculation .tensorReformulationCalculation
            (by simp) (by rfl)
      exact atomClaim context .tensorFormula .partITensorFormula
        (by rfl)
          (context.framework
            |>.tensor_calculation_retains_part_i_equations_seven_through_ten
              formalFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveTensorResult
        [.formalResult, .tensorCalculation, .tensorFormula] .tensorResult
          (by decide)
      intro premises
      have formalFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorCalculation, .tensorFormula]
          premises .formalResult .formalTwoMetricResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorCalculation, .tensorFormula]
          premises .tensorCalculation .tensorReformulationCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorCalculation, .tensorFormula]
          premises .tensorFormula .partITensorFormula
            (by simp) (by rfl)
      exact atomClaim context .tensorResult .tensorReformulationResult
        (by rfl)
          (context.framework
            |>.tensor_calculation_yields_covariant_energy_reformulation
              formalFromPremises calculationFromPremises
                formulaFromPremises)
  exact
    certifyRoute context .tensorReformulation tensorRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem covariant_conditions_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (tensorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tensorReformulation)
    (calculation : context.framework.CovariantConditionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .covariantConditions := by
  have calculationClaim :=
    atomClaim context .conditionCalculation .covariantConditionCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conditionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.tensorReformulation, .formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact tensorCertificate
    · exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom conditionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyConditionCalculation, .deriveConditionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyConditionCalculation
        .conditionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveConditionResult
        [.tensorResult, .conditionCalculation] .conditionResult
          (by decide)
      intro premises
      have tensorFromPremises :=
        atomOfPremise context [.tensorResult, .conditionCalculation]
          premises .tensorResult .tensorReformulationResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.tensorResult, .conditionCalculation]
          premises .conditionCalculation .covariantConditionCalculation
            (by simp) (by rfl)
      exact atomClaim context .conditionResult .covariantConditionResult
        (by rfl)
          (context.framework
            |>.additional_covariant_conditions_restrict_solution_form
              tensorFromPremises calculationFromPremises)
  exact
    certifyRoute context .covariantConditions conditionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem physical_reinterpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (assessment : context.framework.PhysicalReinterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalReinterpretation := by
  have assessmentClaim :=
    atomClaim context .physicalAssessment
      .physicalReinterpretationAssessment (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom physicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhysicalAssessment, .derivePhysicalResult,
        .deriveFixedBackgroundResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhysicalAssessment
        .physicalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .derivePhysicalResult
        [.formalResult, .physicalAssessment] .physicalResult
          (by decide)
      intro premises
      have formalFromPremises :=
        atomOfPremise context [.formalResult, .physicalAssessment]
          premises .formalResult .formalTwoMetricResult
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.formalResult, .physicalAssessment]
          premises .physicalAssessment .physicalReinterpretationAssessment
            (by simp) (by rfl)
      exact atomClaim context .physicalResult
        .physicalReinterpretationResult (by rfl)
          (context.framework
            |>.part_ii_reinterpretation_makes_flat_metric_physical
              formalFromPremises assessmentFromPremises)
    · apply certifyPremiseAwareStep context .deriveFixedBackgroundResult
        [.formalResult, .physicalResult] .fixedBackgroundResult
          (by decide)
      intro premises
      have formalFromPremises :=
        atomOfPremise context [.formalResult, .physicalResult]
          premises .formalResult .formalTwoMetricResult
            (by simp) (by rfl)
      have physicalFromPremises :=
        atomOfPremise context [.formalResult, .physicalResult]
          premises .physicalResult .physicalReinterpretationResult
            (by simp) (by rfl)
      exact atomClaim context .fixedBackgroundResult
        .covariantFixedBackgroundResult (by rfl)
          (context.framework
            |>.physical_flat_metric_and_dynamical_gravitational_metric_realize_covariant_fixed_background
              formalFromPremises physicalFromPremises)
  exact
    certifyRoute context .physicalReinterpretation physicalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem motion_and_mass_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (physicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalReinterpretation)
    (calculation : context.framework.FlatSpaceMotionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .motionAndMass := by
  have calculationClaim :=
    atomClaim context .motionCalculation .flatSpaceMotionCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds motionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.physicalReinterpretation, .formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact physicalCertificate
    · exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom motionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMotionCalculation, .deriveMotionResult, .retainMotionFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMotionCalculation
        .motionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMotionResult
        [.physicalResult, .motionCalculation] .motionResult
          (by decide)
      intro premises
      have physicalFromPremises :=
        atomOfPremise context [.physicalResult, .motionCalculation]
          premises .physicalResult .physicalReinterpretationResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.physicalResult, .motionCalculation]
          premises .motionCalculation .flatSpaceMotionCalculation
            (by simp) (by rfl)
      exact atomClaim context .motionResult .flatSpaceMotionResult
        (by rfl)
          (context.framework
            |>.flat_interval_rewrite_yields_variable_mass_motion
              physicalFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainMotionFormula
        [.motionResult] .motionFormula (by decide)
      intro premises
      have motionFromPremises :=
        atomOfPremise context [.motionResult] premises
          .motionResult .flatSpaceMotionResult (by simp) (by rfl)
      exact atomClaim context .motionFormula .partIIMotionFormula (by rfl)
        (context.framework
          |>.variable_mass_motion_retains_part_ii_printed_mass_formulas
            motionFromPremises)
  exact
    certifyRoute context .motionAndMass motionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem empirical_agreement_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (physicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalReinterpretation)
    (motionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .motionAndMass)
    (calculation : context.framework.ScopedEmpiricalAgreementCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .empiricalAgreement := by
  have calculationClaim :=
    atomClaim context .agreementCalculation
      .scopedEmpiricalAgreementCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds agreementRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.motionAndMass, .physicalReinterpretation, .formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact motionCertificate
    · exact physicalCertificate
    · exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom agreementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyAgreementCalculation, .deriveAgreementResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyAgreementCalculation
        .agreementCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAgreementResult
        [.motionResult, .agreementCalculation] .agreementResult
          (by decide)
      intro premises
      have motionFromPremises :=
        atomOfPremise context [.motionResult, .agreementCalculation]
          premises .motionResult .flatSpaceMotionResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.motionResult, .agreementCalculation]
          premises .agreementCalculation
            .scopedEmpiricalAgreementCalculation
              (by simp) (by rfl)
      exact atomClaim context .agreementResult
        .scopedEmpiricalAgreementResult (by rfl)
          (context.framework
            |>.shared_motion_equations_give_only_scoped_empirical_agreement
              motionFromPremises calculationFromPremises)
  exact
    certifyRoute context .empiricalAgreement agreementRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem discriminating_predictions_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (physicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalReinterpretation)
    (motionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .motionAndMass)
    (agreementCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .empiricalAgreement)
    (assessment : context.framework.DiscriminatingPredictionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .discriminatingPredictions := by
  have assessmentClaim :=
    atomClaim context .discriminationAssessment
      .discriminatingPredictionAssessment (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds discriminationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.empiricalAgreement, .motionAndMass,
          .physicalReinterpretation, .formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact agreementCertificate
    · exact motionCertificate
    · exact physicalCertificate
    · exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom discriminationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDiscriminationAssessment, .deriveDiscriminationResult,
        .retainMillerSuggestion, .retainMillerDeferral]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateDiscriminationAssessment .discriminationAssessment
          (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context
        .deriveDiscriminationResult
        [.agreementResult, .discriminationAssessment]
          .discriminationResult (by decide)
      intro premises
      have agreementFromPremises :=
        atomOfPremise context
          [.agreementResult, .discriminationAssessment]
          premises .agreementResult .scopedEmpiricalAgreementResult
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.agreementResult, .discriminationAssessment]
          premises .discriminationAssessment
            .discriminatingPredictionAssessment
              (by simp) (by rfl)
      exact atomClaim context .discriminationResult
        .discriminatingPredictionResult (by rfl)
          (context.framework
            |>.later_prediction_separates_the_interpretations_but_retains_deferred_test
              agreementFromPremises assessmentFromPremises)
    · apply certifyPremiseAwareStep context .retainMillerSuggestion
        [.discriminationResult] .millerSuggestion
          (by decide)
      intro premises
      have resultFromPremises :=
        atomOfPremise context [.discriminationResult]
          premises .discriminationResult .discriminatingPredictionResult
            (by simp) (by rfl)
      exact atomClaim context .millerSuggestion
        .millerExplanationSuggested (by rfl)
          resultFromPremises.2.2.2.1
    · apply certifyPremiseAwareStep context .retainMillerDeferral
        [.discriminationResult] .millerDeferred
          (by decide)
      intro premises
      have resultFromPremises :=
        atomOfPremise context [.discriminationResult]
          premises .discriminationResult .discriminatingPredictionResult
            (by simp) (by rfl)
      exact atomClaim context .millerDeferred .millerAnalysisDeferred
        (by rfl) resultFromPremises.2.2.2.2
  exact
    certifyRoute context .discriminatingPredictions discriminationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem cosmological_consequences_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (physicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalReinterpretation)
    (assessment : context.framework.CosmologicalAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalConsequences := by
  have assessmentClaim :=
    atomClaim context .cosmologyAssessment .cosmologicalAssessment
      (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds cosmologyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.physicalReinterpretation, .formalTwoMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact physicalCertificate
    · exact formalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom cosmologyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCosmologyAssessment, .deriveCosmologyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateCosmologyAssessment
        .cosmologyAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveCosmologyResult
        [.physicalResult, .cosmologyAssessment] .cosmologyResult
          (by decide)
      intro premises
      have physicalFromPremises :=
        atomOfPremise context [.physicalResult, .cosmologyAssessment]
          premises .physicalResult .physicalReinterpretationResult
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.physicalResult, .cosmologyAssessment]
          premises .cosmologyAssessment .cosmologicalAssessment
            (by simp) (by rfl)
      exact atomClaim context .cosmologyResult .cosmologicalResult
        (by rfl)
          (context.framework
            |>.physical_flat_space_reinterprets_cosmological_scope
              physicalFromPremises assessmentFromPremises)
  exact
    certifyRoute context .cosmologicalConsequences cosmologyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (formalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalTwoMetric)
    (tensorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tensorReformulation)
    (conditionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covariantConditions)
    (physicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalReinterpretation)
    (motionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .motionAndMass)
    (agreementCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .empiricalAgreement)
    (discriminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .discriminatingPredictions)
    (cosmologyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cosmologicalConsequences)
    (alternativeEquations :
      context.interpretAtom .alternativeEquationsDeferred)
    (independentFoundations :
      context.interpretAtom .independentFoundationsOpen) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have alternativeClaim :=
    atomClaim context .alternativeEquations .alternativeEquationsDeferred
      (by rfl) alternativeEquations
  have independentClaim :=
    atomClaim context .independentFoundations .independentFoundationsOpen
      (by rfl) independentFoundations
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.formalTwoMetric, .tensorReformulation, .covariantConditions,
          .physicalReinterpretation, .motionAndMass, .empiricalAgreement,
          .discriminatingPredictions, .cosmologicalConsequences]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact formalCertificate
    · exact tensorCertificate
    · exact conditionCertificate
    · exact physicalCertificate
    · exact motionCertificate
    · exact agreementCertificate
    · exact discriminationCertificate
    · exact cosmologyCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainAlternativeEquationScope,
        .retainIndependentFoundationScope, .assembleOpenFoundations,
        .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .retainAlternativeEquationScope .alternativeEquations
          (by decide) alternativeClaim
    · exact certifyPremiseFreeStep context
        .retainIndependentFoundationScope .independentFoundations
          (by decide) independentClaim
    · apply certifyPremiseAwareStep context .assembleOpenFoundations
        [.alternativeEquations, .independentFoundations]
          .openFoundations (by decide)
      intro premises
      have alternativeFromPremises :=
        atomOfPremise context
          [.alternativeEquations, .independentFoundations]
          premises .alternativeEquations .alternativeEquationsDeferred
            (by simp) (by rfl)
      have independentFromPremises :=
        atomOfPremise context
          [.alternativeEquations, .independentFoundations]
          premises .independentFoundations .independentFoundationsOpen
            (by simp) (by rfl)
      exact atomClaim context .openFoundations .openFoundationalResult
        (by rfl)
          (And.intro alternativeFromPremises.1
            (And.intro alternativeFromPremises.2
              (And.intro independentFromPremises.1
                independentFromPremises.2)))
    · apply certifyPremiseAwareStep context .assembleCompleteResult
        [.formalResult, .tensorResult, .conditionResult,
          .physicalResult, .motionResult, .agreementResult,
          .discriminationResult, .cosmologyResult, .openFoundations]
        .completeResult (by decide)
      intro premises
      have formalFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .formalResult .formalTwoMetricResult
            (by simp) (by rfl)
      have tensorFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .tensorResult .tensorReformulationResult
            (by simp) (by rfl)
      have conditionFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .conditionResult .covariantConditionResult
            (by simp) (by rfl)
      have physicalFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .physicalResult .physicalReinterpretationResult
            (by simp) (by rfl)
      have motionFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .motionResult .flatSpaceMotionResult
            (by simp) (by rfl)
      have agreementFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .agreementResult .scopedEmpiricalAgreementResult
            (by simp) (by rfl)
      have discriminationFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .discriminationResult .discriminatingPredictionResult
            (by simp) (by rfl)
      have cosmologyFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .cosmologyResult .cosmologicalResult
            (by simp) (by rfl)
      have openFromPremises :=
        atomOfPremise context
          [.formalResult, .tensorResult, .conditionResult,
            .physicalResult, .motionResult, .agreementResult,
            .discriminationResult, .cosmologyResult, .openFoundations]
          premises .openFoundations .openFoundationalResult
            (by simp) (by rfl)
      exact atomClaim context .completeResult .completePaperResult
        (by rfl)
          (context.framework
            |>.paper_routes_preserve_formal_physical_empirical_and_open_scopes
              formalFromPremises tensorFromPremises conditionFromPremises
                physicalFromPremises motionFromPremises
                  agreementFromPremises discriminationFromPremises
                    cosmologyFromPremises openFromPremises)
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (formalSetup : context.framework.FormalTwoMetricSetup)
    (covarianceCalculation : context.framework.CovarianceCalculation)
    (tensorCalculation :
      context.framework.TensorReformulationCalculation)
    (conditionCalculation :
      context.framework.CovariantConditionCalculation)
    (physicalAssessment :
      context.framework.PhysicalReinterpretationAssessment)
    (motionCalculation : context.framework.FlatSpaceMotionCalculation)
    (agreementCalculation :
      context.framework.ScopedEmpiricalAgreementCalculation)
    (discriminationAssessment :
      context.framework.DiscriminatingPredictionAssessment)
    (cosmologyAssessment : context.framework.CosmologicalAssessment)
    (alternativeEquations :
      context.interpretAtom .alternativeEquationsDeferred)
    (independentFoundations :
      context.interpretAtom .independentFoundationsOpen) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have formalCertificate :=
    formal_two_metric_route_is_semantically_realized
      context formalSetup covarianceCalculation
  have tensorCertificate :=
    tensor_reformulation_route_is_semantically_realized
      context formalCertificate tensorCalculation
  have conditionCertificate :=
    covariant_conditions_route_is_semantically_realized
      context formalCertificate tensorCertificate conditionCalculation
  have physicalCertificate :=
    physical_reinterpretation_route_is_semantically_realized
      context formalCertificate physicalAssessment
  have motionCertificate :=
    motion_and_mass_route_is_semantically_realized
      context formalCertificate physicalCertificate motionCalculation
  have agreementCertificate :=
    empirical_agreement_route_is_semantically_realized
      context formalCertificate physicalCertificate motionCertificate
        agreementCalculation
  have discriminationCertificate :=
    discriminating_predictions_route_is_semantically_realized
      context formalCertificate physicalCertificate motionCertificate
        agreementCertificate discriminationAssessment
  have cosmologyCertificate :=
    cosmological_consequences_route_is_semantically_realized
      context formalCertificate physicalCertificate cosmologyAssessment
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context formalCertificate tensorCertificate conditionCertificate
        physicalCertificate motionCertificate agreementCertificate
          discriminationCertificate cosmologyCertificate
            alternativeEquations independentFoundations
  change routedArgument.RoutesSemanticallyCertified
    context.interpretAtom
      [.formalTwoMetric, .tensorReformulation, .covariantConditions,
        .physicalReinterpretation, .motionAndMass, .empiricalAgreement,
        .discriminatingPredictions, .cosmologicalConsequences,
        .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact formalCertificate
  · exact tensorCertificate
  · exact conditionCertificate
  · exact physicalCertificate
  · exact motionCertificate
  · exact agreementCertificate
  · exact discriminationCertificate
  · exact cosmologyCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Rosen1940
