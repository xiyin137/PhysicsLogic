import PhysicsLogic.Papers.AdamsEtAl2006
import PhysicsLogic.Papers.AdamsEtAl2006.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Adams et al. 2006

Every source-map atom is interpreted through the paper-local EFT,
background, dispersive, completion, application, and scope semantics. Every
named route has a checked realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AdamsEtAl2006

open PhysicsLogic.Logic

structure SemanticContext (T : AdamsTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : AdamsTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .controlledScalarEFTSetup =>
      context.framework.ControlledScalarEFTSetup
  | .controlledBackgroundLocalData =>
      context.framework.ControlledBackgroundLocalData
  | .controlledNontrivialBackground =>
      context.framework.ControlledBackgroundSetup
  | .leadingCoefficientHasWrongSign =>
      context.framework.coefficientNegativeAt
        context.framework.leadingDerivativeCoefficient
          context.framework.controlledEFTRegime
  | .superluminalBackgroundCalculation =>
      context.framework.SuperluminalBackgroundCalculation
  | .fluctuationEquationCalculated =>
      context.framework.fluctuationEquationCalculatedAt
        context.framework.controlledBackground
          context.framework.leadingDerivativeCoefficient
            context.framework.scalarEFT
              context.framework.controlledEFTRegime
  | .backgroundFluctuationsAreSuperluminal =>
      context.framework.wrongSignMakesFluctuationsSuperluminalAt
        context.framework.controlledBackground
          context.framework.leadingDerivativeCoefficient
            context.framework.scalarEFT
              context.framework.controlledEFTRegime
  | .causalityDiagnosisCalculation =>
      context.framework.CausalityDiagnosisCalculation
  | .LorentzInvariantCausalityFails =>
      context.framework.noLorentzInvariantCausalOrderingAt
        context.framework.controlledBackground context.framework.scalarEFT
          context.framework.controlledEFTRegime
  | .localEvolutionIsObstructed =>
      context.framework.localHamiltonianEvolutionObstructedAt
        context.framework.controlledBackground context.framework.scalarEFT
          context.framework.controlledEFTRegime
  | .completeInfraredPathology =>
      context.framework.EstablishedInfraredPathology
  | .regulatedForwardAmplitudeSetup =>
      context.framework.RegulatedForwardAmplitudeSetup
  | .analyticDispersionCalculation =>
      context.framework.AnalyticDispersionCalculation
  | .opticalTheoremCalculation =>
      context.framework.OpticalTheoremCalculation
  | .positiveWeightedIntegralCalculation =>
      context.framework.PositiveWeightedIntegralCalculation
  | .weightedIntegralIsStrictlyPositive =>
      context.framework.weightedCrossSectionIntegralPositiveAt
        context.framework.regulatedSpectralData
          context.framework.forwardChannel
            context.framework.regulatedDispersiveRegime
  | .sumRuleSignCalculation =>
      context.framework.SumRuleSignCalculation
  | .forwardCoefficientIsStrictlyPositive =>
      context.framework.EstablishedForwardCoefficientPositivity
  | .standardCompletionSuppliesDispersiveInputs =>
      context.framework.StandardCompletionPositivityPrinciple
  | .wrongSignRegimeTransport =>
      context.framework.WrongSignRegimeTransport
  | .wrongSignPersistsInRegulatedRegime =>
      context.framework.coefficientNegativeAt
        context.framework.leadingDerivativeCoefficient
          context.framework.regulatedDispersiveRegime
  | .standardCompletionDispersiveCalculation =>
      context.framework.StandardCompletionDispersiveCalculation
  | .wrongSignExcludesPositiveSign =>
      context.framework.WrongSignExcludesPositiveSign
  | .uvCompletionObstructionCalculation =>
      context.framework.UVCompletionObstructionCalculation
  | .wrongSignObstructsStandardCompletion =>
      context.framework.standardCompletionObstructedAt
        context.framework.scalarEFT
          context.framework.leadingDerivativeCoefficient
            context.framework.forwardChannel
              context.framework.regulatedDispersiveRegime
  | .infraredCompletionAlternativesCalculation =>
      context.framework.InfraredCompletionAlternativesCalculation
  | .infraredModificationOrNonlocalityIsRequired =>
      context.framework.infraredModificationOrMacroscopicNonlocalityRequiredAt
        context.framework.scalarEFT context.framework.controlledEFTRegime
  | .applicationsAndScope =>
      context.framework.ApplicationsAndScopeCalculation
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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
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
    (context : SemanticContext T)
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
        atomClaim context conclusion atom formulaLookup (derive premises))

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
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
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

theorem background_superluminality_route_is_semantically_realized
    (context : SemanticContext T)
    (scalar : context.framework.ControlledScalarEFTSetup)
    (localData : context.framework.ControlledBackgroundLocalData)
    (wrongSign :
      context.framework.coefficientNegativeAt
        context.framework.leadingDerivativeCoefficient
          context.framework.controlledEFTRegime)
    (backgroundCalculation :
      context.framework.SuperluminalBackgroundCalculation)
    (diagnosis : context.framework.CausalityDiagnosisCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .backgroundSuperluminality := by
  apply certifyIndependentRoute context .backgroundSuperluminality
    infraredRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateScalarSetup, .stateBackgroundLocalData,
        .deriveControlledBackground, .assumeWrongSign,
        .supplySuperluminalBackgroundCalculation,
        .deriveFluctuationEquation, .deriveSuperluminality,
        .supplyCausalityDiagnosis, .diagnoseCausalityFailure,
        .diagnoseLocalEvolutionObstruction, .assembleInfraredPathology]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScalarSetup
        .scalarSetup .controlledScalarEFTSetup (by decide) (by rfl) scalar
    · exact certifyPremiseFreeAtomStep context .stateBackgroundLocalData
        .backgroundLocalData .controlledBackgroundLocalData
          (by decide) (by rfl) localData
    · exact certifyPremiseAwareStep context .deriveControlledBackground
        [.scalarSetup, .backgroundLocalData]
          .backgroundSetup .controlledNontrivialBackground
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.scalar_setup_and_background_local_data_yield_controlled_background_setup
                  (atomOfPremise context premises .scalarSetup
                    .controlledScalarEFTSetup (by simp) (by rfl))
                  (atomOfPremise context premises .backgroundLocalData
                    .controlledBackgroundLocalData (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .assumeWrongSign
        .wrongSign .leadingCoefficientHasWrongSign
          (by decide) (by rfl) wrongSign
    · exact certifyPremiseFreeAtomStep context
        .supplySuperluminalBackgroundCalculation .backgroundCalculation
          .superluminalBackgroundCalculation
            (by decide) (by rfl) backgroundCalculation
    · exact certifyPremiseAwareStep context .deriveFluctuationEquation
        [.backgroundSetup, .wrongSign, .backgroundCalculation]
          .fluctuationEquation .fluctuationEquationCalculated
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.background_setup_wrong_sign_and_calculation_yield_fluctuation_equation
                  (atomOfPremise context premises .backgroundSetup
                    .controlledNontrivialBackground (by simp) (by rfl))
                  (atomOfPremise context premises .wrongSign
                    .leadingCoefficientHasWrongSign (by simp) (by rfl))
                  (atomOfPremise context premises .backgroundCalculation
                    .superluminalBackgroundCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveSuperluminality
        [.backgroundSetup, .wrongSign, .backgroundCalculation]
          .superluminality .backgroundFluctuationsAreSuperluminal
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.background_setup_wrong_sign_and_calculation_yield_superluminality
                  (atomOfPremise context premises .backgroundSetup
                    .controlledNontrivialBackground (by simp) (by rfl))
                  (atomOfPremise context premises .wrongSign
                    .leadingCoefficientHasWrongSign (by simp) (by rfl))
                  (atomOfPremise context premises .backgroundCalculation
                    .superluminalBackgroundCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyCausalityDiagnosis
        .causalityDiagnosis .causalityDiagnosisCalculation
          (by decide) (by rfl) diagnosis
    · exact certifyPremiseAwareStep context .diagnoseCausalityFailure
        [.superluminality, .causalityDiagnosis]
          .causalityFailure .LorentzInvariantCausalityFails
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.superluminality_and_diagnosis_yield_causality_failure
                  (atomOfPremise context premises .superluminality
                    .backgroundFluctuationsAreSuperluminal
                      (by simp) (by rfl))
                  (atomOfPremise context premises .causalityDiagnosis
                    .causalityDiagnosisCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .diagnoseLocalEvolutionObstruction
          [.superluminality, .causalityDiagnosis]
            .localEvolutionObstruction .localEvolutionIsObstructed
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.superluminality_and_diagnosis_yield_local_evolution_obstruction
                    (atomOfPremise context premises .superluminality
                      .backgroundFluctuationsAreSuperluminal
                        (by simp) (by rfl))
                    (atomOfPremise context premises .causalityDiagnosis
                      .causalityDiagnosisCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .assembleInfraredPathology
        [.backgroundSetup, .wrongSign, .fluctuationEquation,
          .superluminality, .causalityFailure, .localEvolutionObstruction]
          .infraredPathology .completeInfraredPathology
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.selected_background_outputs_establish_infrared_pathology
                  (atomOfPremise context premises .backgroundSetup
                    .controlledNontrivialBackground (by simp) (by rfl))
                  (atomOfPremise context premises .wrongSign
                    .leadingCoefficientHasWrongSign (by simp) (by rfl))
                  (atomOfPremise context premises .fluctuationEquation
                    .fluctuationEquationCalculated (by simp) (by rfl))
                  (atomOfPremise context premises .superluminality
                    .backgroundFluctuationsAreSuperluminal
                      (by simp) (by rfl))
                  (atomOfPremise context premises .causalityFailure
                    .LorentzInvariantCausalityFails (by simp) (by rfl))
                  (atomOfPremise context premises .localEvolutionObstruction
                    .localEvolutionIsObstructed (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem forward_amplitude_positivity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RegulatedForwardAmplitudeSetup)
    (dispersion : context.framework.AnalyticDispersionCalculation)
    (optical : context.framework.OpticalTheoremCalculation)
    (integral : context.framework.PositiveWeightedIntegralCalculation)
    (sign : context.framework.SumRuleSignCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .forwardAmplitudePositivity := by
  apply certifyIndependentRoute context .forwardAmplitudePositivity
    positivityRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateForwardSetup, .performDispersionCalculation,
        .supplyOpticalTheoremCalculation,
        .supplyPositiveIntegralCalculation, .derivePositiveIntegral,
        .supplySumRuleSignCalculation, .deriveCoefficientPositivity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateForwardSetup
        .forwardSetup .regulatedForwardAmplitudeSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .performDispersionCalculation .dispersionCalculation
          .analyticDispersionCalculation (by decide) (by rfl) dispersion
    · exact certifyPremiseFreeAtomStep context
        .supplyOpticalTheoremCalculation .opticalCalculation
          .opticalTheoremCalculation (by decide) (by rfl) optical
    · exact certifyPremiseFreeAtomStep context
        .supplyPositiveIntegralCalculation .positiveIntegralCalculation
          .positiveWeightedIntegralCalculation
            (by decide) (by rfl) integral
    · exact certifyPremiseAwareStep context .derivePositiveIntegral
        [.forwardSetup, .opticalCalculation, .positiveIntegralCalculation]
          .positiveIntegral .weightedIntegralIsStrictlyPositive
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.regulated_setup_optical_and_integral_calculations_yield_positive_integral
                  (atomOfPremise context premises .forwardSetup
                    .regulatedForwardAmplitudeSetup (by simp) (by rfl))
                  (atomOfPremise context premises .opticalCalculation
                    .opticalTheoremCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .positiveIntegralCalculation
                    .positiveWeightedIntegralCalculation
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplySumRuleSignCalculation .signCalculation
          .sumRuleSignCalculation (by decide) (by rfl) sign
    · exact certifyPremiseAwareStep context .deriveCoefficientPositivity
        [.forwardSetup, .dispersionCalculation, .opticalCalculation,
          .positiveIntegral, .signCalculation]
          .coefficientPositivity .forwardCoefficientIsStrictlyPositive
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.regulated_dispersion_optical_positive_integral_and_sign_force_positivity
                  (atomOfPremise context premises .forwardSetup
                    .regulatedForwardAmplitudeSetup (by simp) (by rfl))
                  (atomOfPremise context premises .dispersionCalculation
                    .analyticDispersionCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .opticalCalculation
                    .opticalTheoremCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .positiveIntegral
                    .weightedIntegralIsStrictlyPositive
                      (by simp) (by rfl))
                  (atomOfPremise context premises .signCalculation
                    .sumRuleSignCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem uv_completion_obstruction_route_is_semantically_realized
    (context : SemanticContext T)
    (infraredCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .backgroundSuperluminality)
    (completionPrinciple :
      context.framework.StandardCompletionPositivityPrinciple)
    (wrongSignTransport :
      context.framework.WrongSignRegimeTransport)
    (completionCalculation :
      context.framework.StandardCompletionDispersiveCalculation)
    (signConflict : context.framework.WrongSignExcludesPositiveSign)
    (obstructionCalculation :
      context.framework.UVCompletionObstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uvCompletionObstruction := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds obstructionRoute) := by
    rw [show routedArgument.routeDependencyIds obstructionRoute =
      [.backgroundSuperluminality] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact infraredCertificate
  apply certifyRoute context .uvCompletionObstruction
    obstructionRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateCompletionPrinciple, .supplyWrongSignRegimeTransport,
        .deriveRegulatedWrongSign, .supplyCompletionDispersiveCalculation,
        .supplySignConflict, .supplyObstructionCalculation,
        .deriveCompletionObstruction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCompletionPrinciple
        .completionPrinciple .standardCompletionSuppliesDispersiveInputs
          (by decide) (by rfl) completionPrinciple
    · exact certifyPremiseFreeAtomStep context
        .supplyWrongSignRegimeTransport .wrongSignTransport
          .wrongSignRegimeTransport (by decide) (by rfl) wrongSignTransport
    · exact certifyPremiseAwareStep context .deriveRegulatedWrongSign
        [.wrongSign, .wrongSignTransport]
          .regulatedWrongSign .wrongSignPersistsInRegulatedRegime
            (by decide) (by rfl) fun premises =>
              (atomOfPremise context premises .wrongSignTransport
                .wrongSignRegimeTransport (by simp) (by rfl))
                  (atomOfPremise context premises .wrongSign
                    .leadingCoefficientHasWrongSign (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyCompletionDispersiveCalculation .completionCalculation
          .standardCompletionDispersiveCalculation
            (by decide) (by rfl) completionCalculation
    · exact certifyPremiseFreeAtomStep context .supplySignConflict
        .signConflict .wrongSignExcludesPositiveSign
          (by decide) (by rfl) signConflict
    · exact certifyPremiseFreeAtomStep context .supplyObstructionCalculation
        .obstructionCalculation .uvCompletionObstructionCalculation
          (by decide) (by rfl) obstructionCalculation
    · exact certifyPremiseAwareStep context .deriveCompletionObstruction
        [.regulatedWrongSign, .completionPrinciple,
          .completionCalculation, .signConflict, .obstructionCalculation]
          .completionObstruction .wrongSignObstructsStandardCompletion
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.wrong_sign_obstructs_standard_analytic_uv_completion
                  (atomOfPremise context premises .regulatedWrongSign
                    .wrongSignPersistsInRegulatedRegime (by simp) (by rfl))
                  (atomOfPremise context premises .completionPrinciple
                    .standardCompletionSuppliesDispersiveInputs
                      (by simp) (by rfl))
                  (atomOfPremise context premises .completionCalculation
                    .standardCompletionDispersiveCalculation
                      (by simp) (by rfl))
                  (atomOfPremise context premises .signConflict
                    .wrongSignExcludesPositiveSign (by simp) (by rfl))
                  (atomOfPremise context premises .obstructionCalculation
                    .uvCompletionObstructionCalculation
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem applications_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (infraredCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .backgroundSuperluminality)
    (positivityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .forwardAmplitudePositivity)
    (obstructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uvCompletionObstruction)
    (alternatives : context.framework.InfraredCompletionAlternativesCalculation)
    (applications : context.framework.ApplicationsAndScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .applicationsAndScope := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    rw [show routedArgument.routeDependencyIds scopeRoute =
      [.backgroundSuperluminality, .forwardAmplitudePositivity,
        .uvCompletionObstruction] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact infraredCertificate
    · exact positivityCertificate
    · exact obstructionCertificate
  apply certifyRoute context .applicationsAndScope scopeRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.supplyInfraredAlternativesCalculation, .deriveInfraredAlternatives,
        .assessApplicationsAndScope, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyInfraredAlternativesCalculation .alternativesCalculation
          .infraredCompletionAlternativesCalculation
            (by decide) (by rfl) alternatives
    · exact certifyPremiseAwareStep context .deriveInfraredAlternatives
        [.infraredPathology, .completionObstruction,
          .alternativesCalculation]
          .infraredAlternatives .infraredModificationOrNonlocalityIsRequired
            (by decide) (by rfl) fun premises =>
              (atomOfPremise context premises .alternativesCalculation
                .infraredCompletionAlternativesCalculation
                  (by simp) (by rfl))
                (atomOfPremise context premises .infraredPathology
                  .completeInfraredPathology (by simp) (by rfl))
                (atomOfPremise context premises .completionObstruction
                  .wrongSignObstructsStandardCompletion
                    (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .assessApplicationsAndScope .applicationScope
          .applicationsAndScope (by decide) (by rfl) applications
    · exact certifyPremiseAwareStep context .assembleCompleteResult
        [.infraredPathology, .coefficientPositivity,
          .completionObstruction, .infraredAlternatives,
          .applicationScope]
          .completeResult .completeScopedResult
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.established_routes_and_scoped_outputs_yield_complete_result
                  (atomOfPremise context premises .infraredPathology
                    .completeInfraredPathology (by simp) (by rfl))
                  (atomOfPremise context premises .coefficientPositivity
                    .forwardCoefficientIsStrictlyPositive (by simp) (by rfl))
                  (atomOfPremise context premises .completionObstruction
                    .wrongSignObstructsStandardCompletion
                      (by simp) (by rfl))
                  (atomOfPremise context premises .infraredAlternatives
                    .infraredModificationOrNonlocalityIsRequired
                      (by simp) (by rfl))
                  (atomOfPremise context premises .applicationScope
                    .applicationsAndScope (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (infraredCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .backgroundSuperluminality)
    (positivityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .forwardAmplitudePositivity)
    (obstructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uvCompletionObstruction)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .applicationsAndScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | backgroundSuperluminality => exact infraredCertificate
  | forwardAmplitudePositivity => exact positivityCertificate
  | uvCompletionObstruction => exact obstructionCertificate
  | applicationsAndScope => exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.AdamsEtAl2006
