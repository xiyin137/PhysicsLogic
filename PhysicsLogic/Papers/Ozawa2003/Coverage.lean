import PhysicsLogic.Papers.Ozawa2003
import PhysicsLogic.Papers.Ozawa2003.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Ozawa 2003

Every source atom has paper-local proposition-valued semantics, and every
declared route is certified by the substantive theorems in the primary paper
module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ozawa2003

open PhysicsLogic.Logic

structure SemanticContext (T : OzawaTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : OzawaTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .uncertaintyFormulationSetup =>
      context.framework.UncertaintyFormulationSetup
  | .sequentialJointMeasurementAssessment =>
      context.framework.SequentialJointMeasurementAssessment
  | .uncertaintyFormulationDistinction =>
      context.framework.EstablishedUncertaintyFormulationDistinction
  | .generalMeasurementModelSetup =>
      context.framework.GeneralMeasurementModelSetup
  | .operationalDefinitionsCalculation =>
      context.framework.OperationalDefinitionsCalculation
  | .operationalDefinitions =>
      context.framework.EstablishedOperationalDefinitions
  | .universalCorrelationTradeoffLocalSetup =>
      context.framework.UniversalCorrelationTradeoffLocalSetup
  | .universalCorrelationTradeoffSetup =>
      context.framework.UniversalCorrelationTradeoffSetup
  | .universalCorrelationTradeoffCalculation =>
      context.framework.UniversalCorrelationTradeoffCalculation
  | .universalCorrelationTradeoffFormula =>
      context.framework.EquationFourteenUniversalCorrelationTradeoffFormulaAt
  | .universalCorrelationTradeoff =>
      context.framework.EstablishedUniversalCorrelationTradeoff
  | .generalizedTradeoffLocalSetup =>
      context.framework.GeneralizedTradeoffLocalSetup
  | .generalizedTradeoffSetup =>
      context.framework.GeneralizedTradeoffSetup
  | .generalizedTradeoffCalculation =>
      context.framework.GeneralizedTradeoffCalculation
  | .generalizedTradeoffFormula =>
      context.framework.EquationFifteenGeneralizedTradeoffFormulaAt
  | .generalizedTradeoff =>
      context.framework.EstablishedGeneralizedTradeoff
  | .independentInterventionLocalSetup =>
      context.framework.IndependentInterventionLocalSetup
  | .independentInterventionSetup =>
      context.framework.IndependentInterventionSetup
  | .independentInterventionCalculation =>
      context.framework.IndependentInterventionCalculation
  | .independentInterventionProductFormula =>
      context.framework.EquationTwoProductOnlyTradeoffFormulaAt
  | .independentInterventionProductLaw =>
      context.framework.EstablishedIndependentInterventionProductLaw
  | .baeAmplifierLocalSetup => context.framework.BAEAmplifierLocalSetup
  | .baeAmplifierSetup => context.framework.BAEAmplifierSetup
  | .baeAmplifierCalculation => context.framework.BAEAmplifierCalculation
  | .baeProductBenchmark => context.framework.EstablishedBAEProductBenchmark
  | .noiselessTransducerLocalSetup =>
      context.framework.NoiselessTransducerLocalSetup
  | .noiselessTransducerSetup => context.framework.NoiselessTransducerSetup
  | .noiselessTransducerCalculation =>
      context.framework.NoiselessTransducerCalculation
  | .dependentInterventionViolation =>
      context.framework.EstablishedDependentInterventionViolation
  | .opticalImplementationLocalSetup =>
      context.framework.OpticalImplementationLocalSetup
  | .opticalImplementationSetup =>
      context.framework.OpticalImplementationSetup
  | .opticalImplementationCalculation =>
      context.framework.OpticalImplementationCalculation
  | .opticalImplementationProposal =>
      context.framework.EstablishedOpticalImplementationProposal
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

theorem uncertainty_formulations_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UncertaintyFormulationSetup)
    (assessment : context.framework.SequentialJointMeasurementAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncertaintyFormulations := by
  apply certifyIndependentRoute context .uncertaintyFormulations
    formulationRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateFormulationSetup, .supplySequentialAssessment,
        .deriveFormulationDistinction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFormulationSetup
        .formulationSetup .uncertaintyFormulationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplySequentialAssessment
        .sequentialAssessment .sequentialJointMeasurementAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveFormulationDistinction
        [.formulationSetup, .sequentialAssessment]
          .formulationDistinction .uncertaintyFormulationDistinction
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.sequential_joint_measurement_analysis_separates_three_formulations
                  (atomOfPremise context premises .formulationSetup
                    .uncertaintyFormulationSetup (by simp) (by rfl))
                  (atomOfPremise context premises .sequentialAssessment
                    .sequentialJointMeasurementAssessment
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem operational_definitions_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GeneralMeasurementModelSetup)
    (calculation : context.framework.OperationalDefinitionsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalDefinitions := by
  apply certifyIndependentRoute context .operationalDefinitions
    definitionsRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateMeasurementSetup, .supplyDefinitionsCalculation,
        .deriveOperationalDefinitions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMeasurementSetup
        .measurementSetup .generalMeasurementModelSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyDefinitionsCalculation .definitionsCalculation
          .operationalDefinitionsCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveOperationalDefinitions
        [.measurementSetup, .definitionsCalculation]
          .operationalDefinitions .operationalDefinitions
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.system_probe_model_establishes_operational_definitions
                  (atomOfPremise context premises .measurementSetup
                    .generalMeasurementModelSetup (by simp) (by rfl))
                  (atomOfPremise context premises .definitionsCalculation
                    .operationalDefinitionsCalculation
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem universal_correlation_tradeoff_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (localSetup : context.framework.UniversalCorrelationTradeoffLocalSetup)
    (calculation :
      context.framework.UniversalCorrelationTradeoffCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .universalCorrelationTradeoff := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds universalRoute) := by
    rw [show routedArgument.routeDependencyIds universalRoute =
      [.operationalDefinitions] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact definitionsCertificate
  apply certifyRoute context .universalCorrelationTradeoff
    universalRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateUniversalLocalSetup, .deriveUniversalSetup,
        .supplyUniversalCalculation, .retainUniversalFormula,
        .deriveUniversalTradeoff]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateUniversalLocalSetup
        .universalLocalSetup .universalCorrelationTradeoffLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveUniversalSetup
        [.operationalDefinitions, .universalLocalSetup]
          .universalSetup .universalCorrelationTradeoffSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.operational_definitions_and_universal_local_setup_yield_universal_setup
                  (atomOfPremise context premises .operationalDefinitions
                    .operationalDefinitions (by simp) (by rfl))
                  (atomOfPremise context premises .universalLocalSetup
                    .universalCorrelationTradeoffLocalSetup
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyUniversalCalculation
        .universalCalculation .universalCorrelationTradeoffCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .retainUniversalFormula
        [.universalSetup, .universalCalculation]
          .universalFormula .universalCorrelationTradeoffFormula
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.universal_correlation_tradeoff_calculation_retains_equation_fourteen
                  (atomOfPremise context premises .universalSetup
                    .universalCorrelationTradeoffSetup
                      (by simp) (by rfl))
                  (atomOfPremise context premises .universalCalculation
                    .universalCorrelationTradeoffCalculation
                      (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveUniversalTradeoff
        [.universalSetup, .universalCalculation]
          .universalTradeoff .universalCorrelationTradeoff
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.commutator_identity_establishes_universal_correlation_tradeoff
                  (atomOfPremise context premises .universalSetup
                    .universalCorrelationTradeoffSetup
                      (by simp) (by rfl))
                  (atomOfPremise context premises .universalCalculation
                    .universalCorrelationTradeoffCalculation
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem generalized_tradeoff_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (localSetup : context.framework.GeneralizedTradeoffLocalSetup)
    (calculation : context.framework.GeneralizedTradeoffCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedTradeoff := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalizedRoute) := by
    rw [show routedArgument.routeDependencyIds generalizedRoute =
      [.universalCorrelationTradeoff, .operationalDefinitions] by
        native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact universalCertificate
    · exact definitionsCertificate
  apply certifyRoute context .generalizedTradeoff generalizedRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateGeneralizedLocalSetup, .deriveGeneralizedSetup,
        .supplyGeneralizedCalculation, .retainGeneralizedFormula,
        .deriveGeneralizedTradeoff]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateGeneralizedLocalSetup .generalizedLocalSetup
          .generalizedTradeoffLocalSetup (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveGeneralizedSetup
        [.universalTradeoff, .generalizedLocalSetup]
          .generalizedSetup .generalizedTradeoffSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.universal_tradeoff_and_generalized_local_setup_yield_generalized_setup
                  (atomOfPremise context premises .universalTradeoff
                    .universalCorrelationTradeoff (by simp) (by rfl))
                  (atomOfPremise context premises .generalizedLocalSetup
                    .generalizedTradeoffLocalSetup
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyGeneralizedCalculation .generalizedCalculation
          .generalizedTradeoffCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .retainGeneralizedFormula
        [.generalizedSetup, .generalizedCalculation]
          .generalizedFormula .generalizedTradeoffFormula
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.generalized_tradeoff_calculation_retains_equation_fifteen
                  (atomOfPremise context premises .generalizedSetup
                    .generalizedTradeoffSetup (by simp) (by rfl))
                  (atomOfPremise context premises .generalizedCalculation
                    .generalizedTradeoffCalculation
                      (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveGeneralizedTradeoff
        [.generalizedSetup, .generalizedCalculation]
          .generalizedTradeoff .generalizedTradeoff
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.cross_term_bounds_establish_generalized_tradeoff
                  (atomOfPremise context premises .generalizedSetup
                    .generalizedTradeoffSetup (by simp) (by rfl))
                  (atomOfPremise context premises .generalizedCalculation
                    .generalizedTradeoffCalculation
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem independent_intervention_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (localSetup : context.framework.IndependentInterventionLocalSetup)
    (calculation : context.framework.IndependentInterventionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .independentIntervention := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds independentRoute) := by
    rw [show routedArgument.routeDependencyIds independentRoute =
      [.universalCorrelationTradeoff, .operationalDefinitions] by
        native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact universalCertificate
    · exact definitionsCertificate
  apply certifyRoute context .independentIntervention
    independentRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateIndependentLocalSetup, .deriveIndependentSetup,
        .supplyIndependentCalculation, .retainIndependentProductFormula,
        .deriveIndependentProductLaw]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateIndependentLocalSetup .independentLocalSetup
          .independentInterventionLocalSetup
            (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveIndependentSetup
        [.universalTradeoff, .independentLocalSetup]
          .independentSetup .independentInterventionSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.universal_tradeoff_and_independent_local_setup_yield_independent_setup
                  (atomOfPremise context premises .universalTradeoff
                    .universalCorrelationTradeoff (by simp) (by rfl))
                  (atomOfPremise context premises .independentLocalSetup
                    .independentInterventionLocalSetup
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyIndependentCalculation .independentCalculation
          .independentInterventionCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context
        .retainIndependentProductFormula
          [.independentSetup, .independentCalculation]
            .independentProductFormula .independentInterventionProductFormula
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.independent_intervention_calculation_retains_equation_two
                    (atomOfPremise context premises .independentSetup
                      .independentInterventionSetup
                        (by simp) (by rfl))
                    (atomOfPremise context premises
                      .independentCalculation
                        .independentInterventionCalculation
                          (by simp) (by rfl))
    · exact certifyPremiseAwareStep context
        .deriveIndependentProductLaw
          [.independentSetup, .independentCalculation]
            .independentProductLaw .independentInterventionProductLaw
              (by decide) (by rfl) fun premises =>
                context.framework
                  |>.independent_intervention_recovers_product_only_law
                    (atomOfPremise context premises .independentSetup
                      .independentInterventionSetup
                        (by simp) (by rfl))
                    (atomOfPremise context premises
                      .independentCalculation
                        .independentInterventionCalculation
                          (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem bae_benchmark_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (independentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentIntervention)
    (localSetup : context.framework.BAEAmplifierLocalSetup)
    (calculation : context.framework.BAEAmplifierCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .baeBenchmark := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds baeRoute) := by
    rw [show routedArgument.routeDependencyIds baeRoute =
      [.independentIntervention, .universalCorrelationTradeoff,
        .operationalDefinitions] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact independentCertificate
    · exact universalCertificate
    · exact definitionsCertificate
  apply certifyRoute context .baeBenchmark baeRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateBaeLocalSetup, .deriveBaeSetup,
        .supplyBaeCalculation, .deriveBaeBenchmark]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateBaeLocalSetup
        .baeLocalSetup .baeAmplifierLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveBaeSetup
        [.independentProductLaw, .baeLocalSetup]
          .baeSetup .baeAmplifierSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.independent_product_law_and_bae_local_setup_yield_bae_setup
                  (atomOfPremise context premises .independentProductLaw
                    .independentInterventionProductLaw
                      (by simp) (by rfl))
                  (atomOfPremise context premises .baeLocalSetup
                    .baeAmplifierLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyBaeCalculation
        .baeCalculation .baeAmplifierCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveBaeBenchmark
        [.baeSetup, .baeCalculation] .baeBenchmark .baeProductBenchmark
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.bae_amplifier_attains_independent_intervention_product_bound
                (atomOfPremise context premises .baeSetup
                  .baeAmplifierSetup (by simp) (by rfl))
                (atomOfPremise context premises .baeCalculation
                  .baeAmplifierCalculation (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem dependent_transducer_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedTradeoff)
    (localSetup : context.framework.NoiselessTransducerLocalSetup)
    (calculation : context.framework.NoiselessTransducerCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dependentTransducer := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transducerRoute) := by
    rw [show routedArgument.routeDependencyIds transducerRoute =
      [.generalizedTradeoff, .universalCorrelationTradeoff,
        .operationalDefinitions] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact generalizedCertificate
    · exact universalCertificate
    · exact definitionsCertificate
  apply certifyRoute context .dependentTransducer transducerRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateTransducerLocalSetup, .deriveTransducerSetup,
        .supplyTransducerCalculation, .deriveDependentViolation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateTransducerLocalSetup .transducerLocalSetup
          .noiselessTransducerLocalSetup (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveTransducerSetup
        [.generalizedTradeoff, .transducerLocalSetup]
          .transducerSetup .noiselessTransducerSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.generalized_tradeoff_and_transducer_local_setup_yield_transducer_setup
                  (atomOfPremise context premises .generalizedTradeoff
                    .generalizedTradeoff (by simp) (by rfl))
                  (atomOfPremise context premises .transducerLocalSetup
                    .noiselessTransducerLocalSetup
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyTransducerCalculation .transducerCalculation
          .noiselessTransducerCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveDependentViolation
        [.transducerSetup, .transducerCalculation]
          .dependentViolation .dependentInterventionViolation
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.dependent_transducer_violates_product_law_not_generalized_tradeoff
                  (atomOfPremise context premises .transducerSetup
                    .noiselessTransducerSetup (by simp) (by rfl))
                  (atomOfPremise context premises .transducerCalculation
                    .noiselessTransducerCalculation
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem optical_implementation_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedTradeoff)
    (transducerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dependentTransducer)
    (localSetup : context.framework.OpticalImplementationLocalSetup)
    (calculation : context.framework.OpticalImplementationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .opticalImplementation := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds opticalRoute) := by
    rw [show routedArgument.routeDependencyIds opticalRoute =
      [.dependentTransducer, .generalizedTradeoff,
        .universalCorrelationTradeoff, .operationalDefinitions] by
          native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact transducerCertificate
    · exact generalizedCertificate
    · exact universalCertificate
    · exact definitionsCertificate
  apply certifyRoute context .opticalImplementation opticalRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateOpticalLocalSetup, .deriveOpticalSetup,
        .supplyOpticalCalculation, .deriveOpticalProposal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateOpticalLocalSetup .opticalLocalSetup
          .opticalImplementationLocalSetup (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveOpticalSetup
        [.dependentViolation, .opticalLocalSetup]
          .opticalSetup .opticalImplementationSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.dependent_violation_and_optical_local_setup_yield_optical_setup
                  (atomOfPremise context premises .dependentViolation
                    .dependentInterventionViolation
                      (by simp) (by rfl))
                  (atomOfPremise context premises .opticalLocalSetup
                    .opticalImplementationLocalSetup
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyOpticalCalculation
        .opticalCalculation .opticalImplementationCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveOpticalProposal
        [.opticalSetup, .opticalCalculation]
          .opticalProposal .opticalImplementationProposal
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.optical_sequence_establishes_implementation_proposal
                  (atomOfPremise context premises .opticalSetup
                    .opticalImplementationSetup (by simp) (by rfl))
                  (atomOfPremise context premises .opticalCalculation
                    .opticalImplementationCalculation
                      (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (formulationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uncertaintyFormulations)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (independentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentIntervention)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedTradeoff)
    (baeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baeBenchmark)
    (transducerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dependentTransducer)
    (opticalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .opticalImplementation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    rw [show routedArgument.routeDependencyIds completeRoute =
      [.uncertaintyFormulations, .operationalDefinitions,
        .universalCorrelationTradeoff, .independentIntervention,
        .generalizedTradeoff, .baeBenchmark, .dependentTransducer,
        .opticalImplementation] by native_decide]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact formulationCertificate
    · exact definitionsCertificate
    · exact universalCertificate
    · exact independentCertificate
    · exact generalizedCertificate
    · exact baeCertificate
    · exact transducerCertificate
    · exact opticalCertificate
  apply certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .combineCompleteResult
      [.formulationDistinction, .operationalDefinitions,
        .universalTradeoff, .independentProductLaw, .generalizedTradeoff,
        .baeBenchmark, .dependentViolation, .opticalProposal]
      .completeResult .completeScopedResult
        (by decide) (by rfl) fun premises =>
          context.framework.complete_paper_logic
            (atomOfPremise context premises .formulationDistinction
              .uncertaintyFormulationDistinction (by simp) (by rfl))
            (atomOfPremise context premises .operationalDefinitions
              .operationalDefinitions (by simp) (by rfl))
            (atomOfPremise context premises .universalTradeoff
              .universalCorrelationTradeoff (by simp) (by rfl))
            (atomOfPremise context premises .independentProductLaw
              .independentInterventionProductLaw (by simp) (by rfl))
            (atomOfPremise context premises .generalizedTradeoff
              .generalizedTradeoff (by simp) (by rfl))
            (atomOfPremise context premises .baeBenchmark
              .baeProductBenchmark (by simp) (by rfl))
            (atomOfPremise context premises .dependentViolation
              .dependentInterventionViolation (by simp) (by rfl))
            (atomOfPremise context premises .opticalProposal
              .opticalImplementationProposal (by simp) (by rfl))
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (formulation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uncertaintyFormulations)
    (definitions :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (generalized :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedTradeoff)
    (independent :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentIntervention)
    (bae :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baeBenchmark)
    (transducer :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dependentTransducer)
    (optical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .opticalImplementation)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeAssessment) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.Ozawa2003
