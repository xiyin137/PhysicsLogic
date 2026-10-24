import PhysicsLogic.Papers.RiessEtAl1998
import PhysicsLogic.Papers.RiessEtAl1998.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Riess et al. 1998

Every source-map atom is interpreted by paper-local supernova-cosmology
semantics. Every named route has a checked semantic certificate, and dependent
routes consume the certified outputs of their declared predecessors.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RiessEtAl1998

open PhysicsLogic.Logic

structure SemanticContext (T : RiessTypes) where
  framework : SupernovaAccelerationFramework T

namespace SemanticContext

variable {T : RiessTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .observationalSampleSetup => context.framework.ObservationalSampleSetup
  | .distanceReductionCalculation =>
      context.framework.DistanceReductionCalculation
  | .printedLuminosityDistanceDefinitionOne =>
      context.framework.PrintedLuminosityDistanceDefinitionOne
  | .establishedDistanceData => context.framework.EstablishedDistanceData
  | .cosmologicalModelSetup => context.framework.CosmologicalModelSetup
  | .printedFRWLuminosityDistanceEquationTwo =>
      context.framework.PrintedFRWLuminosityDistanceEquationTwo
  | .printedPredictedDistanceModulusEquationThree =>
      context.framework.PrintedPredictedDistanceModulusEquationThree
  | .printedChiSquareEquationFour =>
      context.framework.PrintedChiSquareEquationFour
  | .cosmologicalFitCalculation =>
      context.framework.CosmologicalFitCalculation
  | .accelerationPosteriorCalculation =>
      context.framework.AccelerationPosteriorCalculation
  | .accelerationInterpretationBridge =>
      context.framework.AccelerationInterpretationBridge
  | .twoComponentDecelerationRelation =>
      context.framework.twoComponentDecelerationRelationAt
        context.framework.accelerationInterpretation
          context.framework.frwModelFamily
            context.framework.observationalRegime
  | .printedTwoComponentDecelerationEquation =>
      context.framework.PrintedTwoComponentDecelerationEquation
  | .establishedCosmologicalInference =>
      context.framework.EstablishedCosmologicalInference
  | .robustnessAssessmentCalculation =>
      context.framework.RobustnessAssessmentCalculation
  | .establishedRobustnessAssessment =>
      context.framework.EstablishedRobustnessAssessment
  | .consequenceCalculation => context.framework.ConsequenceCalculation
  | .establishedCosmologicalConsequences =>
      context.framework.EstablishedCosmologicalConsequences
  | .completePaperResult => context.framework.CompletePaperResult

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

theorem observational_sample_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ObservationalSampleSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalSample := by
  have stepsSound :
      argument.StepsSound context.interpretAtom observationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.constructObservationalSample]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context
      .constructObservationalSample .observationalSample
        .observationalSampleSetup (by decide) (by rfl) setup
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .observationalSample observationalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem calibrated_distances_route_is_semantically_realized
    (context : SemanticContext T)
    (observationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalSample)
    (calculation : context.framework.DistanceReductionCalculation)
    (luminosityDistanceDefinition :
      context.framework.PrintedLuminosityDistanceDefinitionOne) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibratedDistances := by
  have stepsSound :
      argument.StepsSound context.interpretAtom distanceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateDistanceData, .stateLuminosityDistanceDefinition,
        .deriveDistanceData]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateDistanceData
        .distanceCalculation .distanceReductionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .stateLuminosityDistanceDefinition .distanceDefinition
          .printedLuminosityDistanceDefinitionOne
            (by decide) (by rfl) luminosityDistanceDefinition
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDistanceData
          [.observationalSample, .distanceCalculation, .distanceDefinition]
          .distanceData (by decide) (by decide)
      intro premises
      have selectedSample :=
        atomOfPremiseIn context premises .observationalSample
          .observationalSampleSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .distanceCalculation
          .distanceReductionCalculation (by simp) (by rfl)
      have selectedDefinition :=
        atomOfPremiseIn context premises .distanceDefinition
          .printedLuminosityDistanceDefinitionOne (by simp) (by rfl)
      exact atomClaim context .distanceData .establishedDistanceData
        (by rfl)
          (context.framework
            |>.calibrated_light_curves_establish_distance_data
              selectedSample selectedCalculation selectedDefinition)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds distanceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.observationalSample]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ observationalCertificate
  exact certifyRoute context .calibratedDistances distanceRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem cosmological_inference_route_is_semantically_realized
    (context : SemanticContext T)
    (observationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalSample)
    (distanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .calibratedDistances)
    (modelSetup : context.framework.CosmologicalModelSetup)
    (fitCalculation : context.framework.CosmologicalFitCalculation)
    (posteriorCalculation : context.framework.AccelerationPosteriorCalculation)
    (frwLuminosityDistanceFormula :
      context.framework.PrintedFRWLuminosityDistanceEquationTwo)
    (predictedDistanceModulusFormula :
      context.framework.PrintedPredictedDistanceModulusEquationThree)
    (chiSquareFormula :
      context.framework.PrintedChiSquareEquationFour)
    (decelerationRelation :
      context.framework.twoComponentDecelerationRelationAt
        context.framework.accelerationInterpretation
          context.framework.frwModelFamily
            context.framework.observationalRegime)
    (printedDeceleration :
      context.framework.PrintedTwoComponentDecelerationEquation)
    (interpretation : context.framework.AccelerationInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalInference := by
  have stepsSound :
      argument.StepsSound context.interpretAtom fitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCosmologicalModelSetup,
        .statePrintedFRWLuminosityDistanceEquation,
        .statePrintedPredictedDistanceModulusEquation,
        .statePrintedChiSquareEquation, .calculateCosmologicalFit,
        .calculateAccelerationPosterior,
        .interpretAcceleration, .stateDecelerationRelation,
        .statePrintedDecelerationEquation,
        .deriveCosmologicalInference]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateCosmologicalModelSetup .modelSetup .cosmologicalModelSetup
          (by decide) (by rfl) modelSetup
    · exact certifyPremiseFreeAtomStep context
        .statePrintedFRWLuminosityDistanceEquation
          .frwDistanceFormula .printedFRWLuminosityDistanceEquationTwo
            (by decide) (by rfl) frwLuminosityDistanceFormula
    · exact certifyPremiseFreeAtomStep context
        .statePrintedPredictedDistanceModulusEquation
          .distanceModulusFormula
            .printedPredictedDistanceModulusEquationThree
              (by decide) (by rfl) predictedDistanceModulusFormula
    · exact certifyPremiseFreeAtomStep context
        .statePrintedChiSquareEquation .chiSquareFormula
          .printedChiSquareEquationFour
            (by decide) (by rfl) chiSquareFormula
    · exact certifyPremiseFreeAtomStep context .calculateCosmologicalFit
        .fitCalculation .cosmologicalFitCalculation
          (by decide) (by rfl) fitCalculation
    · exact certifyPremiseFreeAtomStep context .calculateAccelerationPosterior
        .posteriorCalculation .accelerationPosteriorCalculation
          (by decide) (by rfl) posteriorCalculation
    · exact certifyPremiseFreeAtomStep context .interpretAcceleration
        .accelerationBridge .accelerationInterpretationBridge
          (by decide) (by rfl) interpretation
    · exact certifyPremiseFreeAtomStep context .stateDecelerationRelation
        .decelerationRelation .twoComponentDecelerationRelation
          (by decide) (by rfl) decelerationRelation
    · exact certifyPremiseFreeAtomStep context
        .statePrintedDecelerationEquation .decelerationFormula
          .printedTwoComponentDecelerationEquation
            (by decide) (by rfl) printedDeceleration
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCosmologicalInference
          [.distanceData, .modelSetup, .frwDistanceFormula,
            .distanceModulusFormula, .chiSquareFormula, .fitCalculation,
            .posteriorCalculation,
            .accelerationBridge, .decelerationRelation, .decelerationFormula]
          .cosmologicalInference (by decide) (by decide)
      intro premises
      have selectedDistance :=
        atomOfPremiseIn context premises .distanceData
          .establishedDistanceData (by simp) (by rfl)
      have selectedModel :=
        atomOfPremiseIn context premises .modelSetup
          .cosmologicalModelSetup (by simp) (by rfl)
      have selectedFRWDistanceFormula :=
        atomOfPremiseIn context premises .frwDistanceFormula
          .printedFRWLuminosityDistanceEquationTwo (by simp) (by rfl)
      have selectedDistanceModulusFormula :=
        atomOfPremiseIn context premises .distanceModulusFormula
          .printedPredictedDistanceModulusEquationThree (by simp) (by rfl)
      have selectedChiSquareFormula :=
        atomOfPremiseIn context premises .chiSquareFormula
          .printedChiSquareEquationFour (by simp) (by rfl)
      have selectedFit :=
        atomOfPremiseIn context premises .fitCalculation
          .cosmologicalFitCalculation (by simp) (by rfl)
      have selectedPosterior :=
        atomOfPremiseIn context premises .posteriorCalculation
          .accelerationPosteriorCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .accelerationBridge
          .accelerationInterpretationBridge (by simp) (by rfl)
      have selectedDeceleration :=
        atomOfPremiseIn context premises .decelerationRelation
          .twoComponentDecelerationRelation (by simp) (by rfl)
      have selectedPrintedDeceleration :=
        atomOfPremiseIn context premises .decelerationFormula
          .printedTwoComponentDecelerationEquation (by simp) (by rfl)
      exact atomClaim context .cosmologicalInference
        .establishedCosmologicalInference (by rfl)
          (context.framework
            |>.scoped_likelihood_and_two_component_bridge_establish_acceleration_preference
              selectedDistance selectedModel selectedFit selectedPosterior
                selectedFRWDistanceFormula selectedDistanceModulusFormula
                  selectedChiSquareFormula selectedDeceleration
                    selectedPrintedDeceleration selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.calibratedDistances, .observationalSample]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact distanceCertificate
    · exact observationalCertificate
  exact certifyRoute context .cosmologicalInference fitRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem robustness_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (observationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalSample)
    (distanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .calibratedDistances)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cosmologicalInference)
    (calculation : context.framework.RobustnessAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .robustnessAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom robustnessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assessSystematics, .deriveRobustnessAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .assessSystematics
        .robustnessCalculation .robustnessAssessmentCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRobustnessAssessment
          [.cosmologicalInference, .robustnessCalculation]
          .robustnessAssessment (by decide) (by decide)
      intro premises
      have selectedInference :=
        atomOfPremiseIn context premises .cosmologicalInference
          .establishedCosmologicalInference (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .robustnessCalculation
          .robustnessAssessmentCalculation (by simp) (by rfl)
      exact atomClaim context .robustnessAssessment
        .establishedRobustnessAssessment (by rfl)
          (context.framework
            |>.assessed_systematics_preserve_preference_but_not_exhaustive_certainty
              selectedInference selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds robustnessRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.cosmologicalInference, .calibratedDistances, .observationalSample]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fitCertificate
    · exact distanceCertificate
    · exact observationalCertificate
  exact certifyRoute context .robustnessAssessment robustnessRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem age_and_fate_route_is_semantically_realized
    (context : SemanticContext T)
    (observationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalSample)
    (distanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .calibratedDistances)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cosmologicalInference)
    (calculation : context.framework.ConsequenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ageAndFateConsequences := by
  have stepsSound :
      argument.StepsSound context.interpretAtom consequenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateAgeAndFate, .deriveCosmologicalConsequences]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateAgeAndFate
        .consequenceCalculation .consequenceCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCosmologicalConsequences
          [.cosmologicalInference, .consequenceCalculation]
          .cosmologicalConsequences (by decide) (by decide)
      intro premises
      have selectedInference :=
        atomOfPremiseIn context premises .cosmologicalInference
          .establishedCosmologicalInference (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .consequenceCalculation
          .consequenceCalculation (by simp) (by rfl)
      exact atomClaim context .cosmologicalConsequences
        .establishedCosmologicalConsequences (by rfl)
          (context.framework
            |>.fitted_parameters_yield_separate_age_and_fate_consequences
              selectedInference selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds consequenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.cosmologicalInference, .calibratedDistances, .observationalSample]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fitCertificate
    · exact distanceCertificate
    · exact observationalCertificate
  exact certifyRoute context .ageAndFateConsequences consequenceRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (observationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalSample)
    (distanceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .calibratedDistances)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cosmologicalInference)
    (robustnessCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .robustnessAssessment)
    (consequenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ageAndFateConsequences) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompleteResult
        [.distanceData, .cosmologicalInference, .robustnessAssessment,
          .cosmologicalConsequences]
        .completeResult (by decide) (by decide)
    intro premises
    have selectedDistance :=
      atomOfPremiseIn context premises .distanceData
        .establishedDistanceData (by simp) (by rfl)
    have selectedInference :=
      atomOfPremiseIn context premises .cosmologicalInference
        .establishedCosmologicalInference (by simp) (by rfl)
    have selectedRobustness :=
      atomOfPremiseIn context premises .robustnessAssessment
        .establishedRobustnessAssessment (by simp) (by rfl)
    have selectedConsequences :=
      atomOfPremiseIn context premises .cosmologicalConsequences
        .establishedCosmologicalConsequences (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
        (context.framework
          |>.paper_conclusions_from_distinct_observation_fit_robustness_and_consequence_routes
            selectedDistance selectedInference selectedRobustness
              selectedConsequences)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.observationalSample, .calibratedDistances, .cosmologicalInference,
        .robustnessAssessment, .ageAndFateConsequences]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact observationalCertificate
    · exact distanceCertificate
    · exact fitCertificate
    · exact robustnessCertificate
    · exact consequenceCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (observationalSetup : context.framework.ObservationalSampleSetup)
    (distanceCalculation : context.framework.DistanceReductionCalculation)
    (luminosityDistanceDefinition :
      context.framework.PrintedLuminosityDistanceDefinitionOne)
    (modelSetup : context.framework.CosmologicalModelSetup)
    (fitCalculation : context.framework.CosmologicalFitCalculation)
    (posteriorCalculation : context.framework.AccelerationPosteriorCalculation)
    (frwLuminosityDistanceFormula :
      context.framework.PrintedFRWLuminosityDistanceEquationTwo)
    (predictedDistanceModulusFormula :
      context.framework.PrintedPredictedDistanceModulusEquationThree)
    (chiSquareFormula :
      context.framework.PrintedChiSquareEquationFour)
    (decelerationRelation :
      context.framework.twoComponentDecelerationRelationAt
        context.framework.accelerationInterpretation
          context.framework.frwModelFamily
            context.framework.observationalRegime)
    (printedDeceleration :
      context.framework.PrintedTwoComponentDecelerationEquation)
    (interpretation : context.framework.AccelerationInterpretationBridge)
    (robustnessCalculation :
      context.framework.RobustnessAssessmentCalculation)
    (consequenceCalculation : context.framework.ConsequenceCalculation) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have observationalCertificate :=
    observational_sample_route_is_semantically_realized
      context observationalSetup
  have distanceCertificate :=
    calibrated_distances_route_is_semantically_realized
      context observationalCertificate distanceCalculation
        luminosityDistanceDefinition
  have fitCertificate :=
    cosmological_inference_route_is_semantically_realized
      context observationalCertificate distanceCertificate modelSetup
        fitCalculation posteriorCalculation frwLuminosityDistanceFormula
          predictedDistanceModulusFormula chiSquareFormula
            decelerationRelation printedDeceleration interpretation
  have robustnessCertificate :=
    robustness_assessment_route_is_semantically_realized
      context observationalCertificate distanceCertificate fitCertificate
        robustnessCalculation
  have consequenceCertificate :=
    age_and_fate_route_is_semantically_realized
      context observationalCertificate distanceCertificate fitCertificate
        consequenceCalculation
  have completeCertificate :=
    complete_paper_route_is_semantically_realized
      context observationalCertificate distanceCertificate fitCertificate
        robustnessCertificate consequenceCertificate
  intro routeId
  cases routeId with
  | observationalSample => exact observationalCertificate
  | calibratedDistances => exact distanceCertificate
  | cosmologicalInference => exact fitCertificate
  | robustnessAssessment => exact robustnessCertificate
  | ageAndFateConsequences => exact consequenceCertificate
  | completePaper => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.RiessEtAl1998
