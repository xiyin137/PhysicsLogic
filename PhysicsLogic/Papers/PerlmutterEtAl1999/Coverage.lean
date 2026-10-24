import PhysicsLogic.Papers.PerlmutterEtAl1999
import PhysicsLogic.Papers.PerlmutterEtAl1999.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Perlmutter et al. 1999

Every source-map atom is interpreted by paper-local supernova-cosmology
semantics. Every named route has a checked semantic certificate, and dependent
routes consume the certified outputs of their declared predecessors.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PerlmutterEtAl1999

open PhysicsLogic.Logic

structure SemanticContext (T : PerlmutterTypes) where
  framework : SupernovaCosmologyFramework T

namespace SemanticContext

variable {T : PerlmutterTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .observationalSampleSetup => context.framework.ObservationalSampleSetup
  | .standardizationCalculation => context.framework.StandardizationCalculation
  | .establishedStandardizedMagnitudeData =>
      context.framework.EstablishedStandardizedMagnitudeData
  | .fitModelSetup => context.framework.FitModelSetup
  | .simultaneousFitSetup => context.framework.SimultaneousFitSetup
  | .printedMagnitudeRelations => context.framework.PrintedMagnitudeRelations
  | .printedNuisanceMarginalizationFormulae =>
      context.framework.AllPrintedPrimaryFitNuisanceMarginalizationFormulae
  | .fitProgressionCalculation => context.framework.FitProgressionCalculation
  | .primaryPosteriorCalculation => context.framework.PrimaryPosteriorCalculation
  | .cosmologicalInterpretationCalculation =>
      context.framework.CosmologicalInterpretationCalculation
  | .establishedPrimaryCosmologicalFit =>
      context.framework.EstablishedPrimaryCosmologicalFit
  | .systematicAssessmentCalculation =>
      context.framework.SystematicAssessmentCalculation
  | .establishedSystematicAssessment =>
      context.framework.EstablishedSystematicAssessment
  | .consequenceAndComparisonCalculation =>
      context.framework.ConsequenceAndComparisonCalculation
  | .establishedConsequencesAndComparison =>
      context.framework.EstablishedConsequencesAndComparison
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

theorem observational_samples_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ObservationalSampleSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalSamples := by
  have setupClaim :=
    atomClaim context .observationalSample .observationalSampleSetup
      (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom observationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.constructObservationalSamples]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .constructObservationalSamples
      .observationalSample (by decide) setupClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .observationalSamples observationalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem standardized_magnitude_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds standardizationRoute))
    (calculation : context.framework.StandardizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .standardizedMagnitudeData := by
  have calculationClaim :=
    atomClaim context .standardizationCalculation
      .standardizationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom standardizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateStandardization, .deriveStandardizedData]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateStandardization
        .standardizationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStandardizedData
        [.observationalSample, .standardizationCalculation]
          .standardizedData (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.observationalSample, .standardizationCalculation] premises
          .observationalSample .observationalSampleSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.observationalSample, .standardizationCalculation] premises
          .standardizationCalculation .standardizationCalculation
            (by simp) (by rfl)
      exact atomClaim context .standardizedData
        .establishedStandardizedMagnitudeData (by rfl)
        (context.framework
          |>.cross_filter_stretch_and_extinction_reductions_establish_corrected_data
            setupFromPremises calculationFromPremises)
  exact certifyRoute context .standardizedMagnitudeData standardizationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem primary_cosmological_fit_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fitRoute))
    (modelSetup : context.framework.FitModelSetup)
    (progression : context.framework.FitProgressionCalculation)
    (posteriorCalculation : context.framework.PrimaryPosteriorCalculation)
    (interpretation : context.framework.CosmologicalInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .primaryCosmologicalFit := by
  have modelSetupClaim :=
    atomClaim context .fitModelSetup .fitModelSetup (by rfl) modelSetup
  have progressionClaim :=
    atomClaim context .fitProgression .fitProgressionCalculation
      (by rfl) progression
  have posteriorClaim :=
    atomClaim context .posteriorCalculation .primaryPosteriorCalculation
      (by rfl) posteriorCalculation
  have interpretationClaim :=
    atomClaim context .interpretationCalculation
      .cosmologicalInterpretationCalculation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom fitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFitModelSetup, .stateFitSetup,
        .retainPrintedMagnitudeFormulae,
        .retainPrintedNuisanceMarginalizationFormulae,
        .calculateFitProgression, .calculatePrimaryPosterior, .interpretCosmologicalFit,
        .derivePrimaryFit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFitModelSetup
        .fitModelSetup (by decide) modelSetupClaim
    · apply certifyPremiseAwareStep context .stateFitSetup
        [.standardizedData, .fitModelSetup] .fitSetup (by decide)
      intro premises
      have dataFromPremises := atomOfPremise context
        [.standardizedData, .fitModelSetup] premises .standardizedData
          .establishedStandardizedMagnitudeData (by simp) (by rfl)
      have modelFromPremises := atomOfPremise context
        [.standardizedData, .fitModelSetup] premises .fitModelSetup
          .fitModelSetup (by simp) (by rfl)
      exact atomClaim context .fitSetup .simultaneousFitSetup
        (by rfl) ⟨dataFromPremises, modelFromPremises⟩
    · apply certifyPremiseAwareStep context .retainPrintedMagnitudeFormulae
        [.standardizedData, .fitModelSetup] .magnitudeFormulae (by decide)
      intro premises
      have dataFromPremises := atomOfPremise context
        [.standardizedData, .fitModelSetup] premises .standardizedData
          .establishedStandardizedMagnitudeData (by simp) (by rfl)
      have modelFromPremises := atomOfPremise context
        [.standardizedData, .fitModelSetup] premises .fitModelSetup
          .fitModelSetup (by simp) (by rfl)
      exact atomClaim context .magnitudeFormulae
        .printedMagnitudeRelations (by rfl)
        (context.framework
          |>.standardized_data_and_fit_model_retain_printed_magnitude_relations
            dataFromPremises modelFromPremises)
    · apply certifyPremiseAwareStep context
        .retainPrintedNuisanceMarginalizationFormulae
        [.fitModelSetup] .nuisanceMarginalizationFormulae (by decide)
      intro premises
      have modelFromPremises := atomOfPremise context
        [.fitModelSetup] premises .fitModelSetup .fitModelSetup
          (by simp) (by rfl)
      exact atomClaim context .nuisanceMarginalizationFormulae
        .printedNuisanceMarginalizationFormulae (by rfl)
        (context.framework
          |>.fit_model_setup_retains_printed_nuisance_marginalization_formulae
            modelFromPremises)
    · exact certifyPremiseFreeStep context .calculateFitProgression
        .fitProgression (by decide) progressionClaim
    · exact certifyPremiseFreeStep context .calculatePrimaryPosterior
        .posteriorCalculation (by decide) posteriorClaim
    · exact certifyPremiseFreeStep context .interpretCosmologicalFit
        .interpretationCalculation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .derivePrimaryFit
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation]
          .primaryFit (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation] premises
          .fitSetup .simultaneousFitSetup (by simp) (by rfl)
      have formulaeFromPremises := atomOfPremise context
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation] premises
          .magnitudeFormulae .printedMagnitudeRelations (by simp) (by rfl)
      have marginalizationFromPremises := atomOfPremise context
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation] premises
          .nuisanceMarginalizationFormulae
            .printedNuisanceMarginalizationFormulae (by simp) (by rfl)
      have progressionFromPremises := atomOfPremise context
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation] premises
          .fitProgression .fitProgressionCalculation (by simp) (by rfl)
      have posteriorFromPremises := atomOfPremise context
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation] premises
          .posteriorCalculation .primaryPosteriorCalculation (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.fitSetup, .magnitudeFormulae, .nuisanceMarginalizationFormulae,
          .fitProgression, .posteriorCalculation, .interpretationCalculation] premises
          .interpretationCalculation .cosmologicalInterpretationCalculation
            (by simp) (by rfl)
      exact atomClaim context .primaryFit
        .establishedPrimaryCosmologicalFit (by rfl)
        (context.framework
          |>.fit_progression_and_scoped_interpretation_establish_primary_result
            setupFromPremises formulaeFromPremises
              marginalizationFromPremises progressionFromPremises
                posteriorFromPremises interpretationFromPremises)
  exact certifyRoute context .primaryCosmologicalFit fitRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem systematic_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds systematicRoute))
    (calculation : context.framework.SystematicAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .systematicAssessment := by
  have calculationClaim :=
    atomClaim context .systematicCalculation
      .systematicAssessmentCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom systematicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateSystematicAssessment, .deriveSystematicAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateSystematicAssessment
        .systematicCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSystematicAssessment
        [.primaryFit, .systematicCalculation]
          .systematicAssessment (by decide)
      intro premises
      have fitFromPremises := atomOfPremise context
        [.primaryFit, .systematicCalculation] premises .primaryFit
          .establishedPrimaryCosmologicalFit (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.primaryFit, .systematicCalculation] premises
          .systematicCalculation .systematicAssessmentCalculation
            (by simp) (by rfl)
      exact atomClaim context .systematicAssessment
        .establishedSystematicAssessment (by rfl)
        (context.framework
          |>.identified_error_budget_preserves_result_with_loopholes_visible
            fitFromPremises calculationFromPremises)
  exact certifyRoute context .systematicAssessment systematicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem consequences_and_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds consequenceRoute))
    (calculation : context.framework.ConsequenceAndComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .consequencesAndComparison := by
  have calculationClaim :=
    atomClaim context .consequenceCalculation
      .consequenceAndComparisonCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom consequenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateConsequencesAndComparison, .deriveConsequencesAndComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateConsequencesAndComparison .consequenceCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveConsequencesAndComparison
        [.primaryFit, .consequenceCalculation]
          .consequencesAndComparison (by decide)
      intro premises
      have fitFromPremises := atomOfPremise context
        [.primaryFit, .consequenceCalculation] premises .primaryFit
          .establishedPrimaryCosmologicalFit (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.primaryFit, .consequenceCalculation] premises
          .consequenceCalculation .consequenceAndComparisonCalculation
            (by simp) (by rfl)
      exact atomClaim context .consequencesAndComparison
        .establishedConsequencesAndComparison (by rfl)
        (context.framework
          |>.fit_yields_age_and_qualified_independent_comparison
            fitFromPremises calculationFromPremises)
  exact certifyRoute context .consequencesAndComparison consequenceRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.standardizedData, .primaryFit, .systematicAssessment,
        .consequencesAndComparison]
      .completeResult (by decide)
    intro premises
    have dataFromPremises := atomOfPremise context
      [.standardizedData, .primaryFit, .systematicAssessment,
        .consequencesAndComparison]
      premises .standardizedData .establishedStandardizedMagnitudeData
        (by simp) (by rfl)
    have fitFromPremises := atomOfPremise context
      [.standardizedData, .primaryFit, .systematicAssessment,
        .consequencesAndComparison]
      premises .primaryFit .establishedPrimaryCosmologicalFit
        (by simp) (by rfl)
    have systematicsFromPremises := atomOfPremise context
      [.standardizedData, .primaryFit, .systematicAssessment,
        .consequencesAndComparison]
      premises .systematicAssessment .establishedSystematicAssessment
        (by simp) (by rfl)
    have comparisonFromPremises := atomOfPremise context
      [.standardizedData, .primaryFit, .systematicAssessment,
        .consequencesAndComparison]
      premises .consequencesAndComparison
        .establishedConsequencesAndComparison (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
      (context.framework
        |>.paper_conclusions_from_distinct_standardization_fit_systematics_and_comparison_routes
          dataFromPremises fitFromPremises systematicsFromPremises
            comparisonFromPremises)
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (observationalSetup : context.framework.ObservationalSampleSetup)
    (standardizationCalculation : context.framework.StandardizationCalculation)
    (modelSetup : context.framework.FitModelSetup)
    (fitProgression : context.framework.FitProgressionCalculation)
    (posteriorCalculation : context.framework.PrimaryPosteriorCalculation)
    (interpretation : context.framework.CosmologicalInterpretationCalculation)
    (systematicCalculation : context.framework.SystematicAssessmentCalculation)
    (consequenceCalculation :
      context.framework.ConsequenceAndComparisonCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have observationalCertificate :=
    observational_samples_route_is_semantically_realized
      context observationalSetup
  have standardizationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds standardizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.observationalSamples]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact observationalCertificate
  have standardizationCertificate :=
    standardized_magnitude_route_is_semantically_realized
      context standardizationDependencies standardizationCalculation
  have fitDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.standardizedMagnitudeData, .observationalSamples]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact standardizationCertificate
    · exact observationalCertificate
  have fitCertificate :=
    primary_cosmological_fit_route_is_semantically_realized
      context fitDependencies modelSetup fitProgression posteriorCalculation interpretation
  have systematicDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds systematicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.primaryCosmologicalFit, .standardizedMagnitudeData,
        .observationalSamples]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fitCertificate
    · exact standardizationCertificate
    · exact observationalCertificate
  have systematicCertificate :=
    systematic_assessment_route_is_semantically_realized
      context systematicDependencies systematicCalculation
  have consequenceDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds consequenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.primaryCosmologicalFit, .standardizedMagnitudeData,
        .observationalSamples]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fitCertificate
    · exact standardizationCertificate
    · exact observationalCertificate
  have consequenceCertificate :=
    consequences_and_comparison_route_is_semantically_realized
      context consequenceDependencies consequenceCalculation
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.observationalSamples, .standardizedMagnitudeData,
        .primaryCosmologicalFit, .systematicAssessment,
        .consequencesAndComparison]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact observationalCertificate
    · exact standardizationCertificate
    · exact fitCertificate
    · exact systematicCertificate
    · exact consequenceCertificate
  have completeCertificate :=
    complete_paper_route_is_semantically_realized
      context completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.observationalSamples, .standardizedMagnitudeData,
      .primaryCosmologicalFit, .systematicAssessment,
      .consequencesAndComparison, .completePaper]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact observationalCertificate
  · exact standardizationCertificate
  · exact fitCertificate
  · exact systematicCertificate
  · exact consequenceCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (observationalSetup : context.framework.ObservationalSampleSetup)
    (standardizationCalculation : context.framework.StandardizationCalculation)
    (modelSetup : context.framework.FitModelSetup)
    (fitProgression : context.framework.FitProgressionCalculation)
    (posteriorCalculation : context.framework.PrimaryPosteriorCalculation)
    (interpretation : context.framework.CosmologicalInterpretationCalculation)
    (systematicCalculation : context.framework.SystematicAssessmentCalculation)
    (consequenceCalculation :
      context.framework.ConsequenceAndComparisonCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context observationalSetup
    standardizationCalculation modelSetup fitProgression posteriorCalculation interpretation
      systematicCalculation consequenceCalculation

end SemanticContext

end PhysicsLogic.Papers.PerlmutterEtAl1999
