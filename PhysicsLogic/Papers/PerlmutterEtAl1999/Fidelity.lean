import PhysicsLogic.Papers.PerlmutterEtAl1999.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Perlmutter et al.'s 1999 Supernova Fit

Observed samples, standardization, the printed magnitude and nuisance
marginalization formulas, the selected FRW fit, systematic qualifications,
and the interpretation of a positive cosmological-constant preference are
distinct stages rather than interchangeable cosmological claims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PerlmutterEtAl1999

open PhysicsLogic.Logic

namespace Fidelity

def standardizedMagnitudeDependencySteps : List StepId :=
  [.deriveStandardizedData, .constructObservationalSamples,
    .calculateStandardization]

def fitSetupDependencySteps : List StepId :=
  [.stateFitSetup] ++ standardizedMagnitudeDependencySteps ++
    [.stateFitModelSetup]

def printedMagnitudeFormulaDependencySteps : List StepId :=
  [.retainPrintedMagnitudeFormulae] ++ standardizedMagnitudeDependencySteps ++
    [.stateFitModelSetup]

def printedNuisanceMarginalizationDependencySteps : List StepId :=
  [.retainPrintedNuisanceMarginalizationFormulae,
    .stateFitModelSetup]

def primaryCosmologicalFitDependencySteps : List StepId :=
  [.derivePrimaryFit, .stateFitSetup, .deriveStandardizedData,
    .constructObservationalSamples, .calculateStandardization,
    .stateFitModelSetup, .retainPrintedMagnitudeFormulae,
    .retainPrintedNuisanceMarginalizationFormulae,
    .calculateFitProgression, .calculatePrimaryPosterior, .interpretCosmologicalFit]

def qualifiedSystematicAssessmentDependencySteps : List StepId :=
  [.deriveSystematicAssessment] ++ primaryCosmologicalFitDependencySteps ++
    [.calculateSystematicAssessment]

def cosmologicalConsequenceDependencySteps : List StepId :=
  [.deriveConsequencesAndComparison] ++
    primaryCosmologicalFitDependencySteps ++
    [.calculateConsequencesAndComparison]

def completeQualifiedPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveStandardizedData,
    .constructObservationalSamples, .calculateStandardization,
    .derivePrimaryFit, .stateFitSetup, .stateFitModelSetup,
    .retainPrintedMagnitudeFormulae,
    .retainPrintedNuisanceMarginalizationFormulae,
    .calculateFitProgression, .calculatePrimaryPosterior, .interpretCosmologicalFit,
    .deriveSystematicAssessment, .calculateSystematicAssessment,
    .deriveConsequencesAndComparison, .calculateConsequencesAndComparison]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .observationalSample,
     expectedSteps := [.constructObservationalSamples] },
   { claim := .standardizationCalculation,
     expectedSteps := [.calculateStandardization] },
   { claim := .standardizedData,
     expectedSteps := standardizedMagnitudeDependencySteps },
   { claim := .fitModelSetup, expectedSteps := [.stateFitModelSetup] },
   { claim := .fitSetup, expectedSteps := fitSetupDependencySteps },
   { claim := .magnitudeFormulae,
     expectedSteps := printedMagnitudeFormulaDependencySteps },
   { claim := .nuisanceMarginalizationFormulae,
     expectedSteps := printedNuisanceMarginalizationDependencySteps },
   { claim := .fitProgression,
     expectedSteps := [.calculateFitProgression] },
   { claim := .posteriorCalculation,
     expectedSteps := [.calculatePrimaryPosterior] },
   { claim := .interpretationCalculation,
     expectedSteps := [.interpretCosmologicalFit] },
   { claim := .primaryFit,
     expectedSteps := primaryCosmologicalFitDependencySteps },
   { claim := .systematicCalculation,
     expectedSteps := [.calculateSystematicAssessment] },
   { claim := .systematicAssessment,
     expectedSteps := qualifiedSystematicAssessmentDependencySteps },
   { claim := .consequenceCalculation,
     expectedSteps := [.calculateConsequencesAndComparison] },
   { claim := .consequencesAndComparison,
     expectedSteps := cosmologicalConsequenceDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeQualifiedPaperDependencySteps }]

def derivedObservationStatuses : List JustificationStatus :=
  [.paperDerivation, .physicalPrinciple, .deferredCalculation]

def interpretedCosmologyStatuses : List JustificationStatus :=
  derivedObservationStatuses ++ [.interpretiveInference]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .observationalSample,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .standardizationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .standardizedData,
     expectedStatuses := derivedObservationStatuses },
   { claim := .fitModelSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fitSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation,
       .deferredCalculation] },
   { claim := .magnitudeFormulae,
     expectedStatuses := derivedObservationStatuses },
   { claim := .nuisanceMarginalizationFormulae,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .fitProgression,
     expectedStatuses := [.deferredCalculation] },
   { claim := .posteriorCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .interpretationCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .primaryFit,
     expectedStatuses := interpretedCosmologyStatuses },
   { claim := .systematicCalculation,
     expectedStatuses := [.openObligation] },
   { claim := .systematicAssessment,
     expectedStatuses := interpretedCosmologyStatuses ++
       [.openObligation] },
   { claim := .consequenceCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .consequencesAndComparison,
     expectedStatuses := interpretedCosmologyStatuses },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule] ++
       interpretedCosmologyStatuses ++ [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .observationalSamples, expectedRoutes := [] },
   { route := .standardizedMagnitudeData,
     expectedRoutes := [.observationalSamples] },
   { route := .primaryCosmologicalFit,
     expectedRoutes := [.standardizedMagnitudeData] },
   { route := .systematicAssessment,
     expectedRoutes := [.primaryCosmologicalFit] },
   { route := .consequencesAndComparison,
     expectedRoutes := [.primaryCosmologicalFit] },
   { route := .completePaper,
     expectedRoutes := [.observationalSamples,
       .standardizedMagnitudeData, .primaryCosmologicalFit,
       .systematicAssessment, .consequencesAndComparison] }]

inductive BoundaryId where
  | matchingShapeDistributionsNotBiasCancellation
  | relativeMagnitudeNotUniqueHubbleScale
  | namedMagnitudeCorrectionNotPrintedFormula
  | namedNuisanceFitNotPrintedMarginalization
  | correctedMagnitudesNotCosmologicalFit
  | positiveLambdaPreferenceNotUniqueOntology
  | namedSystematicBudgetNotExcludedAlternatives
  | separateAnalysesNotIndependentData
  | vacuousFitContractsNotSelectedObservationalSetup
  | vacuousFitContractsNotApplicableInferenceRoute
  | vacuousFitContractsNotEstablishedCosmologicalInference
  | vacuousFitContractsNotNonvacuousCosmologicalInference
  | positiveLambdaProbabilityNotAccelerationProbability
  | nuisanceMaximumNotMarginalProbability
deriving DecidableEq, Repr

open SupernovaCosmologyFramework.Countermodels
open PhysicsLogic.Framework.StandardCandlePosterior

def allVacuousCosmologicalCalculationContracts : Prop :=
  vacuousStandardCandleContext.CosmologicalFitCalculationAt
      vacuousStandardCandleModel ∧
    vacuousStandardCandleContext.AccelerationInterpretationCalculationAt
        vacuousStandardCandleModel ∧
      vacuousStandardCandleContext.RobustnessAssessmentCalculationAt
        vacuousStandardCandleModel

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .matchingShapeDistributionsNotBiasCancellation =>
      let low := PhysicsLogic.Framework.StandardCandleSelection.Countermodels.nearby
      let high := PhysicsLogic.Framework.StandardCandleSelection.Countermodels.distant
      let comparison := PhysicsLogic.Framework.StandardCandleSelection.comparisonOf low high
      PaperFidelity.Separates
        ((PhysicsLogic.Framework.StandardCandleSelection.NonvacuousStandardizedSelection low ∧
          PhysicsLogic.Framework.StandardCandleSelection.NonvacuousStandardizedSelection high) ∧
          (∀ shape : Bool,
            low.selectedMean (fun event => if event.1 = shape then 1 else 0) = 1 / 2 ∧
            high.selectedMean (fun event => if event.1 = shape then 1 else 0) = 1 / 2) ∧
          comparison.lowShift = -1 / 10 ∧ comparison.highShift = -1 / 20)
        (comparison.observedContrast = comparison.referenceContrast)
  | .relativeMagnitudeNotUniqueHubbleScale =>
      PaperFidelity.Separates
        (uncalibratedMagnitudeModel.Domain ∧ rescaledMagnitudeModel.Domain ∧
          rescaledMagnitudeModel.hubbleFreeDistance = uncalibratedMagnitudeModel.hubbleFreeDistance ∧
          rescaledMagnitudeModel.hubbleFreeIntercept = uncalibratedMagnitudeModel.hubbleFreeIntercept ∧
          rescaledMagnitudeModel.apparentMagnitude = uncalibratedMagnitudeModel.apparentMagnitude)
        (rescaledMagnitudeModel.hubbleScale = uncalibratedMagnitudeModel.hubbleScale)
  | .positiveLambdaProbabilityNotAccelerationProbability =>
      PaperFidelity.Separates
        (NormalizedPosteriorAt Countermodels.skewedPosterior ∧ Countermodels.skewedPosterior positiveLambda = 1)
        ((1 / 2 : ENNReal) ≤ Countermodels.skewedPosterior accelerating)
  | .nuisanceMaximumNotMarginalProbability =>
      PaperFidelity.Separates
        (NormalizedPosteriorAt (NuisanceMarginalization.marginal Countermodels.NuisanceMarginalization.twoNuisancePointJoint) ∧
          Countermodels.NuisanceMarginalization.profiledAtomMass Countermodels.deceleratingPositiveLambda <
            Countermodels.NuisanceMarginalization.profiledAtomMass Countermodels.acceleratingPositiveLambda)
        ((1 / 2 : ENNReal) ≤ NuisanceMarginalization.marginal
          Countermodels.NuisanceMarginalization.twoNuisancePointJoint accelerating)
  | .namedMagnitudeCorrectionNotPrintedFormula =>
      PaperFidelity.Separates
        (hasNamedCorrectedMagnitudeAndFRWFit
          wrongPrintedMagnitudeRelationModel)
        (realizesPrintedMagnitudeRelations
          wrongPrintedMagnitudeRelationModel)
  | .namedNuisanceFitNotPrintedMarginalization =>
      PaperFidelity.Separates
        (hasNamedNuisanceParameterFit wrongPrintedNuisanceMarginalization)
        (realizesPrintedNuisanceMarginalization
          wrongPrintedNuisanceMarginalization)
  | .correctedMagnitudesNotCosmologicalFit =>
      PaperFidelity.Separates
        (standardizedMagnitudeDataAvailable standardizedWithoutFit)
        (preferredCosmologyFitAvailable standardizedWithoutFit)
  | .positiveLambdaPreferenceNotUniqueOntology =>
      PaperFidelity.Separates
        (positiveLambdaPreference preferenceWithoutOntology)
        (uniqueCosmologicalOntology preferenceWithoutOntology)
  | .namedSystematicBudgetNotExcludedAlternatives =>
      PaperFidelity.Separates
        (identifiedSystematicBudgetAvailable boundedButNotExhaustive)
        (unmodeledLoopholesClosed boundedButNotExhaustive)
  | .separateAnalysesNotIndependentData =>
      PaperFidelity.Separates
        (separateHighRedshiftAnalysisAvailable
          separateAnalysisWithSharedInputs)
        (statisticallyDisjointInputs separateAnalysisWithSharedInputs)
  | .vacuousFitContractsNotSelectedObservationalSetup =>
      PaperFidelity.Separates allVacuousCosmologicalCalculationContracts
        (vacuousStandardCandleContext.SelectedStandardCandleSetupAt
          vacuousStandardCandleModel)
  | .vacuousFitContractsNotApplicableInferenceRoute =>
      PaperFidelity.Separates allVacuousCosmologicalCalculationContracts
        (vacuousStandardCandleContext.StandardCandleAccelerationRouteApplicableAt
          vacuousStandardCandleModel)
  | .vacuousFitContractsNotEstablishedCosmologicalInference =>
      PaperFidelity.Separates allVacuousCosmologicalCalculationContracts
        (vacuousStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
          vacuousStandardCandleModel)
  | .vacuousFitContractsNotNonvacuousCosmologicalInference =>
      PaperFidelity.Separates allVacuousCosmologicalCalculationContracts
        vacuousStandardCandleModel.NonvacuousStandardCandleAccelerationInferenceAt

set_option maxRecDepth 180000 in
set_option maxHeartbeats 20000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  obtain ⟨_semantics, fit, interpretation, robustness, noSetup,
    noRoute, noEstablished, noNonvacuous⟩ :=
    vacuous_calculation_does_not_establish_terminal_result
  have vacuousContracts : allVacuousCosmologicalCalculationContracts :=
    ⟨fit, interpretation, robustness⟩
  cases boundary with
  | matchingShapeDistributionsNotBiasCancellation =>
      have shifts := PhysicsLogic.Framework.StandardCandleSelection.Countermodels.equal_shape_distributions_and_two_bright_tails_do_not_cancel_residual_bias
      exact ⟨⟨PhysicsLogic.Framework.StandardCandleSelection.Countermodels.both_brightness_selected_populations_are_realized,
        PhysicsLogic.Framework.StandardCandleSelection.Countermodels.the_entire_selected_shape_distributions_agree,
        shifts.1.1, shifts.1.2.1⟩, shifts.2⟩
  | relativeMagnitudeNotUniqueHubbleScale =>
      exact relative_magnitudes_do_not_identify_the_hubble_scale
  | positiveLambdaProbabilityNotAccelerationProbability =>
      obtain ⟨normalized, positive, small⟩ :=
        Countermodels.certainty_of_positive_lambda_does_not_supply_even_half_mass_for_acceleration
      exact ⟨⟨normalized, positive⟩, not_le.mpr small⟩
  | nuisanceMaximumNotMarginalProbability =>
      obtain ⟨normalized, maximum, small⟩ :=
        Countermodels.NuisanceMarginalization.profiling_and_marginal_acceleration_preference_can_disagree
      exact ⟨⟨normalized, maximum⟩, not_le.mpr small⟩
  | namedMagnitudeCorrectionNotPrintedFormula =>
      exact
        named_corrected_magnitude_and_frw_fit_do_not_supply_printed_relations
  | namedNuisanceFitNotPrintedMarginalization =>
      exact named_nuisance_fit_does_not_supply_printed_marginalization
  | correctedMagnitudesNotCosmologicalFit =>
      exact corrected_magnitudes_do_not_select_a_cosmology_without_a_fit
  | positiveLambdaPreferenceNotUniqueOntology =>
      obtain ⟨_data, preference, noOntology⟩ :=
        positive_lambda_preference_does_not_identify_unique_ontology
      exact ⟨preference, noOntology⟩
  | namedSystematicBudgetNotExcludedAlternatives =>
      obtain ⟨_fit, budget, openAlternatives⟩ :=
        an_identified_error_budget_does_not_close_unmodeled_loopholes
      exact ⟨budget, openAlternatives⟩
  | separateAnalysesNotIndependentData =>
      exact a_separate_high_redshift_analysis_need_not_have_disjoint_inputs
  | vacuousFitContractsNotSelectedObservationalSetup =>
      exact ⟨vacuousContracts, noSetup⟩
  | vacuousFitContractsNotApplicableInferenceRoute =>
      exact ⟨vacuousContracts, noRoute⟩
  | vacuousFitContractsNotEstablishedCosmologicalInference =>
      exact ⟨vacuousContracts, noEstablished⟩
  | vacuousFitContractsNotNonvacuousCosmologicalInference =>
      exact ⟨vacuousContracts, noNonvacuous⟩

theorem fidelity_certificate
    {T : PerlmutterTypes}
    (context : SemanticContext T)
    (observations : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalSamples)
    (standardization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .standardizedMagnitudeData)
    (fit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .primaryCosmologicalFit)
    (systematics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .systematicAssessment)
    (consequences : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .consequencesAndComparison)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | observationalSamples => exact observations
  | standardizedMagnitudeData => exact standardization
  | primaryCosmologicalFit => exact fit
  | systematicAssessment => exact systematics
  | consequencesAndComparison => exact consequences
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.PerlmutterEtAl1999
