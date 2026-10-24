import PhysicsLogic.Papers.RiessEtAl1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Riess et al.'s 1998 Supernova Analysis

Calibrated supernova distances, the printed luminosity-distance and fit
formulas, the scoped FRW likelihood, the acceleration interpretation, named
systematic checks, and conditional age/fate consequences remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RiessEtAl1998

open PhysicsLogic.Logic

namespace Fidelity

def calibratedDistanceDependencySteps : List StepId :=
  [.deriveDistanceData, .constructObservationalSample, .calculateDistanceData,
    .stateLuminosityDistanceDefinition]

def cosmologicalInferenceDependencySteps : List StepId :=
  [.deriveCosmologicalInference] ++ calibratedDistanceDependencySteps ++
    [.stateCosmologicalModelSetup,
      .statePrintedFRWLuminosityDistanceEquation,
      .statePrintedPredictedDistanceModulusEquation,
      .statePrintedChiSquareEquation, .calculateCosmologicalFit,
      .calculateAccelerationPosterior,
      .interpretAcceleration, .stateDecelerationRelation,
      .statePrintedDecelerationEquation]

def qualifiedRobustnessDependencySteps : List StepId :=
  [.deriveRobustnessAssessment] ++ cosmologicalInferenceDependencySteps ++
    [.assessSystematics]

def ageAndFateDependencySteps : List StepId :=
  [.deriveCosmologicalConsequences] ++ cosmologicalInferenceDependencySteps ++
    [.calculateAgeAndFate]

def completeSupernovaInferenceDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDistanceData, .constructObservationalSample,
    .calculateDistanceData, .stateLuminosityDistanceDefinition,
    .deriveCosmologicalInference, .stateCosmologicalModelSetup,
    .statePrintedFRWLuminosityDistanceEquation,
    .statePrintedPredictedDistanceModulusEquation,
    .statePrintedChiSquareEquation, .calculateCosmologicalFit,
    .calculateAccelerationPosterior,
    .interpretAcceleration, .stateDecelerationRelation,
    .statePrintedDecelerationEquation, .deriveRobustnessAssessment,
    .assessSystematics, .deriveCosmologicalConsequences,
    .calculateAgeAndFate]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .observationalSample,
     expectedSteps := [.constructObservationalSample] },
   { claim := .distanceCalculation,
     expectedSteps := [.calculateDistanceData] },
   { claim := .distanceDefinition,
     expectedSteps := [.stateLuminosityDistanceDefinition] },
   { claim := .distanceData,
     expectedSteps := calibratedDistanceDependencySteps },
   { claim := .modelSetup, expectedSteps := [.stateCosmologicalModelSetup] },
   { claim := .frwDistanceFormula,
     expectedSteps := [.statePrintedFRWLuminosityDistanceEquation] },
   { claim := .distanceModulusFormula,
     expectedSteps := [.statePrintedPredictedDistanceModulusEquation] },
   { claim := .chiSquareFormula,
     expectedSteps := [.statePrintedChiSquareEquation] },
   { claim := .fitCalculation,
     expectedSteps := [.calculateCosmologicalFit] },
   { claim := .posteriorCalculation,
     expectedSteps := [.calculateAccelerationPosterior] },
   { claim := .accelerationBridge, expectedSteps := [.interpretAcceleration] },
   { claim := .decelerationRelation,
     expectedSteps := [.stateDecelerationRelation] },
   { claim := .decelerationFormula,
     expectedSteps := [.statePrintedDecelerationEquation] },
   { claim := .cosmologicalInference,
     expectedSteps := cosmologicalInferenceDependencySteps },
   { claim := .robustnessCalculation, expectedSteps := [.assessSystematics] },
   { claim := .robustnessAssessment,
     expectedSteps := qualifiedRobustnessDependencySteps },
   { claim := .consequenceCalculation,
     expectedSteps := [.calculateAgeAndFate] },
   { claim := .cosmologicalConsequences,
     expectedSteps := ageAndFateDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeSupernovaInferenceDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .observationalSample,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .distanceCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .distanceDefinition,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .distanceData,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .modelSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .frwDistanceFormula,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .distanceModulusFormula,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .chiSquareFormula, expectedStatuses := [.physicalPrinciple] },
   { claim := .fitCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .posteriorCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .accelerationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .decelerationRelation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .decelerationFormula,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .cosmologicalInference,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference] },
   { claim := .robustnessCalculation,
     expectedStatuses := [.openObligation] },
   { claim := .robustnessAssessment,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .openObligation] },
   { claim := .consequenceCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .cosmologicalConsequences,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .interpretiveInference,
       .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .observationalSample, expectedRoutes := [] },
   { route := .calibratedDistances,
     expectedRoutes := [.observationalSample] },
   { route := .cosmologicalInference,
     expectedRoutes := [.calibratedDistances] },
   { route := .robustnessAssessment,
     expectedRoutes := [.cosmologicalInference] },
   { route := .ageAndFateConsequences,
     expectedRoutes := [.cosmologicalInference] },
   { route := .completePaper,
     expectedRoutes := [.observationalSample, .calibratedDistances,
       .cosmologicalInference, .robustnessAssessment,
       .ageAndFateConsequences] }]

open SupernovaAccelerationFramework.Countermodels
open PhysicsLogic.Framework.StandardCandlePosterior

inductive BoundaryId where
  | luminositySelectionNotDistanceBias
  | zeroDetectionNotSelectedPopulation
  | independentLogNotActualDistanceModulus
  | namedLuminosityDistanceNotPrintedDefinition
  | namedFRWDistanceNotPrintedEquationTwo
  | namedDistanceModulusNotPrintedEquationThree
  | namedChiSquareNotPrintedEquationFour
  | namedDecelerationNotPrintedTwoComponentEquation
  | calibratedDistancesNotCosmologicalFit
  | preferredParameterRegionNotAcceleration
  | assessedSystematicsNotExhaustiveAlternatives
  | calibratedDistancesNotAccelerationInterpretation
  | cosmologicalFitNotAssessedSystematics
  | vacuousFitContractNotSelectedObservationalSetup
  | vacuousFitContractNotEstablishedInference
  | positiveLambdaProbabilityNotAccelerationProbability
  | gaussianPointwiseLikelihoodNotProperNormalization
  | coastingAtomNotStrictAcceleration
  | guardedFormulaNotSelectedPhysicalDistance
  | selectedDistanceNotExcludedModelValidity
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .luminositySelectionNotDistanceBias =>
      let population := PhysicsLogic.Framework.StandardCandleSelection.Countermodels.perfectStandardization
      PaperFidelity.Separates
        (PhysicsLogic.Framework.StandardCandleSelection.NonvacuousStandardizedSelection population ∧
          population.ThresholdSelectionAt (19 / 2) ∧
          population.selectedMean population.peakMagnitude -
            population.populationMean population.peakMagnitude = -1 / 2)
        (population.selectionShift ≠ 0)
  | .zeroDetectionNotSelectedPopulation =>
      let population := PhysicsLogic.Framework.StandardCandleSelection.Countermodels.noDetections
      PaperFidelity.Separates
        (population.selectedMean population.distanceError = 0)
        (PhysicsLogic.Framework.StandardCandleSelection.NonvacuousStandardizedSelection population)
  | .guardedFormulaNotSelectedPhysicalDistance =>
      PaperFidelity.Separates
        (DistancePrediction.Countermodels.guardedWrongUnits.HasSelectedInput ∧
          DistancePrediction.Countermodels.guardedWrongUnits.UnitGuardedFormula ∧
          DistancePrediction.Countermodels.guardedWrongUnits.physicalDistanceMpc false () = 1 / 10000)
        DistancePrediction.Countermodels.guardedWrongUnits.SelectedPredictions
  | .selectedDistanceNotExcludedModelValidity =>
      PaperFidelity.Separates
        (DistancePrediction.Countermodels.selectedWithExcludedModel.HasSelectedInput ∧
          DistancePrediction.Countermodels.selectedWithExcludedModel.SelectedPredictions)
        (∀ model observation,
          observation ∈ DistancePrediction.Countermodels.selectedWithExcludedModel.fitData →
            0 < DistancePrediction.Countermodels.selectedWithExcludedModel.distance model observation)
  | .independentLogNotActualDistanceModulus =>
      PaperFidelity.Separates
        (0 < independentLogDistanceReadout.luminosityDistanceMegaparsecValue ∧
          independentLogDistanceReadout.predictedDistanceModulusValue =
            5 * independentLogDistanceReadout.decimalLogLuminosityDistanceValue + 25 ∧
          independentLogDistanceReadout.weightedResidualContributionValue =
            independentLogDistanceReadout.distanceResidualValue ^ 2 /
              (independentLogDistanceReadout.observationalVarianceValue +
                independentLogDistanceReadout.peculiarVelocityVarianceValue))
        (PhysicsLogic.Framework.StandardCandleAccelerationInferenceCountermodels.PhysicalRiessDistanceModulusAndWeightedLikelihoodAt
          independentLogDistanceReadout)
  | .positiveLambdaProbabilityNotAccelerationProbability =>
      PaperFidelity.Separates
        (NormalizedPosteriorAt Countermodels.skewedPosterior ∧ Countermodels.skewedPosterior positiveLambda = 1)
        ((1 / 2 : ENNReal) ≤ Countermodels.skewedPosterior accelerating)
  | .gaussianPointwiseLikelihoodNotProperNormalization =>
      PaperFidelity.Separates
        (NonnegativeMatterPriorAt Countermodels.LikelihoodModel.uninformedVacuumDirection.prior ∧
          ∀ parameters, 0 < Countermodels.LikelihoodModel.uninformedVacuumDirection.relativeLikelihood parameters ∧
            Countermodels.LikelihoodModel.uninformedVacuumDirection.relativeLikelihood parameters < ⊤)
        (NormalizedPosteriorAt Countermodels.LikelihoodModel.uninformedVacuumDirection.posterior)
  | .coastingAtomNotStrictAcceleration =>
      PaperFidelity.Separates
        (NormalizedPosteriorAt (MeasureTheory.Measure.dirac Countermodels.coastingPositiveLambda) ∧
          MeasureTheory.Measure.dirac Countermodels.coastingPositiveLambda nondecelerating = 1)
        (MeasureTheory.Measure.dirac Countermodels.coastingPositiveLambda accelerating = 1)
  | .namedLuminosityDistanceNotPrintedDefinition =>
      PaperFidelity.Separates
        (hasNamedLuminosityDistance wrongPrintedLuminosityDistance)
        (realizesPrintedLuminosityDistanceDefinition
          wrongPrintedLuminosityDistance)
  | .namedFRWDistanceNotPrintedEquationTwo =>
      PaperFidelity.Separates
        (hasNamedFRWLuminosityDistanceRelation
          wrongPrintedFRWLuminosityDistance)
        (realizesPrintedFRWLuminosityDistanceEquationTwo
          wrongPrintedFRWLuminosityDistance)
  | .namedDistanceModulusNotPrintedEquationThree =>
      PaperFidelity.Separates
        (hasNamedPredictedDistanceModulusRelation
          wrongPrintedPredictedDistanceModulus)
        (realizesPrintedPredictedDistanceModulusEquationThree
          wrongPrintedPredictedDistanceModulus)
  | .namedChiSquareNotPrintedEquationFour =>
      PaperFidelity.Separates (hasNamedChiSquareRelation wrongPrintedChiSquare)
        (realizesPrintedChiSquareEquationFour wrongPrintedChiSquare)
  | .namedDecelerationNotPrintedTwoComponentEquation =>
      PaperFidelity.Separates
        (hasNamedTwoComponentDecelerationRelation
          wrongPrintedTwoComponentDeceleration)
        (realizesPrintedTwoComponentDecelerationEquation
          wrongPrintedTwoComponentDeceleration)
  | .calibratedDistancesNotCosmologicalFit =>
      PaperFidelity.Separates
        (calibratedDistancesAvailable calibrationWithoutFit)
        (scopedCosmologicalFitAvailable calibrationWithoutFit)
  | .preferredParameterRegionNotAcceleration =>
      PaperFidelity.Separates (scopedCosmologicalFitAvailable fitWithoutBridge)
        (accelerationBridgeAvailable fitWithoutBridge)
  | .assessedSystematicsNotExhaustiveAlternatives =>
      PaperFidelity.Separates
        (qualifiedRobustnessAvailable assessedButNotExhaustive)
        (systematicsExhaustive assessedButNotExhaustive)
  | .calibratedDistancesNotAccelerationInterpretation =>
      PaperFidelity.Separates
        (calibratedDistancesAvailable calibrationWithoutFit)
        (accelerationBridgeAvailable calibrationWithoutFit)
  | .cosmologicalFitNotAssessedSystematics =>
      PaperFidelity.Separates (scopedCosmologicalFitAvailable fitWithoutBridge)
        (qualifiedRobustnessAvailable fitWithoutBridge)
  | .vacuousFitContractNotSelectedObservationalSetup =>
      PaperFidelity.Separates
        (vacuousStandardCandleContext.CosmologicalFitCalculationAt
          vacuousStandardCandleModel)
        (vacuousStandardCandleContext.SelectedStandardCandleSetupAt
          vacuousStandardCandleModel)
  | .vacuousFitContractNotEstablishedInference =>
      PaperFidelity.Separates
        (vacuousStandardCandleContext.CosmologicalFitCalculationAt
          vacuousStandardCandleModel)
        (vacuousStandardCandleContext.EstablishedStandardCandleAccelerationInferenceAt
          vacuousStandardCandleModel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 55000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | luminositySelectionNotDistanceBias =>
      have control := PhysicsLogic.Framework.StandardCandleSelection.Countermodels.a_bright_tail_is_selected_despite_exact_standardization
      exact ⟨⟨control.1, control.2.1, control.2.2.1⟩, fun different => different control.2.2.2⟩
  | zeroDetectionNotSelectedPopulation =>
      exact PhysicsLogic.Framework.StandardCandleSelection.Countermodels.a_totalized_empty_mean_does_not_supply_an_observed_population
  | guardedFormulaNotSelectedPhysicalDistance =>
      exact DistancePrediction.Countermodels.a_guarded_formula_does_not_supply_selected_mpc_predictions
  | selectedDistanceNotExcludedModelValidity =>
      exact DistancePrediction.Countermodels.selected_predictions_do_not_validate_excluded_model_distances
  | independentLogNotActualDistanceModulus =>
      exact an_independent_log_readout_does_not_realize_the_distance_modulus
  | positiveLambdaProbabilityNotAccelerationProbability =>
      obtain ⟨normalized, positive, small⟩ :=
        Countermodels.certainty_of_positive_lambda_does_not_supply_even_half_mass_for_acceleration
      exact ⟨⟨normalized, positive⟩, not_le.mpr small⟩
  | gaussianPointwiseLikelihoodNotProperNormalization =>
      obtain ⟨matter, likelihood, _infinite, _zero, notNormalized⟩ :=
        Countermodels.LikelihoodModel.positive_finite_gaussian_values_do_not_establish_a_normalized_posterior
      exact ⟨⟨matter, likelihood⟩, notNormalized⟩
  | coastingAtomNotStrictAcceleration =>
      obtain ⟨normalized, weak, strict⟩ := Countermodels.a_coasting_atom_separates_the_printed_weak_and_strict_regions
      exact ⟨⟨normalized, weak⟩, by rw [strict]; norm_num⟩
  | namedLuminosityDistanceNotPrintedDefinition =>
      exact named_luminosity_distance_does_not_supply_printed_definition_one
  | namedFRWDistanceNotPrintedEquationTwo =>
      exact named_frw_distance_relation_does_not_supply_printed_equation_two
  | namedDistanceModulusNotPrintedEquationThree =>
      exact named_distance_modulus_relation_does_not_supply_printed_equation_three
  | namedChiSquareNotPrintedEquationFour =>
      exact named_chi_square_relation_does_not_supply_printed_equation_four
  | namedDecelerationNotPrintedTwoComponentEquation =>
      exact named_deceleration_relation_does_not_supply_printed_two_component_equation
  | calibratedDistancesNotCosmologicalFit =>
      exact calibrated_distances_do_not_supply_a_cosmological_fit
  | preferredParameterRegionNotAcceleration =>
      exact
        ⟨a_preferred_parameter_region_does_not_by_itself_supply_acceleration.2.1,
          a_preferred_parameter_region_does_not_by_itself_supply_acceleration.2.2⟩
  | assessedSystematicsNotExhaustiveAlternatives =>
      exact
        ⟨robustness_to_named_systematics_does_not_exclude_every_alternative.2.2.1,
          robustness_to_named_systematics_does_not_exclude_every_alternative.2.2.2⟩
  | calibratedDistancesNotAccelerationInterpretation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        calibratedDistancesAvailable, accelerationBridgeAvailable,
        calibrationWithoutFit]
  | cosmologicalFitNotAssessedSystematics =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        scopedCosmologicalFitAvailable, qualifiedRobustnessAvailable,
        fitWithoutBridge]
  | vacuousFitContractNotSelectedObservationalSetup =>
      exact
        ⟨vacuous_calculation_does_not_establish_terminal_result.2.1,
          vacuous_calculation_does_not_establish_terminal_result.2.2.2.2.1⟩
  | vacuousFitContractNotEstablishedInference =>
      exact
        ⟨vacuous_calculation_does_not_establish_terminal_result.2.1,
          vacuous_calculation_does_not_establish_terminal_result.2.2.2.2.2.2.1⟩

theorem fidelity_certificate
    {T : RiessTypes}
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
    (chiSquareFormula : context.framework.PrintedChiSquareEquationFour)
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
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact context.route_semantic_realization_is_exhaustive observationalSetup
    distanceCalculation luminosityDistanceDefinition modelSetup fitCalculation
      posteriorCalculation frwLuminosityDistanceFormula predictedDistanceModulusFormula
        chiSquareFormula decelerationRelation printedDeceleration interpretation
          robustnessCalculation consequenceCalculation route.id

end Fidelity

end PhysicsLogic.Papers.RiessEtAl1998
