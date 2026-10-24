import PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Nuclear Chiral EFT

The independent ledgers distinguish calibrated partial waves from unfitted
predictions, scoped deuteron observables, the explicitly incomplete Delta
extension, and the full finite-order conclusion. Countermodels reject
automatic target prediction, cutoff independence, low-energy damage from an
out-of-regime state, and an exact-theory upgrade.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999

open PhysicsLogic.Logic

namespace Fidelity

def predictionDependencySteps : List StepId :=
  [.derivePredictionResult, .statePredictionSetup, .deriveDynamicsResult,
    .stateIterationSetup, .derivePotentialResult, .statePotentialSetup,
    .supplyPotentialCalculation, .deriveRegulatorResult,
    .stateRegulatorSetup, .supplyRegulatorCalculation,
    .retainRegulatorFormula, .supplyIterationCalculation,
    .retainLippmannSchwingerFormula, .deriveCalibrationResult,
    .stateCalibrationSetup, .supplyFitCalculation, .deriveContactsFixed,
    .deriveFitAgreement, .retainTargetExcluded, .retainTargetParameterFree,
    .supplyPredictionCalculation, .deriveTargetAgreement]

def deuteronDependencySteps : List StepId :=
  [.deriveDeuteronResult, .deriveDynamicsResult, .stateIterationSetup,
    .derivePotentialResult, .statePotentialSetup,
    .supplyPotentialCalculation, .deriveRegulatorResult,
    .stateRegulatorSetup, .supplyRegulatorCalculation,
    .retainRegulatorFormula, .supplyIterationCalculation,
    .retainLippmannSchwingerFormula, .deriveCalibrationResult,
    .stateCalibrationSetup, .supplyFitCalculation, .deriveContactsFixed,
    .deriveFitAgreement, .supplyDeuteronCalculation,
    .retainBindingNotFitted, .retainDStateNotObservable,
    .retainSpuriousOutside]

def deltaDependencySteps : List StepId :=
  [.deriveDeltaResult, .deriveDynamicsResult, .stateIterationSetup,
    .derivePotentialResult, .statePotentialSetup,
    .supplyPotentialCalculation, .deriveRegulatorResult,
    .stateRegulatorSetup, .supplyRegulatorCalculation,
    .retainRegulatorFormula, .supplyIterationCalculation,
    .retainLippmannSchwingerFormula, .stateSelectedNnloPotential,
    .supplyDeltaCalculation, .retainDeltaIncomplete, .retainDeltaOpen]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .derivePotentialResult, .statePotentialSetup,
    .supplyPotentialCalculation, .deriveRegulatorResult,
    .stateRegulatorSetup, .supplyRegulatorCalculation,
    .retainRegulatorFormula, .deriveDynamicsResult, .stateIterationSetup,
    .supplyIterationCalculation, .retainLippmannSchwingerFormula,
    .deriveCalibrationResult, .stateCalibrationSetup,
    .supplyFitCalculation, .deriveContactsFixed, .deriveFitAgreement,
    .derivePredictionResult, .statePredictionSetup, .retainTargetExcluded,
    .retainTargetParameterFree, .supplyPredictionCalculation,
    .deriveTargetAgreement, .deriveDeuteronResult,
    .supplyDeuteronCalculation, .retainBindingNotFitted,
    .retainDStateNotObservable, .retainSpuriousOutside,
    .deriveDeltaResult, .stateSelectedNnloPotential,
    .supplyDeltaCalculation, .retainDeltaIncomplete, .retainDeltaOpen,
    .retainHigherOrderExpectation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .predictionResult, expectedSteps := predictionDependencySteps },
   { claim := .deuteronResult, expectedSteps := deuteronDependencySteps },
   { claim := .deltaResult, expectedSteps := deltaDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeResultDependencySteps },
   { claim := .dynamicsResult,
     expectedSteps :=
       [.deriveDynamicsResult, .stateIterationSetup, .derivePotentialResult,
        .statePotentialSetup, .supplyPotentialCalculation, .deriveRegulatorResult,
        .stateRegulatorSetup, .supplyRegulatorCalculation, .retainRegulatorFormula,
        .supplyIterationCalculation, .retainLippmannSchwingerFormula] },
   { claim := .contactsFixed,
     expectedSteps :=
       [.deriveContactsFixed, .stateCalibrationSetup, .deriveDynamicsResult,
        .stateIterationSetup, .derivePotentialResult, .statePotentialSetup,
        .supplyPotentialCalculation, .deriveRegulatorResult, .stateRegulatorSetup,
        .supplyRegulatorCalculation, .retainRegulatorFormula, .supplyIterationCalculation,
        .retainLippmannSchwingerFormula, .supplyFitCalculation] },
   { claim := .regulatorResult,
     expectedSteps :=
       [.deriveRegulatorResult, .stateRegulatorSetup, .derivePotentialResult,
        .statePotentialSetup, .supplyPotentialCalculation, .supplyRegulatorCalculation,
        .retainRegulatorFormula] },
   { claim := .calibrationResult,
     expectedSteps :=
       [.deriveCalibrationResult, .stateCalibrationSetup, .deriveDynamicsResult,
        .stateIterationSetup, .derivePotentialResult, .statePotentialSetup,
        .supplyPotentialCalculation, .deriveRegulatorResult, .stateRegulatorSetup,
        .supplyRegulatorCalculation, .retainRegulatorFormula, .supplyIterationCalculation,
        .retainLippmannSchwingerFormula, .supplyFitCalculation, .deriveContactsFixed,
        .deriveFitAgreement] },
   { claim := .potentialResult,
     expectedSteps :=
       [.derivePotentialResult, .statePotentialSetup, .supplyPotentialCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .predictionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .controlledApproximation, .deferredCalculation] },
   { claim := .deuteronResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .controlledApproximation, .deferredCalculation,
         .interpretiveInference] },
   { claim := .deltaResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .importedResult, .controlledApproximation, .deferredCalculation,
         .openObligation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .controlledApproximation,
         .physicalPrinciple, .deferredCalculation, .interpretiveInference,
         .openObligation, .authorExpectation] },
   { claim := .dynamicsResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation,
        .deferredCalculation] },
   { claim := .contactsFixed,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation,
        .deferredCalculation] },
   { claim := .regulatorResult,
     expectedStatuses :=
       [.controlledApproximation, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .calibrationResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation,
        .deferredCalculation] },
   { claim := .potentialResult,
     expectedStatuses :=
       [.paperDerivation, .importedResult] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finitePotential, expectedRoutes := [] },
   { route := .regulatedPotential, expectedRoutes := [.finitePotential] },
   { route := .iteratedDynamics,
     expectedRoutes := [.finitePotential, .regulatedPotential] },
   { route := .lowWaveCalibration,
     expectedRoutes := [.iteratedDynamics] },
   { route := .uncalibratedPrediction,
     expectedRoutes := [.iteratedDynamics, .lowWaveCalibration] },
   { route := .deuteronAssessment,
     expectedRoutes := [.iteratedDynamics, .lowWaveCalibration] },
   { route := .deltaAssessment,
     expectedRoutes := [.iteratedDynamics] },
   { route := .completeScopedResult,
     expectedRoutes :=
       [.finitePotential, .regulatedPotential, .iteratedDynamics,
         .lowWaveCalibration, .uncalibratedPrediction,
         .deuteronAssessment, .deltaAssessment] }]

inductive BoundaryId where
  | namedRegulatedIterationNotPrintedEquations
  | nineNamedContactsNotProjectedChannelFormulas
  | sAndPContactsNotSDMixing
  | nineContactCountNotFourFourOneSplit
  | commonMixingCoefficientNotEqualTransitionValues
  | nnloFitWindowNotNloFitWindow
  | sharpNnloCutoffNotExponentialCutoff
  | calibratedFitNotUncalibratedPrediction
  | successfulPredictionNotCutoffIndependence
  | negativeBindingNotExactExperimentalAgreement
  | reportedDStateProbabilityNotMeasuredObservable
  | improvedBindingNotImprovedQuadrupoleMoment
  | deepOutOfRegimeStateNotLowEnergyContamination
  | orderByOrderImprovementNotExactTheory
deriving DecidableEq, Repr

open ChiralTwoNucleonFramework
open RegulatedLippmannSchwingerFormulaReadout.Countermodels
open ProjectedContactFormulaReadout.Countermodels
open DeuteronObservableTableReadout.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedRegulatedIterationNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedRegulatedLippmannSchwingerOutputAt
          wrongNamedRegulatedLippmannSchwingerFormulaReadout)
        (wrongNamedRegulatedLippmannSchwingerFormulaReadout.SourceFormulaAt)
  | .nineNamedContactsNotProjectedChannelFormulas =>
      PaperFidelity.Separates
        (HasNineNamedContactParametersAt nineContactsWithWrongSWavePotential)
        (HasPrintedProjectedContactFormulasAt
          nineContactsWithWrongSWavePotential)
  | .sAndPContactsNotSDMixing =>
      PaperFidelity.Separates
        (correctSPContactsWithWrongSDMixing.SWaveContactFormulasAt ∧
          correctSPContactsWithWrongSDMixing.PWaveContactFormulasAt)
        (correctSPContactsWithWrongSDMixing.ReciprocalSDMixingFormulasAt)
  | .nineContactCountNotFourFourOneSplit =>
      PaperFidelity.Separates
        (HasNineNamedContactParametersAt nineContactsWithWrongChannelDistribution)
        (nineContactsWithWrongChannelDistribution.NineContactChannelCountingAt)
  | .commonMixingCoefficientNotEqualTransitionValues =>
      PaperFidelity.Separates
        (ProjectedContactFormulaReadout.originalNNLOSharpContactReadout.ReciprocalSDMixingFormulasAt)
        (ProjectedContactFormulaReadout.originalNNLOSharpContactReadout.dFromSPotentialValue =
          ProjectedContactFormulaReadout.originalNNLOSharpContactReadout.sFromDPotentialValue)
  | .nnloFitWindowNotNloFitWindow =>
      PaperFidelity.Separates
        (HasNNLOFitBelowOneHundredMeVAt
          wrongNLOFitWindowWithCorrectNNLOWindow)
        (HasNLOFitBelowFiftyMeVAt wrongNLOFitWindowWithCorrectNNLOWindow)
  | .sharpNnloCutoffNotExponentialCutoff =>
      PaperFidelity.Separates
        (HasSelectedNNLOSharpCutoffAt
          ProjectedContactFormulaReadout.originalNNLOSharpContactReadout)
        (HasIdenticalSharpAndExponentialNNLOCutoffsAt
          ProjectedContactFormulaReadout.originalNNLOSharpContactReadout)
  | .calibratedFitNotUncalibratedPrediction =>
      PaperFidelity.Separates
        (Countermodels.HasLowEnergyFitAt
          Countermodels.reducedTwoNucleonPredictionScope)
        (Countermodels.HasCalculatedUncalibratedTargetAt
          Countermodels.reducedTwoNucleonPredictionScope)
  | .successfulPredictionNotCutoffIndependence =>
      PaperFidelity.Separates
        (Countermodels.HasOneSuccessfulPredictionAt
          Countermodels.reducedTwoNucleonPredictionScope)
        (Countermodels.HasCutoffIndependentPredictionAt
          Countermodels.reducedTwoNucleonPredictionScope)
  | .negativeBindingNotExactExperimentalAgreement =>
      PaperFidelity.Separates
        (HasNegativeNNLOBindingEnergyAt
          DeuteronObservableTableReadout.originalExponentialDeuteronReadout)
        (HasExactExperimentalBindingEnergyAt
          DeuteronObservableTableReadout.originalExponentialDeuteronReadout)
  | .reportedDStateProbabilityNotMeasuredObservable =>
      PaperFidelity.Separates
        (HasReportedDStateProbabilityAt
          DeuteronObservableTableReadout.originalExponentialDeuteronReadout)
        (HasMeasuredDStateProbabilityAt
          DeuteronObservableTableReadout.originalExponentialDeuteronReadout)
  | .improvedBindingNotImprovedQuadrupoleMoment =>
      PaperFidelity.Separates
        (HasImprovedNNLOBindingEnergyAt
          DeuteronObservableTableReadout.originalExponentialDeuteronReadout)
        (HasImprovedNNLOQuadrupoleMomentAt
          DeuteronObservableTableReadout.originalExponentialDeuteronReadout)
  | .deepOutOfRegimeStateNotLowEnergyContamination =>
      PaperFidelity.Separates
        (Countermodels.HasOutOfRegimeDeepStateAt
          Countermodels.reducedTwoNucleonPredictionScope)
        (Countermodels.HasAffectedLowEnergyObservableAt
          Countermodels.reducedTwoNucleonPredictionScope)
  | .orderByOrderImprovementNotExactTheory =>
      PaperFidelity.Separates
        (Countermodels.HasOrderByOrderImprovementAt
          Countermodels.reducedTwoNucleonPredictionScope)
        (Countermodels.HasExactUnderlyingTheoryAt
          Countermodels.reducedTwoNucleonPredictionScope)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedRegulatedIterationNotPrintedEquations =>
      exact
        named_regulated_Lippmann_Schwinger_output_does_not_supply_printed_formulas
  | nineNamedContactsNotProjectedChannelFormulas =>
      exact
        nine_named_contact_parameters_do_not_supply_projected_channel_formulas
  | sAndPContactsNotSDMixing =>
      obtain ⟨sWave, pWave, notMixing⟩ :=
        correct_s_and_p_wave_contacts_do_not_supply_sd_mixing
      exact ⟨⟨sWave, pWave⟩, notMixing⟩
  | nineContactCountNotFourFourOneSplit =>
      exact nine_contact_count_does_not_supply_the_four_four_one_channel_split
  | commonMixingCoefficientNotEqualTransitionValues =>
      exact
        ProjectedContactFormulaReadout.common_sd_contact_coefficient_need_not_give_equal_transition_values
  | nnloFitWindowNotNloFitWindow =>
      exact nnlo_calibration_window_does_not_determine_the_nlo_fit_window
  | sharpNnloCutoffNotExponentialCutoff =>
      exact selected_nnlo_sharp_cutoff_is_not_the_selected_exponential_cutoff
  | calibratedFitNotUncalibratedPrediction =>
      exact
        Countermodels.low_energy_fit_does_not_calculate_an_uncalibrated_target
  | successfulPredictionNotCutoffIndependence =>
      exact
        Countermodels.one_successful_prediction_does_not_establish_cutoff_independence
  | negativeBindingNotExactExperimentalAgreement =>
      exact negative_nnlo_deuteron_binding_is_not_exact_experimental_agreement
  | reportedDStateProbabilityNotMeasuredObservable =>
      exact reported_d_state_probability_is_not_an_experimental_observable
  | improvedBindingNotImprovedQuadrupoleMoment =>
      exact improved_deuteron_binding_does_not_imply_improved_quadrupole_moment
  | deepOutOfRegimeStateNotLowEnergyContamination =>
      exact
        Countermodels.an_out_of_regime_deep_state_need_not_spoil_low_energy_observables
  | orderByOrderImprovementNotExactTheory =>
      exact
        Countermodels.order_by_order_improvement_does_not_establish_exact_underlying_theory

theorem fidelity_certificate
    {Value : Type}
    (context : SemanticContext Value)
    (potential : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finitePotential)
    (regulated : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regulatedPotential)
    (dynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .iteratedDynamics)
    (calibration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowWaveCalibration)
    (prediction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uncalibratedPrediction)
    (deuteron : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deuteronAssessment)
    (delta : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deltaAssessment)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finitePotential => exact potential
  | regulatedPotential => exact regulated
  | iteratedDynamics => exact dynamics
  | lowWaveCalibration => exact calibration
  | uncalibratedPrediction => exact prediction
  | deuteronAssessment => exact deuteron
  | deltaAssessment => exact delta
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1999
