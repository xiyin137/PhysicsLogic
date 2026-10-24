import PhysicsLogic.Papers.WuEtAl1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Wu et al. 1957

The controlled parity experiment requires the selected nuclear decay, gamma
polarization calibration, the printed gamma-count anisotropy quotient,
field-resolved cold and warm beta counts, two independent null specimens,
artifact controls, and the physical-reflection prediction. Its rough coefficient and conditional
charge-conjugation claims are not exact measurements or time-reversal proofs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WuEtAl1957

open PhysicsLogic.Logic

namespace Fidelity

open FigureTwoCountReadout.Countermodels

def parityViolationDependencySteps : List StepId :=
  [.deriveParityViolation, .deriveArtifactControls,
    .deriveBetaAsymmetry, .deriveCalibratedPolarization,
    .deriveSelectedTest, .stateExperimentSetup,
    .supplyDecayClassification, .supplyPolarizationCalibration,
    .retainGammaFigureFormula, .retainBetaFigureFormula,
    .supplyBetaObservation, .supplyControlObservations,
    .retainNullControlFormula,
    .supplyArtifactExclusion, .supplyParityPrediction,
    .supplyParityInterpretation]

def parameterEstimateDependencySteps : List StepId :=
  [.deriveParameterEstimate, .deriveBetaAsymmetry,
    .deriveCalibratedPolarization, .deriveSelectedTest,
    .stateExperimentSetup, .supplyDecayClassification,
    .supplyPolarizationCalibration, .retainGammaFigureFormula,
    .supplyBetaObservation,
    .supplyParameterCalculation, .retainParameterFormula,
    .deriveSignedCoefficientInference,
    .retainPrecisionScope]

def signedCoefficientDependencySteps : List StepId :=
  [.deriveSignedCoefficientInference, .deriveBetaAsymmetry,
    .deriveCalibratedPolarization, .deriveSelectedTest,
    .stateExperimentSetup, .supplyDecayClassification,
    .supplyPolarizationCalibration, .retainGammaFigureFormula,
    .supplyBetaObservation, .retainParameterFormula,
    .supplyParameterCalculation]

def discreteSymmetryDependencySteps : List StepId :=
  [.deriveDiscreteSymmetryScope, .deriveParityViolation,
    .deriveArtifactControls, .deriveBetaAsymmetry,
    .deriveCalibratedPolarization, .deriveSelectedTest,
    .stateExperimentSetup, .supplyDecayClassification,
    .supplyPolarizationCalibration, .supplyBetaObservation,
    .retainGammaFigureFormula, .retainBetaFigureFormula,
    .supplyControlObservations, .supplyArtifactExclusion,
    .retainNullControlFormula,
    .supplyParityPrediction, .supplyParityInterpretation,
    .supplyCouplingCalculation, .stateImportedChargeInputs,
    .supplyChargeCalculation, .retainOpenExperimentalScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveSelectedTest,
    .stateExperimentSetup, .supplyDecayClassification,
    .deriveCalibratedPolarization, .supplyPolarizationCalibration,
    .retainGammaFigureFormula,
    .deriveBetaAsymmetry, .supplyBetaObservation,
    .retainBetaFigureFormula,
    .deriveArtifactControls, .supplyControlObservations,
    .retainNullControlFormula,
    .supplyArtifactExclusion, .deriveParityViolation,
    .supplyParityPrediction, .supplyParityInterpretation,
    .deriveParameterEstimate, .supplyParameterCalculation,
    .retainParameterFormula, .deriveSignedCoefficientInference,
    .retainPrecisionScope,
    .deriveDiscreteSymmetryScope, .supplyCouplingCalculation,
    .stateImportedChargeInputs, .supplyChargeCalculation,
    .retainOpenExperimentalScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .parityViolation,
     expectedSteps := parityViolationDependencySteps },
   { claim := .parameterEstimate,
     expectedSteps := parameterEstimateDependencySteps },
   { claim := .signedCoefficientInference,
     expectedSteps := signedCoefficientDependencySteps },
   { claim := .discreteSymmetryScope,
     expectedSteps := discreteSymmetryDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeResultDependencySteps },
   { claim := .gammaFigureFormula,
     expectedSteps :=
       [.retainGammaFigureFormula, .deriveCalibratedPolarization,
        .supplyPolarizationCalibration, .deriveSelectedTest,
        .stateExperimentSetup, .supplyDecayClassification] },
   { claim := .betaFigureFormula,
     expectedSteps :=
       [.retainBetaFigureFormula, .deriveBetaAsymmetry,
        .retainGammaFigureFormula, .deriveCalibratedPolarization,
        .supplyPolarizationCalibration, .deriveSelectedTest,
        .stateExperimentSetup, .supplyDecayClassification,
        .supplyBetaObservation] },
   { claim := .nullControlFormula,
     expectedSteps :=
       [.retainNullControlFormula, .deriveBetaAsymmetry,
        .retainGammaFigureFormula, .deriveCalibratedPolarization,
        .supplyPolarizationCalibration, .deriveSelectedTest,
        .stateExperimentSetup, .supplyDecayClassification,
        .supplyBetaObservation, .supplyControlObservations] },
   { claim := .selectedTest,
     expectedSteps :=
       [.deriveSelectedTest, .stateExperimentSetup, .supplyDecayClassification] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .parityViolation,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .interpretiveInference] },
   { claim := .parameterEstimate,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .controlledApproximation, .openObligation] },
   { claim := .signedCoefficientInference,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .discreteSymmetryScope,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .interpretiveInference, .importedResult, .openObligation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation,
         .interpretiveInference, .controlledApproximation,
         .openObligation, .importedResult] },
   { claim := .gammaFigureFormula,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .betaFigureFormula,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .nullControlFormula,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .selectedTest,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .selectedDecayAndTest, expectedRoutes := [] },
   { route := .polarizationCalibration,
     expectedRoutes := [.selectedDecayAndTest] },
   { route := .betaAsymmetryObservation,
     expectedRoutes := [.polarizationCalibration] },
   { route := .artifactControls,
     expectedRoutes := [.betaAsymmetryObservation] },
   { route := .parityViolation, expectedRoutes := [.artifactControls] },
   { route := .roughParameterEstimate,
     expectedRoutes := [.betaAsymmetryObservation] },
   { route := .discreteSymmetryScope,
     expectedRoutes := [.parityViolation] },
   { route := .completeAssessment,
     expectedRoutes :=
       [.selectedDecayAndTest, .polarizationCalibration,
         .betaAsymmetryObservation, .artifactControls, .parityViolation,
         .roughParameterEstimate, .discreteSymmetryScope] }]

inductive BoundaryId where
  | separatedRecordNotAngularCalibration
  | unequalRecordNotUnequalMean
  | separatedRecordNotExactContrast
  | positiveGammaSignalNotPrintedAnisotropyQuotient
  | coldFieldBranchesNotCommonWarmRate
  | polarizedFigureNotNullControlSpecimens
  | nuclearStateParityNotWeakLawParity
  | directionalAsymmetryNotControlledReflection
  | gammaCalibrationNotBetaMeasurement
  | namedAsymmetryRelationNotPrintedFormula
  | positiveRoughMagnitudesNotDirectionalSigns
  | negativeAsymmetryNotOppositeTensorCouplings
  | roughCoefficientNotExactDetermination
deriving DecidableEq, Repr

open WuExperimentFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .separatedRecordNotAngularCalibration =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.RateRecordInference.NonvacuousRateSeparationAt ⟨0, 0⟩ (2, 3) ∧
          PhysicsLogic.Framework.RateRecordInference.Countermodels.flatAngularLaw.PhysicalSymmetry () () ∧
          PhysicsLogic.Framework.RateRecordInference.Countermodels.flatAngularLaw.ObservableInvariant () ())
        (PhysicsLogic.Framework.RateRecordInference.Countermodels.differentSystemRecord.forwardMean =
            PhysicsLogic.Framework.RateRecordInference.Countermodels.flatAngularLaw.observableValue () false ∧
          PhysicsLogic.Framework.RateRecordInference.Countermodels.differentSystemRecord.reflectedMean =
            PhysicsLogic.Framework.RateRecordInference.Countermodels.flatAngularLaw.observableValue () true)
  | .unequalRecordNotUnequalMean =>
      PaperFidelity.Separates
        ((PhysicsLogic.Framework.RateRecordInference.records
          PhysicsLogic.Framework.RateRecordInference.Countermodels.fluctuationBudget).RecordFiberAt ()
            (1, 0) PhysicsLogic.Framework.RateRecordInference.Countermodels.equalMeansWithFluctuation ∧
          (1 : Real) ≠ 0)
        (PhysicsLogic.Framework.RateRecordInference.NonvacuousRateSeparationAt
          PhysicsLogic.Framework.RateRecordInference.Countermodels.fluctuationBudget (1, 0))
  | .separatedRecordNotExactContrast =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.RateRecordInference.NonvacuousRateSeparationAt
          PhysicsLogic.Framework.RateRecordInference.Countermodels.tightBudget (11 / 10, 19 / 10))
        (∃ value, (PhysicsLogic.Framework.RateRecordInference.records
          PhysicsLogic.Framework.RateRecordInference.Countermodels.tightBudget).RecordDeterminesValueAt ()
            (11 / 10, 19 / 10) value)
  | .positiveGammaSignalNotPrintedAnisotropyQuotient =>
      PaperFidelity.Separates
        (NamedPositiveGammaAnisotropyAt namedGammaSignalWithWrongQuotient)
        (namedGammaSignalWithWrongQuotient.PrintedGammaAnisotropyFigureAt)
  | .coldFieldBranchesNotCommonWarmRate =>
      PaperFidelity.Separates
        (NamedColdFieldAsymmetryAt coldBranchesWithUnequalWarmRates)
        (coldBranchesWithUnequalWarmRates.PrintedBetaFieldReversalFigureAt)
  | .polarizedFigureNotNullControlSpecimens =>
      PaperFidelity.Separates
        (polarizedFigureWithNonNullControls.PrintedGammaAnisotropyFigureAt ∧
          polarizedFigureWithNonNullControls.PrintedBetaFieldReversalFigureAt)
        (polarizedFigureWithNonNullControls.NullUnpolarizedControlReadoutsAt)
  | .nuclearStateParityNotWeakLawParity =>
      PaperFidelity.Separates
        (Countermodels.NuclearStateParityUnchanged
            Countermodels.allowedAsymmetricTransition ∧
          Countermodels.AllowedBetaTransition
            Countermodels.allowedAsymmetricTransition)
        (Countermodels.WeakLawParityInvariant
          Countermodels.allowedAsymmetricTransition)
  | .directionalAsymmetryNotControlledReflection =>
      PaperFidelity.Separates
        (Countermodels.DirectionalAsymmetryObserved
          Countermodels.nonphysicalDirectionalAsymmetry)
        (Countermodels.ControlledWeakLawBreaking
          Countermodels.nonphysicalDirectionalAsymmetry)
  | .gammaCalibrationNotBetaMeasurement =>
      PaperFidelity.Separates
        (Countermodels.GammaAnisotropyCalibratesPolarization
          Countermodels.gammaCalibratedWithoutBetaRun)
        (Countermodels.BetaMeasurementPerformed
          Countermodels.gammaCalibratedWithoutBetaRun)
  | .namedAsymmetryRelationNotPrintedFormula =>
      PaperFidelity.Separates
        (Countermodels.CorrectedAsymmetryInputs
          Countermodels.wrongAsymmetryParameterFormulaModel)
        (Countermodels.realizesPrintedAsymmetryParameterFormula
          Countermodels.wrongAsymmetryParameterFormulaModel)
  | .positiveRoughMagnitudesNotDirectionalSigns =>
      PaperFidelity.Separates
        (Countermodels.HasReportedPositiveCoefficientMagnitudes
            Countermodels.positiveMagnitudesWithWrongDirectionalSigns ∧
          Countermodels.realizesPrintedAsymmetryParameterFormula
            Countermodels.positiveMagnitudesWithWrongDirectionalSigns)
        (Countermodels.HasNegativeDirectionalCoefficientSigns
          Countermodels.positiveMagnitudesWithWrongDirectionalSigns)
  | .negativeAsymmetryNotOppositeTensorCouplings =>
      PaperFidelity.Separates
        (Countermodels.HasObservedNegativeAsymmetryCoefficients
          Countermodels.negativeCoefficientsWithoutTensorSignInference)
        (Countermodels.HasOppositeTensorCouplingSigns
          Countermodels.negativeCoefficientsWithoutTensorSignInference)
  | .roughCoefficientNotExactDetermination =>
      PaperFidelity.Separates
        (Countermodels.RoughCoefficientEstimate
          Countermodels.roughAlphaWithOpenCorrection)
        (Countermodels.ExactCoefficientDetermination
          Countermodels.roughAlphaWithOpenCorrection)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | separatedRecordNotAngularCalibration =>
      have witness := PhysicsLogic.Framework.RateRecordInference.Countermodels.a_separated_record_does_not_calibrate_an_unrelated_angular_law
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | unequalRecordNotUnequalMean =>
      have witness := PhysicsLogic.Framework.RateRecordInference.Countermodels.unequal_recorded_rates_can_have_equal_physical_means
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩
  | separatedRecordNotExactContrast =>
      exact PhysicsLogic.Framework.RateRecordInference.Countermodels.a_separated_record_need_not_identify_the_exact_mean_contrast
  | positiveGammaSignalNotPrintedAnisotropyQuotient =>
      exact positive_gamma_signal_does_not_supply_figure_two_quotient
  | coldFieldBranchesNotCommonWarmRate =>
      exact cold_field_asymmetry_does_not_supply_warm_rate_convergence
  | polarizedFigureNotNullControlSpecimens =>
      obtain ⟨gamma, beta, notControls⟩ :=
        polarized_field_figures_do_not_supply_null_control_specimens
      exact ⟨⟨gamma, beta⟩, notControls⟩
  | nuclearStateParityNotWeakLawParity =>
      obtain ⟨stateParity, allowed, notLaw⟩ :=
        Countermodels.unchanged_nuclear_state_parity_does_not_imply_weak_law_parity
      exact ⟨⟨stateParity, allowed⟩, notLaw⟩
  | directionalAsymmetryNotControlledReflection =>
      exact
        Countermodels.directional_asymmetry_without_physical_classification_does_not_break_law
  | gammaCalibrationNotBetaMeasurement =>
      exact Countermodels.gamma_calibration_does_not_supply_a_beta_measurement
  | namedAsymmetryRelationNotPrintedFormula =>
      exact
        Countermodels.named_asymmetry_parameter_relation_does_not_supply_printed_formula
  | positiveRoughMagnitudesNotDirectionalSigns =>
      obtain ⟨magnitudes, formula, noDirection⟩ :=
        Countermodels.positive_rough_magnitudes_and_printed_formula_do_not_determine_directional_sign
      exact ⟨⟨magnitudes, formula⟩, noDirection⟩
  | negativeAsymmetryNotOppositeTensorCouplings =>
      exact
        Countermodels.negative_asymmetry_coefficients_do_not_supply_tensor_coupling_sign_bridge
  | roughCoefficientNotExactDetermination =>
      exact
        Countermodels.rough_coefficient_estimate_does_not_supply_exact_determination

theorem fidelity_certificate
    {T : Wu1957Types}
    (context : SemanticContext T)
    (selection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selectedDecayAndTest)
    (calibration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polarizationCalibration)
    (observation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .betaAsymmetryObservation)
    (controls : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .artifactControls)
    (parity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityViolation)
    (parameter : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .roughParameterEstimate)
    (symmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .discreteSymmetryScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | selectedDecayAndTest => exact selection
  | polarizationCalibration => exact calibration
  | betaAsymmetryObservation => exact observation
  | artifactControls => exact controls
  | parityViolation => exact parity
  | roughParameterEstimate => exact parameter
  | discreteSymmetryScope => exact symmetry
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.WuEtAl1957
