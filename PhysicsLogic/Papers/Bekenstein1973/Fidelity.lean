import PhysicsLogic.Papers.Bekenstein1973.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bekenstein1973

All original source claims preserve printed Kerr mechanics, inaccessible information, area entropy, the nonexact one-bit coefficient, generalized entropy balance, qualified oscillator/radiation tests, individual quantum accounting, and finite-box heat-engine comparison.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bekenstein1973

open PhysicsLogic.Logic

namespace Fidelity

open BlackHoleEntropyFramework.Countermodels

def mechanicalResultDependencySteps : List StepId :=
  [.interpretMechanicalAnalogy, .stateMechanicalSetup, .supplyMechanicalCalculation,
   .supplyMechanicalInterpretation]

def informationResultDependencySteps : List StepId :=
  [.deriveInformationResult, .interpretMechanicalAnalogy, .stateMechanicalSetup,
   .supplyMechanicalCalculation, .supplyMechanicalInterpretation, .stateInformationSetup,
   .supplyInformationInterpretation]

def equationFourteenFormulaDependencySteps : List StepId :=
  [.retainEquationFourteenFormula, .deriveInformationResult, .interpretMechanicalAnalogy,
   .stateMechanicalSetup, .supplyMechanicalCalculation, .supplyMechanicalInterpretation,
   .stateInformationSetup, .supplyInformationInterpretation, .stateFunctionalFormSetup,
   .supplyMergerDimensionalCalculation, .supplyFunctionalFormInterpretation]

def functionalFormResultDependencySteps : List StepId :=
  [.interpretFunctionalForm, .deriveInformationResult, .interpretMechanicalAnalogy,
   .stateMechanicalSetup, .supplyMechanicalCalculation, .supplyMechanicalInterpretation,
   .stateInformationSetup, .supplyInformationInterpretation, .stateFunctionalFormSetup,
   .supplyMergerDimensionalCalculation, .supplyFunctionalFormInterpretation]

def equationsFifteenSixteenFormulaDependencySteps : List StepId :=
  [.retainEquationsFifteenSixteenFormula, .interpretFunctionalForm, .deriveInformationResult,
   .interpretMechanicalAnalogy, .stateMechanicalSetup, .supplyMechanicalCalculation,
   .supplyMechanicalInterpretation, .stateInformationSetup, .supplyInformationInterpretation,
   .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment]

def coefficientResultDependencySteps : List StepId :=
  [.assessCoefficient, .interpretFunctionalForm, .deriveInformationResult,
   .interpretMechanicalAnalogy, .stateMechanicalSetup, .supplyMechanicalCalculation,
   .supplyMechanicalInterpretation, .stateInformationSetup, .supplyInformationInterpretation,
   .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment]

def equationNineteenFormulaDependencySteps : List StepId :=
  [.retainEquationNineteenFormula, .deriveInformationResult, .interpretMechanicalAnalogy,
   .stateMechanicalSetup, .supplyMechanicalCalculation, .supplyMechanicalInterpretation,
   .stateInformationSetup, .supplyInformationInterpretation, .stateGeneralizedLawSetup,
   .supplyInformationCompensation, .supplyGeneralizedLawInterpretation]

def generalizedLawResultDependencySteps : List StepId :=
  [.interpretGeneralizedLaw, .deriveInformationResult, .interpretMechanicalAnalogy,
   .stateMechanicalSetup, .supplyMechanicalCalculation, .supplyMechanicalInterpretation,
   .stateInformationSetup, .supplyInformationInterpretation, .stateGeneralizedLawSetup,
   .supplyInformationCompensation, .supplyGeneralizedLawInterpretation]

def oscillatorResultDependencySteps : List StepId :=
  [.deriveOscillatorResult, .interpretGeneralizedLaw, .deriveInformationResult,
   .interpretMechanicalAnalogy, .stateMechanicalSetup, .supplyMechanicalCalculation,
   .supplyMechanicalInterpretation, .stateInformationSetup, .supplyInformationInterpretation,
   .stateGeneralizedLawSetup, .supplyInformationCompensation,
   .supplyGeneralizedLawInterpretation, .assessCoefficient, .interpretFunctionalForm,
   .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment, .stateOscillatorSetup,
   .supplyOscillatorCalculation, .supplyOscillatorInterpretation]

def thermalBeamResultDependencySteps : List StepId :=
  [.deriveThermalBeamResult, .interpretGeneralizedLaw, .deriveInformationResult,
   .interpretMechanicalAnalogy, .stateMechanicalSetup, .supplyMechanicalCalculation,
   .supplyMechanicalInterpretation, .stateInformationSetup, .supplyInformationInterpretation,
   .stateGeneralizedLawSetup, .supplyInformationCompensation,
   .supplyGeneralizedLawInterpretation, .assessCoefficient, .interpretFunctionalForm,
   .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment, .stateThermalBeamSetup,
   .supplyThermalBeamCalculation, .supplyThermalBeamInterpretation]

def filteredBeamResultDependencySteps : List StepId :=
  [.assessFilteredBeam, .deriveThermalBeamResult, .interpretGeneralizedLaw,
   .deriveInformationResult, .interpretMechanicalAnalogy, .stateMechanicalSetup,
   .supplyMechanicalCalculation, .supplyMechanicalInterpretation, .stateInformationSetup,
   .supplyInformationInterpretation, .stateGeneralizedLawSetup,
   .supplyInformationCompensation, .supplyGeneralizedLawInterpretation, .assessCoefficient,
   .interpretFunctionalForm, .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment, .stateThermalBeamSetup,
   .supplyThermalBeamCalculation, .supplyThermalBeamInterpretation, .stateFilteredBeamSetup,
   .supplyFilteredBeamCalculation, .supplyFilteredBeamAssessment]

def singleQuantumResultDependencySteps : List StepId :=
  [.deriveSingleQuantumResult, .assessFilteredBeam, .deriveThermalBeamResult,
   .interpretGeneralizedLaw, .deriveInformationResult, .interpretMechanicalAnalogy,
   .stateMechanicalSetup, .supplyMechanicalCalculation, .supplyMechanicalInterpretation,
   .stateInformationSetup, .supplyInformationInterpretation, .stateGeneralizedLawSetup,
   .supplyInformationCompensation, .supplyGeneralizedLawInterpretation, .assessCoefficient,
   .interpretFunctionalForm, .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment, .stateThermalBeamSetup,
   .supplyThermalBeamCalculation, .supplyThermalBeamInterpretation, .stateFilteredBeamSetup,
   .supplyFilteredBeamCalculation, .supplyFilteredBeamAssessment, .stateSingleQuantumSetup,
   .supplySingleQuantumCalculation, .supplySingleQuantumInterpretation]

def gerochResultDependencySteps : List StepId :=
  [.interpretGerochResult, .interpretGeneralizedLaw, .deriveInformationResult,
   .interpretMechanicalAnalogy, .stateMechanicalSetup, .supplyMechanicalCalculation,
   .supplyMechanicalInterpretation, .stateInformationSetup, .supplyInformationInterpretation,
   .stateGeneralizedLawSetup, .supplyInformationCompensation,
   .supplyGeneralizedLawInterpretation, .assessCoefficient, .interpretFunctionalForm,
   .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .stateOneBitSetup, .supplyParticleCaptureCalculation,
   .supplyOneBitMatching, .supplyCoefficientAssessment, .stateGerochSetup,
   .supplyGerochCalculation, .supplyGerochInterpretation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .interpretMechanicalAnalogy, .stateMechanicalSetup,
   .supplyMechanicalCalculation, .supplyMechanicalInterpretation, .deriveInformationResult,
   .stateInformationSetup, .supplyInformationInterpretation, .interpretFunctionalForm,
   .stateFunctionalFormSetup, .supplyMergerDimensionalCalculation,
   .supplyFunctionalFormInterpretation, .assessCoefficient, .stateOneBitSetup,
   .supplyParticleCaptureCalculation, .supplyOneBitMatching, .supplyCoefficientAssessment,
   .interpretGeneralizedLaw, .stateGeneralizedLawSetup, .supplyInformationCompensation,
   .supplyGeneralizedLawInterpretation, .deriveOscillatorResult, .stateOscillatorSetup,
   .supplyOscillatorCalculation, .supplyOscillatorInterpretation, .deriveThermalBeamResult,
   .stateThermalBeamSetup, .supplyThermalBeamCalculation, .supplyThermalBeamInterpretation,
   .assessFilteredBeam, .stateFilteredBeamSetup, .supplyFilteredBeamCalculation,
   .supplyFilteredBeamAssessment, .deriveSingleQuantumResult, .stateSingleQuantumSetup,
   .supplySingleQuantumCalculation, .supplySingleQuantumInterpretation,
   .interpretGerochResult, .stateGerochSetup, .supplyGerochCalculation,
   .supplyGerochInterpretation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .mechanicalSetup, expectedSteps := [.stateMechanicalSetup] },
   { claim := .mechanicalCalculation, expectedSteps := [.supplyMechanicalCalculation] },
   { claim := .mechanicalInterpretation, expectedSteps := [.supplyMechanicalInterpretation] },
   { claim := .mechanicalResult, expectedSteps := mechanicalResultDependencySteps },
   { claim := .informationSetup, expectedSteps := [.stateInformationSetup] },
   { claim := .informationInterpretation, expectedSteps := [.supplyInformationInterpretation] },
   { claim := .informationResult, expectedSteps := informationResultDependencySteps },
   { claim := .functionalFormSetup, expectedSteps := [.stateFunctionalFormSetup] },
   { claim := .mergerDimensionalCalculation, expectedSteps := [.supplyMergerDimensionalCalculation] },
   { claim := .functionalFormInterpretation, expectedSteps := [.supplyFunctionalFormInterpretation] },
   { claim := .equationFourteenFormula, expectedSteps := equationFourteenFormulaDependencySteps },
   { claim := .functionalFormResult, expectedSteps := functionalFormResultDependencySteps },
   { claim := .oneBitSetup, expectedSteps := [.stateOneBitSetup] },
   { claim := .particleCaptureCalculation, expectedSteps := [.supplyParticleCaptureCalculation] },
   { claim := .oneBitMatchingCalculation, expectedSteps := [.supplyOneBitMatching] },
   { claim := .equationsFifteenSixteenFormula, expectedSteps := equationsFifteenSixteenFormulaDependencySteps },
   { claim := .coefficientAssessment, expectedSteps := [.supplyCoefficientAssessment] },
   { claim := .coefficientResult, expectedSteps := coefficientResultDependencySteps },
   { claim := .generalizedLawSetup, expectedSteps := [.stateGeneralizedLawSetup] },
   { claim := .informationCompensationCalculation, expectedSteps := [.supplyInformationCompensation] },
   { claim := .generalizedLawInterpretation, expectedSteps := [.supplyGeneralizedLawInterpretation] },
   { claim := .equationNineteenFormula, expectedSteps := equationNineteenFormulaDependencySteps },
   { claim := .generalizedLawResult, expectedSteps := generalizedLawResultDependencySteps },
   { claim := .oscillatorSetup, expectedSteps := [.stateOscillatorSetup] },
   { claim := .oscillatorCalculation, expectedSteps := [.supplyOscillatorCalculation] },
   { claim := .oscillatorInterpretation, expectedSteps := [.supplyOscillatorInterpretation] },
   { claim := .oscillatorResult, expectedSteps := oscillatorResultDependencySteps },
   { claim := .thermalBeamSetup, expectedSteps := [.stateThermalBeamSetup] },
   { claim := .thermalBeamCalculation, expectedSteps := [.supplyThermalBeamCalculation] },
   { claim := .thermalBeamInterpretation, expectedSteps := [.supplyThermalBeamInterpretation] },
   { claim := .thermalBeamResult, expectedSteps := thermalBeamResultDependencySteps },
   { claim := .filteredBeamSetup, expectedSteps := [.stateFilteredBeamSetup] },
   { claim := .filteredBeamCalculation, expectedSteps := [.supplyFilteredBeamCalculation] },
   { claim := .filteredBeamAssessment, expectedSteps := [.supplyFilteredBeamAssessment] },
   { claim := .filteredBeamResult, expectedSteps := filteredBeamResultDependencySteps },
   { claim := .singleQuantumSetup, expectedSteps := [.stateSingleQuantumSetup] },
   { claim := .singleQuantumCalculation, expectedSteps := [.supplySingleQuantumCalculation] },
   { claim := .singleQuantumInterpretation, expectedSteps := [.supplySingleQuantumInterpretation] },
   { claim := .singleQuantumResult, expectedSteps := singleQuantumResultDependencySteps },
   { claim := .gerochSetup, expectedSteps := [.stateGerochSetup] },
   { claim := .gerochCalculation, expectedSteps := [.supplyGerochCalculation] },
   { claim := .gerochInterpretation, expectedSteps := [.supplyGerochInterpretation] },
   { claim := .gerochResult, expectedSteps := gerochResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .mechanicalSetup,
     expectedStatuses := [.importedResult] },
   { claim := .mechanicalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .mechanicalInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .mechanicalResult,
     expectedStatuses := [.interpretiveInference, .importedResult, .deferredCalculation] },
   { claim := .informationSetup,
     expectedStatuses := [.definition] },
   { claim := .informationInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .informationResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition] },
   { claim := .functionalFormSetup,
     expectedStatuses := [.definition] },
   { claim := .mergerDimensionalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .functionalFormInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .equationFourteenFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition] },
   { claim := .functionalFormResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .importedResult, .deferredCalculation, .definition] },
   { claim := .oneBitSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .particleCaptureCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .oneBitMatchingCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .equationsFifteenSixteenFormula,
     expectedStatuses := [.controlledApproximation, .interpretiveInference, .paperDerivation, .importedResult, .deferredCalculation, .definition] },
   { claim := .coefficientAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .coefficientResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .importedResult, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .generalizedLawSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .informationCompensationCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .generalizedLawInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .equationNineteenFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .physicalPrinciple] },
   { claim := .generalizedLawResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .physicalPrinciple] },
   { claim := .oscillatorSetup,
     expectedStatuses := [.definition] },
   { claim := .oscillatorCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .oscillatorInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .oscillatorResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .physicalPrinciple, .controlledApproximation] },
   { claim := .thermalBeamSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .thermalBeamCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .thermalBeamInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .thermalBeamResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .physicalPrinciple, .controlledApproximation] },
   { claim := .filteredBeamSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .filteredBeamCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .filteredBeamAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .filteredBeamResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .importedResult, .deferredCalculation, .definition, .physicalPrinciple, .controlledApproximation] },
   { claim := .singleQuantumSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .singleQuantumCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .singleQuantumInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .singleQuantumResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .physicalPrinciple, .controlledApproximation] },
   { claim := .gerochSetup,
     expectedStatuses := [.definition] },
   { claim := .gerochCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .gerochInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .gerochResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .physicalPrinciple, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .importedResult, .deferredCalculation, .definition, .controlledApproximation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .mechanicalAnalogy, expectedRoutes := [] },
   { route := .informationEntropy, expectedRoutes := [.mechanicalAnalogy] },
   { route := .areaEntropyFunctionalForm, expectedRoutes := [.informationEntropy] },
   { route := .oneBitCoefficient, expectedRoutes := [.areaEntropyFunctionalForm] },
   { route := .generalizedSecondLaw, expectedRoutes := [.informationEntropy] },
   { route := .oscillatorTest, expectedRoutes := [.generalizedSecondLaw, .oneBitCoefficient] },
   { route := .thermalBeamTest, expectedRoutes := [.generalizedSecondLaw, .oneBitCoefficient] },
   { route := .filteredBeamFluctuationResolution, expectedRoutes := [.thermalBeamTest] },
   { route := .individualQuantumTest, expectedRoutes := [.filteredBeamFluctuationResolution] },
   { route := .gerochEngine, expectedRoutes := [.generalizedSecondLaw, .oneBitCoefficient] },
   { route := .completeScopedResult, expectedRoutes := [.mechanicalAnalogy, .informationEntropy, .areaEntropyFunctionalForm, .oneBitCoefficient, .generalizedSecondLaw, .oscillatorTest, .thermalBeamTest, .filteredBeamFluctuationResolution, .individualQuantumTest, .gerochEngine] }]

inductive BoundaryId where
  | namedKerrMechanicsNotPrintedEquations
  | namedEntropyNotAreaFormula
  | namedEntropyNotMinimumAreaFormula
  | namedEntropyNotSemiclassicalCoefficientFormula
  | namedEntropyNotGeneralizedBalanceFormula
  | classicalAreaIncreaseNotThermodynamicIdentification
  | inaccessibleInformationNotUniqueAreaCoefficient
  | characteristicTemperatureNotThermalRadiation
  | apparentContinuumViolationNotValidStatisticalRegime
  | subunitEfficiencyNotReversibleEngineComparison
  | vacuousEntropyCalculationNotProcessSetup
  | numericalEntropyNondecreaseNotStatisticalSecondLaw
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedKerrMechanicsNotPrintedEquations =>
      PaperFidelity.Separates
        (KerrMechanicalFormulaReadout.Countermodels.NamedKerrMechanicalOutputsAt KerrMechanicalFormulaReadout.Countermodels.wrongNamedKerrMechanicalOutputs)
        (KerrMechanicalFormulaReadout.Countermodels.wrongNamedKerrMechanicalOutputs.SourceFormulaAt)
  | .namedEntropyNotAreaFormula =>
      PaperFidelity.Separates
        (EntropyFormulaReadout.Countermodels.NamedEntropyOutputsAt EntropyFormulaReadout.Countermodels.zeroNamedOutputs)
        (EntropyFormulaReadout.Countermodels.zeroNamedOutputs.EquationFourteenAreaEntropyAt)
  | .namedEntropyNotMinimumAreaFormula =>
      PaperFidelity.Separates
        (EntropyFormulaReadout.Countermodels.NamedEntropyOutputsAt EntropyFormulaReadout.Countermodels.zeroNamedOutputs)
        (EntropyFormulaReadout.Countermodels.zeroNamedOutputs.EquationFifteenMinimumAreaIncreaseAt)
  | .namedEntropyNotSemiclassicalCoefficientFormula =>
      PaperFidelity.Separates
        (EntropyFormulaReadout.Countermodels.NamedEntropyOutputsAt EntropyFormulaReadout.Countermodels.zeroNamedOutputs)
        (EntropyFormulaReadout.Countermodels.zeroNamedOutputs.EquationSixteenSemiclassicalEntropyAt)
  | .namedEntropyNotGeneralizedBalanceFormula =>
      PaperFidelity.Separates
        (EntropyFormulaReadout.Countermodels.NamedEntropyOutputsAt EntropyFormulaReadout.Countermodels.zeroNamedOutputs)
        (EntropyFormulaReadout.Countermodels.zeroNamedOutputs.EquationNineteenGeneralizedEntropyBalanceAt)
  | .classicalAreaIncreaseNotThermodynamicIdentification =>
      PaperFidelity.Separates
        (classicalAreaIncreaseWithoutEntropyIdentification.HasClassicalAreaIncrease)
        (classicalAreaIncreaseWithoutEntropyIdentification.HasThermodynamicAreaEntropy)
  | .inaccessibleInformationNotUniqueAreaCoefficient =>
      PaperFidelity.Separates
        (inaccessibleInformationWithoutUniqueCoefficient.HasInaccessibleFormationInformation)
        (inaccessibleInformationWithoutUniqueCoefficient.HasUniqueAreaCoefficient)
  | .characteristicTemperatureNotThermalRadiation =>
      PaperFidelity.Separates
        (characteristicTemperatureWithoutRadiation.HasCharacteristicTemperature)
        (characteristicTemperatureWithoutRadiation.HasThermalRadiation)
  | .apparentContinuumViolationNotValidStatisticalRegime =>
      PaperFidelity.Separates
        (apparentContinuousViolationOutsideStatisticalRegime.HasApparentContinuousViolation)
        (apparentContinuousViolationOutsideStatisticalRegime.HasApplicableContinuousRegime)
  | .subunitEfficiencyNotReversibleEngineComparison =>
      PaperFidelity.Separates
        (subunitEngineWithoutReversibleComparison.HasSubunitEngineEfficiency)
        (subunitEngineWithoutReversibleComparison.HasKelvinSafeReversibleComparison)
  | .vacuousEntropyCalculationNotProcessSetup =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.vacuousCompensationContext.CompensationCalculationAt PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.vacuousCompensationModel)
        (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.vacuousCompensationContext.SelectedProcessSetupAt PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.vacuousCompensationModel)
  | .numericalEntropyNondecreaseNotStatisticalSecondLaw =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.selectedSemanticsModel.GeneralizedEntropyNondecrease)
        ((PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.selectedSemanticsModel.toStatisticalEntropyChangeContext).NonvacuousStatisticalSecondLawAt PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.selectedSemanticsModel.process ())

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedKerrMechanicsNotPrintedEquations =>
      have witness := KerrMechanicalFormulaReadout.Countermodels.named_kerr_mechanical_outputs_do_not_supply_equations_one_through_nine
      exact ⟨witness.1, witness.2.2⟩
  | namedEntropyNotAreaFormula =>
      have witness := EntropyFormulaReadout.Countermodels.named_entropy_outputs_do_not_supply_equations_fourteen_fifteen_sixteen_and_nineteen
      exact ⟨witness.1, witness.2.1⟩
  | namedEntropyNotMinimumAreaFormula =>
      have witness := EntropyFormulaReadout.Countermodels.named_entropy_outputs_do_not_supply_equations_fourteen_fifteen_sixteen_and_nineteen
      exact ⟨witness.1, witness.2.2.1⟩
  | namedEntropyNotSemiclassicalCoefficientFormula =>
      have witness := EntropyFormulaReadout.Countermodels.named_entropy_outputs_do_not_supply_equations_fourteen_fifteen_sixteen_and_nineteen
      exact ⟨witness.1, witness.2.2.2.1⟩
  | namedEntropyNotGeneralizedBalanceFormula =>
      have witness := EntropyFormulaReadout.Countermodels.named_entropy_outputs_do_not_supply_equations_fourteen_fifteen_sixteen_and_nineteen
      exact ⟨witness.1, witness.2.2.2.2⟩
  | classicalAreaIncreaseNotThermodynamicIdentification =>
      exact classical_area_increase_does_not_identify_thermodynamic_entropy
  | inaccessibleInformationNotUniqueAreaCoefficient =>
      exact information_inaccessibility_does_not_fix_the_area_coefficient
  | characteristicTemperatureNotThermalRadiation =>
      exact a_characteristic_temperature_is_not_a_radiation_temperature
  | apparentContinuumViolationNotValidStatisticalRegime =>
      exact an_apparent_continuous_violation_outside_its_regime_is_not_a_counterexample
  | subunitEfficiencyNotReversibleEngineComparison =>
      exact subunit_efficiency_requires_a_comparison_before_it_blocks_a_heat_engine
  | vacuousEntropyCalculationNotProcessSetup =>
      have witness := PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.implication_valued_calculation_without_setup_is_not_directly_nonvacuous
      exact ⟨witness.1, witness.2.1⟩
  | numericalEntropyNondecreaseNotStatisticalSecondLaw =>
      have witness := PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.Countermodels.numerical_nondecrease_without_process_semantics_does_not_realize_statistical_second_law
      exact ⟨witness.2.1, witness.2.2⟩

theorem fidelity_certificate
    {T : BekensteinTypes}
    (context : SemanticContext T)
    (mechanicalAnalogy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mechanicalAnalogy)
    (informationEntropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .informationEntropy)
    (areaEntropyFunctionalForm : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .areaEntropyFunctionalForm)
    (oneBitCoefficient : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneBitCoefficient)
    (generalizedSecondLaw : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedSecondLaw)
    (oscillatorTest : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oscillatorTest)
    (thermalBeamTest : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalBeamTest)
    (filteredBeamFluctuationResolution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .filteredBeamFluctuationResolution)
    (individualQuantumTest : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .individualQuantumTest)
    (gerochEngine : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gerochEngine)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | mechanicalAnalogy => exact mechanicalAnalogy
  | informationEntropy => exact informationEntropy
  | areaEntropyFunctionalForm => exact areaEntropyFunctionalForm
  | oneBitCoefficient => exact oneBitCoefficient
  | generalizedSecondLaw => exact generalizedSecondLaw
  | oscillatorTest => exact oscillatorTest
  | thermalBeamTest => exact thermalBeamTest
  | filteredBeamFluctuationResolution => exact filteredBeamFluctuationResolution
  | individualQuantumTest => exact individualQuantumTest
  | gerochEngine => exact gerochEngine
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.Bekenstein1973

