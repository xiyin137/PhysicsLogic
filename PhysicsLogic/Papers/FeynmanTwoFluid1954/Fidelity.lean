import PhysicsLogic.Papers.FeynmanTwoFluid1954.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Feynman's 1954 Helium Argument

The variational energy remains an upper bound, thermodynamic and moving-fluid
labels do not replace their printed formulas, and implication-valued
calculations do not establish physical outputs when their inputs are absent.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanTwoFluid1954

open PhysicsLogic.Logic

namespace Fidelity

def variationalSpectrumDependencySteps : List StepId :=
  [.deriveVariationalSpectrum, .stateExcitedStateAnsatz,
    .calculateVariationalSpectrum]

def phononRotonDependencySteps : List StepId :=
  [.derivePhononRotonInterpretation] ++
    variationalSpectrumDependencySteps ++ [.calculateSpectrumInterpretation]

def diluteExcitationDependencySteps : List StepId :=
  [.deriveDiluteExcitationPicture] ++ phononRotonDependencySteps ++
    [.calculateMultipleExcitations]

def lowTemperatureDependencySteps : List StepId :=
  [.deriveLowTemperatureThermodynamics] ++
    diluteExcitationDependencySteps ++ [.calculateThermodynamics]

def printedThermodynamicFormulaDependencySteps : List StepId :=
  [.retainThermodynamicFormulaPackage] ++ lowTemperatureDependencySteps

def twoFluidDependencySteps : List StepId :=
  [.deriveTwoFluidDescription] ++ lowTemperatureDependencySteps ++
    [.calculateMovingFluid]

def printedMovingFluidFormulaDependencySteps : List StepId :=
  [.retainMovingFluidFormulaPackage] ++ twoFluidDependencySteps

def backflowObligationDependencySteps : List StepId :=
  [.deriveNeedForBackflow] ++ twoFluidDependencySteps ++
    [.diagnoseCurrentConservation]

def impurityEstimateDependencySteps : List StepId :=
  [.deriveImpurityMass, .stateImpurityTrial, .calculateImpurityMass]

def completeQualifiedArgumentDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveVariationalSpectrum,
    .stateExcitedStateAnsatz, .calculateVariationalSpectrum,
    .derivePhononRotonInterpretation, .calculateSpectrumInterpretation,
    .deriveDiluteExcitationPicture, .calculateMultipleExcitations,
    .deriveLowTemperatureThermodynamics, .calculateThermodynamics,
    .deriveTwoFluidDescription, .calculateMovingFluid,
    .deriveNeedForBackflow, .diagnoseCurrentConservation,
    .deriveImpurityMass, .stateImpurityTrial, .calculateImpurityMass,
    .retainQualifiedScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .ansatz, expectedSteps := [.stateExcitedStateAnsatz] },
   { claim := .variationalCalculation,
     expectedSteps := [.calculateVariationalSpectrum] },
   { claim := .variationalSpectrum,
     expectedSteps := variationalSpectrumDependencySteps },
   { claim := .spectrumInterpretation,
     expectedSteps := [.calculateSpectrumInterpretation] },
   { claim := .phononRotonResult,
     expectedSteps := phononRotonDependencySteps },
   { claim := .multipleCalculation,
     expectedSteps := [.calculateMultipleExcitations] },
   { claim := .dilutePicture,
     expectedSteps := diluteExcitationDependencySteps },
   { claim := .thermodynamicCalculation,
     expectedSteps := [.calculateThermodynamics] },
   { claim := .thermodynamicResult,
     expectedSteps := lowTemperatureDependencySteps },
   { claim := .thermodynamicFormula,
     expectedSteps := printedThermodynamicFormulaDependencySteps },
   { claim := .movingFluidCalculation,
     expectedSteps := [.calculateMovingFluid] },
   { claim := .twoFluidResult, expectedSteps := twoFluidDependencySteps },
   { claim := .movingFluidFormula,
     expectedSteps := printedMovingFluidFormulaDependencySteps },
   { claim := .currentDiagnosis,
     expectedSteps := [.diagnoseCurrentConservation] },
   { claim := .backflowResult,
     expectedSteps := backflowObligationDependencySteps },
   { claim := .impuritySetup, expectedSteps := [.stateImpurityTrial] },
   { claim := .impurityCalculation,
     expectedSteps := [.calculateImpurityMass] },
   { claim := .impurityResult,
     expectedSteps := impurityEstimateDependencySteps },
   { claim := .scope, expectedSteps := [.retainQualifiedScope] },
   { claim := .completeResult,
     expectedSteps := completeQualifiedArgumentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .ansatz, expectedStatuses := [.physicalPrinciple] },
   { claim := .variationalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .variationalSpectrum,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .spectrumInterpretation,
     expectedStatuses := [.paperDerivation] },
   { claim := .phononRotonResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple] },
   { claim := .multipleCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dilutePicture,
     expectedStatuses := [.controlledApproximation, .interpretiveInference,
       .paperDerivation, .physicalPrinciple] },
   { claim := .thermodynamicCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .thermodynamicResult,
     expectedStatuses := [.controlledApproximation, .interpretiveInference,
       .paperDerivation, .physicalPrinciple] },
   { claim := .thermodynamicFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .interpretiveInference, .physicalPrinciple] },
   { claim := .movingFluidCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .twoFluidResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation,
       .paperDerivation, .physicalPrinciple] },
   { claim := .movingFluidFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .controlledApproximation, .physicalPrinciple] },
   { claim := .currentDiagnosis,
     expectedStatuses := [.paperDerivation] },
   { claim := .backflowResult,
     expectedStatuses := [.openObligation, .interpretiveInference,
       .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .impuritySetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .impurityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .impurityResult,
     expectedStatuses := [.controlledApproximation] },
   { claim := .scope, expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .variationalSpectrum, expectedRoutes := [] },
   { route := .phononRotonInterpretation,
     expectedRoutes := [.variationalSpectrum] },
   { route := .multipleExcitations,
     expectedRoutes := [.phononRotonInterpretation] },
   { route := .lowTemperatureThermodynamics,
     expectedRoutes := [.multipleExcitations] },
   { route := .twoFluidDescription,
     expectedRoutes := [.lowTemperatureThermodynamics] },
   { route := .currentConservationAndBackflow,
     expectedRoutes := [.twoFluidDescription] },
   { route := .impurityEffectiveMass, expectedRoutes := [] },
   { route := .qualifiedScope, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.variationalSpectrum, .phononRotonInterpretation,
       .multipleExcitations, .lowTemperatureThermodynamics,
       .twoFluidDescription, .currentConservationAndBackflow,
       .impurityEffectiveMass, .qualifiedScope] }]

inductive BoundaryId where
  | variationalBoundNotExactSectorEnergy
  | namedThermodynamicsNotPrintedEquations
  | namedTwoFluidResultNotPrintedEquations
  | printedNormalDensityNotBoseCurrentResponse
  | boseCurrentResponseNotLiteralNormalDensity
  | variationalCalculationNotExcitedStateSetup
  | variationalCalculationNotEstablishedSpectrum
  | spectrumCalculationNotPhononRotonInterpretation
  | diluteCalculationNotDiluteExcitationPicture
  | thermodynamicCalculationNotLowTemperatureResult
  | movingFluidCalculationNotTwoFluidDescription
  | currentDiagnosisNotEstablishedBackflow
  | impurityCalculationNotTrialState
  | impurityCalculationNotMassEstimate
  | allVacuousCalculationsNotCompletePhysics
deriving DecidableEq, Repr

open AtomicTwoFluidFramework.Countermodels
open MovingFluidFormulaReadout.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .variationalBoundNotExactSectorEnergy =>
      PaperFidelity.Separates
        (isVariationalUpperBound strictVariationalUpperBoundReport)
        (isExactSectorEnergy strictVariationalUpperBoundReport)
  | .namedThermodynamicsNotPrintedEquations =>
      PaperFidelity.Separates
        (ThermodynamicFormulaReadout.Countermodels.NamedThermodynamicOutputAt
          ThermodynamicFormulaReadout.Countermodels.wrongNamedThermodynamicFormulaReadout)
        ThermodynamicFormulaReadout.Countermodels.wrongNamedThermodynamicFormulaReadout.SourceFormulaAt
  | .namedTwoFluidResultNotPrintedEquations =>
      PaperFidelity.Separates
        (MovingFluidFormulaReadout.Countermodels.NamedTwoFluidOutputAt
          MovingFluidFormulaReadout.Countermodels.wrongNamedMovingFluidFormulaReadout)
        MovingFluidFormulaReadout.Countermodels.wrongNamedMovingFluidFormulaReadout.SourceFormulaAt
  | .printedNormalDensityNotBoseCurrentResponse =>
      PaperFidelity.Separates
        (literalMovingReadout.SourceFormulaAt /\
          literalMovingReadout.BoseResponseRepresentsSourceDataAt
            BoseCurrentResponseReadout.Countermodels.sixModeResponse /\
          BoseCurrentResponseReadout.Countermodels.sixModeResponse.NonvacuousResponseInputsAt)
        (HasDerivAt (BoseCurrentResponseReadout.Countermodels.sixModeResponse.currentValueAt 0 0)
          literalMovingReadout.normalDensityValue 0)
  | .boseCurrentResponseNotLiteralNormalDensity =>
      PaperFidelity.Separates
        (actualResponseMovingReadout.EquationFortyOneMovingDistributionAt /\
          actualResponseMovingReadout.EquationFortyThreeCurrentSplitAt /\
          ∀ axis, HasDerivAt
            (BoseCurrentResponseReadout.Countermodels.sixModeResponse.currentValueAt axis axis)
            actualResponseMovingReadout.normalDensityValue 0)
        actualResponseMovingReadout.EquationFortyTwoNormalDensityAt
  | .variationalCalculationNotExcitedStateSetup =>
      PaperFidelity.Separates
        (FeynmanVariationalCalculationAt missingTwoFluidRoute)
        (HasExcitedStateAnsatzAt missingTwoFluidRoute)
  | .variationalCalculationNotEstablishedSpectrum =>
      PaperFidelity.Separates
        (FeynmanVariationalCalculationAt missingTwoFluidRoute)
        (HasEstablishedVariationalSpectrumAt missingTwoFluidRoute)
  | .spectrumCalculationNotPhononRotonInterpretation =>
      PaperFidelity.Separates
        (SpectrumInterpretationCalculationAt missingTwoFluidRoute)
        (HasPhononRotonInterpretationResultAt missingTwoFluidRoute)
  | .diluteCalculationNotDiluteExcitationPicture =>
      PaperFidelity.Separates
        (MultipleExcitationCalculationAt missingTwoFluidRoute)
        (HasDiluteExcitationResultAt missingTwoFluidRoute)
  | .thermodynamicCalculationNotLowTemperatureResult =>
      PaperFidelity.Separates
        (ThermodynamicCalculationAt missingTwoFluidRoute)
        (HasLowTemperatureThermodynamicsResultAt missingTwoFluidRoute)
  | .movingFluidCalculationNotTwoFluidDescription =>
      PaperFidelity.Separates
        (MovingFluidCalculationAt missingTwoFluidRoute)
        (HasTwoFluidDescriptionResultAt missingTwoFluidRoute)
  | .currentDiagnosisNotEstablishedBackflow =>
      PaperFidelity.Separates
        (CurrentConservationDiagnosisAt missingTwoFluidRoute)
        (HasNeedForBackflowResultAt missingTwoFluidRoute)
  | .impurityCalculationNotTrialState =>
      PaperFidelity.Separates
        (ImpurityCalculationAt missingTwoFluidRoute)
        (HasImpurityTrialAt missingTwoFluidRoute)
  | .impurityCalculationNotMassEstimate =>
      PaperFidelity.Separates
        (ImpurityCalculationAt missingTwoFluidRoute)
        (HasImpurityMassEstimateResultAt missingTwoFluidRoute)
  | .allVacuousCalculationsNotCompletePhysics =>
      PaperFidelity.Separates
        (FeynmanVariationalCalculationAt missingTwoFluidRoute ∧
          SpectrumInterpretationCalculationAt missingTwoFluidRoute ∧
          MultipleExcitationCalculationAt missingTwoFluidRoute ∧
          ThermodynamicCalculationAt missingTwoFluidRoute ∧
          MovingFluidCalculationAt missingTwoFluidRoute ∧
          CurrentConservationDiagnosisAt missingTwoFluidRoute ∧
          ImpurityCalculationAt missingTwoFluidRoute)
        (HasCompleteScopedResultAt missingTwoFluidRoute)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 22000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  obtain ⟨variational, spectrum, multiple, thermodynamics,
    movingFluid, current, impurity, noAnsatz, _noVariationalResult,
    noPhononRoton, noDilute, noThermodynamics, noTwoFluid,
    noBackflow, noImpurityTrial, noImpurityMass, noEstablishedVariational,
    _noEstablishedTwoFluid, _noEstablishedImpurity, noComplete⟩ :=
    vacuous_feynman_calculations_do_not_establish_the_physics
  cases boundary with
  | variationalBoundNotExactSectorEnergy =>
      exact variational_upper_bound_does_not_supply_exact_sector_energy_value
  | namedThermodynamicsNotPrintedEquations =>
      exact
        ThermodynamicFormulaReadout.Countermodels.named_thermodynamics_does_not_supply_equations_twenty_five_and_twenty_six
  | namedTwoFluidResultNotPrintedEquations =>
      exact
        MovingFluidFormulaReadout.Countermodels.named_two_fluid_output_does_not_supply_equations_thirty_nine_through_forty_three
  | printedNormalDensityNotBoseCurrentResponse =>
      exact a_literal_source_package_does_not_validate_its_density_response
  | boseCurrentResponseNotLiteralNormalDensity =>
      exact the_actual_current_response_does_not_reproduce_literal_equation_forty_two
  | variationalCalculationNotExcitedStateSetup =>
      exact ⟨variational, noAnsatz⟩
  | variationalCalculationNotEstablishedSpectrum =>
      exact ⟨variational, noEstablishedVariational⟩
  | spectrumCalculationNotPhononRotonInterpretation =>
      exact ⟨spectrum, noPhononRoton⟩
  | diluteCalculationNotDiluteExcitationPicture =>
      exact ⟨multiple, noDilute⟩
  | thermodynamicCalculationNotLowTemperatureResult =>
      exact ⟨thermodynamics, noThermodynamics⟩
  | movingFluidCalculationNotTwoFluidDescription =>
      exact ⟨movingFluid, noTwoFluid⟩
  | currentDiagnosisNotEstablishedBackflow =>
      exact ⟨current, noBackflow⟩
  | impurityCalculationNotTrialState =>
      exact ⟨impurity, noImpurityTrial⟩
  | impurityCalculationNotMassEstimate =>
      exact ⟨impurity, noImpurityMass⟩
  | allVacuousCalculationsNotCompletePhysics =>
      exact ⟨⟨variational, spectrum, multiple, thermodynamics,
        movingFluid, current, impurity⟩, noComplete⟩

theorem fidelity_certificate
    {T : FeynmanTypes}
    (context : SemanticContext T)
    (variational : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalSpectrum)
    (phononRoton : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phononRotonInterpretation)
    (multiple : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multipleExcitations)
    (thermodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowTemperatureThermodynamics)
    (twoFluid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoFluidDescription)
    (backflow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .currentConservationAndBackflow)
    (impurity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .impurityEffectiveMass)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | variationalSpectrum => exact variational
  | phononRotonInterpretation => exact phononRoton
  | multipleExcitations => exact multiple
  | lowTemperatureThermodynamics => exact thermodynamics
  | twoFluidDescription => exact twoFluid
  | currentConservationAndBackflow => exact backflow
  | impurityEffectiveMass => exact impurity
  | qualifiedScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.FeynmanTwoFluid1954
