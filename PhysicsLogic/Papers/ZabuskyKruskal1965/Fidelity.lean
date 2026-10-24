import PhysicsLogic.Papers.ZabuskyKruskal1965.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ZabuskyKruskal1965

All original source claims preserve the printed nonlinear-dispersive KdV
equation, the period-two cosine initial condition, the isolated pulse profile,
interacting pulse-train identification, unresolved close encounters, exact
momentum versus five-significant-figure energy control, approximate profile
recurrence, and unproved asymptotic nonthermalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ZabuskyKruskal1965

open PhysicsLogic.Logic

namespace Fidelity

open KdVFramework.Countermodels
open KdVFramework.Countermodels.ReducedZKNumericalEvidenceReadout

def isolatedFormulaDependencySteps : List StepId :=
  [.deriveIsolatedFormula, .stateIsolatedSetup, .supplyIsolatedCalculation,
   .retainEvolutionEquation, .statePhysicalSetup]

def isolatedResultDependencySteps : List StepId :=
  [.deriveIsolatedResult, .stateIsolatedSetup, .supplyIsolatedCalculation,
   .retainEvolutionEquation, .statePhysicalSetup,
   .deriveIsolatedFormula, .stateIsolatedInterpretation]

def validatedRunDependencySteps : List StepId :=
  [.establishValidatedRun, .stateNumericalProtocol, .supplyValidationCalculation,
   .retainInitialCondition, .stateReliabilityBridge]

def formationResultDependencySteps : List StepId :=
  [.deriveFormationResult, .deriveIsolatedResult, .stateIsolatedSetup,
   .supplyIsolatedCalculation, .retainEvolutionEquation, .statePhysicalSetup,
   .deriveIsolatedFormula, .stateIsolatedInterpretation,
   .establishValidatedRun, .stateNumericalProtocol, .supplyValidationCalculation,
   .retainInitialCondition, .stateReliabilityBridge,
   .supplyFormationCalculation, .stateIdentificationBridge]

def interactionResultDependencySteps : List StepId :=
  [.deriveInteractionResult, .establishValidatedRun, .stateNumericalProtocol,
   .supplyValidationCalculation, .retainInitialCondition, .stateReliabilityBridge,
   .deriveFormationResult,
   .deriveIsolatedResult, .stateIsolatedSetup, .supplyIsolatedCalculation,
   .retainEvolutionEquation, .statePhysicalSetup,
   .deriveIsolatedFormula, .stateIsolatedInterpretation,
   .supplyFormationCalculation,
   .stateIdentificationBridge, .supplyInteractionCalculation, .retainUnresolvedInteraction]

def recurrenceResultDependencySteps : List StepId :=
  [.deriveRecurrenceResult, .establishValidatedRun, .stateNumericalProtocol,
   .supplyValidationCalculation, .retainInitialCondition, .stateReliabilityBridge,
   .deriveFormationResult,
   .deriveIsolatedResult, .stateIsolatedSetup, .supplyIsolatedCalculation,
   .retainEvolutionEquation, .statePhysicalSetup,
   .deriveIsolatedFormula, .stateIsolatedInterpretation,
   .supplyFormationCalculation,
   .stateIdentificationBridge, .deriveInteractionResult, .supplyInteractionCalculation,
   .retainUnresolvedInteraction, .supplyFocusingCalculation, .stateRecurrenceBridge,
   .statePositiveTime]

def thermalizationExpectationDependencySteps : List StepId :=
  [.deriveThermalizationExpectation, .deriveInteractionResult, .establishValidatedRun,
   .stateNumericalProtocol, .supplyValidationCalculation, .retainInitialCondition,
   .stateReliabilityBridge,
   .deriveFormationResult, .deriveIsolatedResult, .stateIsolatedSetup,
   .supplyIsolatedCalculation, .retainEvolutionEquation, .statePhysicalSetup,
   .deriveIsolatedFormula, .stateIsolatedInterpretation,
   .supplyFormationCalculation, .stateIdentificationBridge, .supplyInteractionCalculation,
   .retainUnresolvedInteraction, .deriveRecurrenceResult, .supplyFocusingCalculation,
   .stateRecurrenceBridge, .statePositiveTime, .stateThermalizationInterpretation]

def qualifiedConclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveFormationResult, .deriveIsolatedResult,
   .stateIsolatedSetup, .supplyIsolatedCalculation,
   .retainEvolutionEquation, .statePhysicalSetup, .deriveIsolatedFormula,
   .stateIsolatedInterpretation, .establishValidatedRun, .stateNumericalProtocol,
   .supplyValidationCalculation, .retainInitialCondition,
   .stateReliabilityBridge, .supplyFormationCalculation,
   .stateIdentificationBridge, .deriveInteractionResult, .supplyInteractionCalculation,
   .retainUnresolvedInteraction, .deriveRecurrenceResult, .supplyFocusingCalculation,
   .stateRecurrenceBridge, .statePositiveTime, .deriveThermalizationExpectation,
   .stateThermalizationInterpretation, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .physicalSetup, expectedSteps := [.statePhysicalSetup] },
   { claim := .evolutionEquation,
     expectedSteps := [.retainEvolutionEquation, .statePhysicalSetup] },
   { claim := .isolatedSetup, expectedSteps := [.stateIsolatedSetup] },
   { claim := .isolatedCalculation, expectedSteps := [.supplyIsolatedCalculation] },
   { claim := .isolatedFormula, expectedSteps := isolatedFormulaDependencySteps },
   { claim := .isolatedInterpretation, expectedSteps := [.stateIsolatedInterpretation] },
   { claim := .isolatedResult, expectedSteps := isolatedResultDependencySteps },
   { claim := .protocol, expectedSteps := [.stateNumericalProtocol] },
   { claim := .initialCondition,
     expectedSteps := [.retainInitialCondition, .stateNumericalProtocol] },
   { claim := .validation, expectedSteps := [.supplyValidationCalculation] },
   { claim := .reliability, expectedSteps := [.stateReliabilityBridge] },
   { claim := .validatedRun, expectedSteps := validatedRunDependencySteps },
   { claim := .formationCalculation, expectedSteps := [.supplyFormationCalculation] },
   { claim := .identificationBridge, expectedSteps := [.stateIdentificationBridge] },
   { claim := .formationResult, expectedSteps := formationResultDependencySteps },
   { claim := .interactionCalculation, expectedSteps := [.supplyInteractionCalculation] },
   { claim := .unresolvedInteraction, expectedSteps := [.retainUnresolvedInteraction] },
   { claim := .interactionResult, expectedSteps := interactionResultDependencySteps },
   { claim := .focusingCalculation, expectedSteps := [.supplyFocusingCalculation] },
   { claim := .recurrenceBridge, expectedSteps := [.stateRecurrenceBridge] },
   { claim := .positiveTime, expectedSteps := [.statePositiveTime] },
   { claim := .recurrenceResult, expectedSteps := recurrenceResultDependencySteps },
   { claim := .thermalizationInterpretation, expectedSteps := [.stateThermalizationInterpretation] },
   { claim := .thermalizationExpectation, expectedSteps := thermalizationExpectationDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .qualifiedConclusion, expectedSteps := qualifiedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .physicalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .evolutionEquation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .isolatedSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .isolatedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .isolatedFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .isolatedInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .isolatedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .protocol,
     expectedStatuses := [.controlledApproximation] },
   { claim := .initialCondition,
     expectedStatuses := [.controlledApproximation] },
   { claim := .validation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .reliability,
     expectedStatuses := [.interpretiveInference] },
   { claim := .validatedRun,
     expectedStatuses := [.controlledApproximation, .interpretiveInference] },
   { claim := .formationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .identificationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .formationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .interactionCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .unresolvedInteraction,
     expectedStatuses := [.openObligation] },
   { claim := .interactionResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .interpretiveInference, .physicalPrinciple, .openObligation] },
   { claim := .focusingCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .recurrenceBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .positiveTime,
     expectedStatuses := [.paperDerivation] },
   { claim := .recurrenceResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .interpretiveInference, .physicalPrinciple, .openObligation] },
   { claim := .thermalizationInterpretation,
     expectedStatuses := [.authorExpectation] },
   { claim := .thermalizationExpectation,
     expectedStatuses := [.authorExpectation, .paperDerivation, .controlledApproximation, .interpretiveInference, .physicalPrinciple, .openObligation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedConclusion,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .physicalAndIsolatedSoliton, expectedRoutes := [] },
   { route := .validatedNumericalFormation, expectedRoutes := [.physicalAndIsolatedSoliton] },
   { route := .nonlinearInteraction, expectedRoutes := [.validatedNumericalFormation] },
   { route := .phaseFocusingRecurrence, expectedRoutes := [.nonlinearInteraction] },
   { route := .thermalizationAndScope, expectedRoutes := [.phaseFocusingRecurrence] }]

inductive BoundaryId where
  | inviscidSteepeningNotOriginalDispersiveEquation
  | linearDispersionNotOriginalNonlinearEquation
  | periodicUnitAmplitudeNotSourceCosinePhase
  | namedIsolatedPulseNotPrintedEquations
  | isolatedProfileNotInteractingPulseIdentification
  | pulseTrainNotResolvedCloseInteraction
  | momentumConservationNotExactNumericalEnergy
  | profileNearReturnNotExactFullStateRecurrence
  | finiteNumericalRecurrenceNotAsymptoticNonthermalization
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .inviscidSteepeningNotOriginalDispersiveEquation =>
      PaperFidelity.Separates
        (HasNonlinearSteepeningAt inviscidSteepeningWithoutKdV ∧
          HasDispersiveCurvatureAt inviscidSteepeningWithoutKdV ∧
            HasInviscidSteepeningBalanceAt inviscidSteepeningWithoutKdV)
        (HasOriginalKdVBalanceAt inviscidSteepeningWithoutKdV)
  | .linearDispersionNotOriginalNonlinearEquation =>
      PaperFidelity.Separates
        (HasNonlinearSteepeningAt linearDispersionWithoutKdV ∧
          HasDispersiveCurvatureAt linearDispersionWithoutKdV ∧
            HasLinearDispersiveBalanceAt linearDispersionWithoutKdV)
        (HasOriginalKdVBalanceAt linearDispersionWithoutKdV)
  | .periodicUnitAmplitudeNotSourceCosinePhase =>
      PaperFidelity.Separates
        (HasPeriodTwoAt phaseReversedPeriodicCosine ∧
          HasUnitAmplitudeAt phaseReversedPeriodicCosine)
        (HasSourceCosineInitialProfileAt phaseReversedPeriodicCosine)
  | .namedIsolatedPulseNotPrintedEquations =>
      PaperFidelity.Separates
        (hasNamedIsolatedPulse wrongIsolatedPulseFormulaModel)
        (retainsEquationsTwoThroughFour wrongIsolatedPulseFormulaModel)
  | .isolatedProfileNotInteractingPulseIdentification =>
      PaperFidelity.Separates
        (retainsEquationsTwoThroughFour completeIsolatedPulseFormulaModel)
        isolatedOnlyZKReadout.HasInteractingPulseIdentificationAt
  | .pulseTrainNotResolvedCloseInteraction =>
      PaperFidelity.Separates
        qualifiedZKNumericalEvidenceReadout.HasInteractingPulseIdentificationAt
        qualifiedZKNumericalEvidenceReadout.HasResolvedCloseInteractionAt
  | .momentumConservationNotExactNumericalEnergy =>
      PaperFidelity.Separates
        (qualifiedZKNumericalEvidenceReadout.HasExactlyConservedMomentumAt ∧ HasFiveSignificantFigureEnergyCheckAt qualifiedZKNumericalEvidenceReadout)
        (HasExactlyConservedNumericalEnergyAt qualifiedZKNumericalEvidenceReadout)
  | .profileNearReturnNotExactFullStateRecurrence =>
      PaperFidelity.Separates
        qualifiedZKNumericalEvidenceReadout.HasProfileNearRecurrenceAt
        qualifiedZKNumericalEvidenceReadout.HasExactFullStateRecurrenceAt
  | .finiteNumericalRecurrenceNotAsymptoticNonthermalization =>
      PaperFidelity.Separates
        qualifiedZKNumericalEvidenceReadout.HasProfileNearRecurrenceAt
        qualifiedZKNumericalEvidenceReadout.HasAsymptoticNonthermalizationAt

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
  | inviscidSteepeningNotOriginalDispersiveEquation =>
      obtain ⟨nonlinear, dispersive, inviscid, notKdV⟩ :=
        inviscid_steepening_does_not_supply_original_dispersive_equation
      exact ⟨⟨nonlinear, dispersive, inviscid⟩, notKdV⟩
  | linearDispersionNotOriginalNonlinearEquation =>
      obtain ⟨nonlinear, dispersive, linear, notKdV⟩ :=
        linear_dispersion_does_not_supply_original_nonlinear_equation
      exact ⟨⟨nonlinear, dispersive, linear⟩, notKdV⟩
  | periodicUnitAmplitudeNotSourceCosinePhase =>
      obtain ⟨periodic, amplitude, notCosine⟩ :=
        periodic_unit_amplitude_profile_does_not_fix_source_cosine_phase
      exact ⟨⟨periodic, amplitude⟩, notCosine⟩
  | namedIsolatedPulseNotPrintedEquations =>
      exact named_isolated_pulse_does_not_supply_equations_two_through_four
  | isolatedProfileNotInteractingPulseIdentification =>
      exact isolated_profile_calculation_does_not_identify_interacting_pulses
  | pulseTrainNotResolvedCloseInteraction =>
      exact calculated_pulse_train_does_not_resolve_close_interaction
  | momentumConservationNotExactNumericalEnergy =>
      have witness := exact_momentum_conservation_does_not_make_numerical_energy_exact
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | profileNearReturnNotExactFullStateRecurrence =>
      exact profile_reconstruction_does_not_establish_exact_state_recurrence
  | finiteNumericalRecurrenceNotAsymptoticNonthermalization =>
      exact finite_numerical_recurrence_does_not_exclude_thermalization

theorem fidelity_certificate
    {T : ZKTypes}
    (context : SemanticContext T)
    (physicalAndIsolatedSoliton : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalAndIsolatedSoliton)
    (validatedNumericalFormation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .validatedNumericalFormation)
    (nonlinearInteraction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlinearInteraction)
    (phaseFocusingRecurrence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseFocusingRecurrence)
    (thermalizationAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalizationAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | physicalAndIsolatedSoliton => exact physicalAndIsolatedSoliton
  | validatedNumericalFormation => exact validatedNumericalFormation
  | nonlinearInteraction => exact nonlinearInteraction
  | phaseFocusingRecurrence => exact phaseFocusingRecurrence
  | thermalizationAndScope => exact thermalizationAndScope

end Fidelity

end PhysicsLogic.Papers.ZabuskyKruskal1965
