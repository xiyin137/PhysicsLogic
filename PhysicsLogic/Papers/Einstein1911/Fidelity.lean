import PhysicsLogic.Papers.Einstein1911.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Einstein1911

All original source claims preserve the limited homogeneous-field/accelerated-frame equivalence, separately calculated first-order frequency and coordinate-light-speed formulas, Huygens ray bending, pressure-temperature observational confounds, and the explicitly first-order 1911 deflection.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1911

open PhysicsLogic.Logic

namespace Fidelity

open LightGravityFramework.Countermodels
open FirstOrderOpticalFormulaReadout.Countermodels
open FirstOrderDeflectionFormulaReadout.Countermodels
open SpectralIdentification SpectralIdentification.Controls

def equivalenceResultDependencySteps : List StepId :=
  [.deriveScopedEquivalence, .stateEquivalenceSetup, .supplyMechanicalCalculation,
   .stateProcessHypothesis, .retainEquivalenceLimitation]

def energyResultDependencySteps : List StepId :=
  [.deriveEnergyWeight, .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis, .retainEquivalenceLimitation,
   .stateEnergySetup, .supplyEnergyCalculation]

def frequencyFormulaDependencySteps : List StepId :=
  [.retainFrequencyFormula, .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis, .retainEquivalenceLimitation,
   .stateFrequencySetup, .supplyFrequencyCalculation]

def fractionalRedshiftIdentityDependencySteps : List StepId :=
  [.deriveFractionalRedshiftIdentity, .retainFrequencyFormula,
   .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis,
   .retainEquivalenceLimitation, .stateFrequencySetup,
   .supplyFrequencyCalculation]

def frequencyResultDependencySteps : List StepId :=
  [.deriveFrequencyResult, .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis, .retainEquivalenceLimitation,
   .stateFrequencySetup, .supplyFrequencyCalculation]

def redshiftStatusDependencySteps : List StepId :=
  [.retainRedshiftStatus]

def lightSpeedFormulaDependencySteps : List StepId :=
  [.retainLightSpeedFormula, .deriveFrequencyResult, .deriveScopedEquivalence,
   .stateEquivalenceSetup, .supplyMechanicalCalculation, .stateProcessHypothesis,
   .retainEquivalenceLimitation, .stateFrequencySetup, .supplyFrequencyCalculation,
   .supplyLightSpeedCalculation]

def lightSpeedResultDependencySteps : List StepId :=
  [.deriveVariableLightSpeed, .deriveFrequencyResult, .deriveScopedEquivalence,
   .stateEquivalenceSetup, .supplyMechanicalCalculation, .stateProcessHypothesis,
   .retainEquivalenceLimitation, .stateFrequencySetup, .supplyFrequencyCalculation,
   .supplyLightSpeedCalculation]

def deflectionFormulaDependencySteps : List StepId :=
  [.retainDeflectionFormula, .stateFrequencySetup, .deriveVariableLightSpeed,
   .deriveFrequencyResult, .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis, .retainEquivalenceLimitation,
   .supplyFrequencyCalculation, .supplyLightSpeedCalculation, .stateDeflectionSetup,
   .supplyDeflectionCalculation]

def deflectionResultDependencySteps : List StepId :=
  [.deriveSolarDeflection, .stateFrequencySetup, .deriveVariableLightSpeed,
   .deriveFrequencyResult, .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis, .retainEquivalenceLimitation,
   .supplyFrequencyCalculation, .supplyLightSpeedCalculation, .stateDeflectionSetup,
   .supplyDeflectionCalculation]

def theoryScopeDependencySteps : List StepId :=
  [.retainFirstOrderScope, .stateFrequencySetup, .deriveVariableLightSpeed,
   .deriveFrequencyResult, .deriveScopedEquivalence, .stateEquivalenceSetup,
   .supplyMechanicalCalculation, .stateProcessHypothesis, .retainEquivalenceLimitation,
   .supplyFrequencyCalculation, .supplyLightSpeedCalculation, .stateDeflectionSetup,
   .supplyDeflectionCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .equivalenceSetup, expectedSteps := [.stateEquivalenceSetup] },
   { claim := .mechanicalCalculation, expectedSteps := [.supplyMechanicalCalculation] },
   { claim := .processHypothesis, expectedSteps := [.stateProcessHypothesis] },
   { claim := .equivalenceLimitation, expectedSteps := [.retainEquivalenceLimitation] },
   { claim := .equivalenceResult, expectedSteps := equivalenceResultDependencySteps },
   { claim := .energySetup, expectedSteps := [.stateEnergySetup] },
   { claim := .energyCalculation, expectedSteps := [.supplyEnergyCalculation] },
   { claim := .energyResult, expectedSteps := energyResultDependencySteps },
   { claim := .frequencySetup, expectedSteps := [.stateFrequencySetup] },
   { claim := .frequencyCalculation, expectedSteps := [.supplyFrequencyCalculation] },
   { claim := .frequencyFormula, expectedSteps := frequencyFormulaDependencySteps },
   { claim := .fractionalRedshiftIdentity,
     expectedSteps := fractionalRedshiftIdentityDependencySteps },
   { claim := .frequencyResult, expectedSteps := frequencyResultDependencySteps },
   { claim := .redshiftStatus, expectedSteps := redshiftStatusDependencySteps },
   { claim := .lightSpeedCalculation, expectedSteps := [.supplyLightSpeedCalculation] },
   { claim := .lightSpeedFormula, expectedSteps := lightSpeedFormulaDependencySteps },
   { claim := .lightSpeedResult, expectedSteps := lightSpeedResultDependencySteps },
   { claim := .deflectionSetup, expectedSteps := [.stateDeflectionSetup] },
   { claim := .deflectionCalculation, expectedSteps := [.supplyDeflectionCalculation] },
   { claim := .deflectionFormula, expectedSteps := deflectionFormulaDependencySteps },
   { claim := .deflectionResult, expectedSteps := deflectionResultDependencySteps },
   { claim := .theoryScope, expectedSteps := theoryScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .equivalenceSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .mechanicalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .processHypothesis,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .equivalenceLimitation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .equivalenceResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .energySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .energyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .energyResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .frequencySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .frequencyCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .frequencyFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .fractionalRedshiftIdentity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .frequencyResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .redshiftStatus,
     expectedStatuses := [.openObligation] },
   { claim := .lightSpeedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .lightSpeedFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference, .physicalPrinciple, .controlledApproximation] },
   { claim := .lightSpeedResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .deflectionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .deflectionCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .deflectionFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .deflectionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .theoryScope,
     expectedStatuses := [.openObligation, .physicalPrinciple, .interpretiveInference, .paperDerivation, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .equivalence, expectedRoutes := [] },
   { route := .energyWeight, expectedRoutes := [.equivalence] },
   { route := .frequencyShift, expectedRoutes := [.equivalence] },
   { route := .solarSpectralAssessment, expectedRoutes := [] },
   { route := .coordinateLightSpeed, expectedRoutes := [.frequencyShift] },
   { route := .lightDeflection, expectedRoutes := [.frequencyShift, .coordinateLightSpeed] }]

inductive BoundaryId where
  | namedOpticalCalculationNotPrintedFrequencyFormulas
  | namedDeflectionNotPrintedRayFormula
  | universalFreeFallNotFullProcessEquivalence
  | universalFreeFallNotArbitraryFieldRemoval
  | positivePotentialFrequencyShiftNotRedshift
  | predictedSolarShiftNotConclusiveObservation
  | positiveCalibratedShiftNotExactGravity
  | coordinateLightSpeedNotHuygensCalculation
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedOpticalCalculationNotPrintedFrequencyFormulas =>
      PaperFidelity.Separates
        (HasNamedOpticalCalculation namedOpticalCalculationWithoutPrintedFormulas)
        (namedOpticalCalculationWithoutPrintedFormulas.FrequencySourceFormulaAt ∧
          namedOpticalCalculationWithoutPrintedFormulas.CoordinateLightSpeedSourceFormulaAt)
  | .namedDeflectionNotPrintedRayFormula =>
      PaperFidelity.Separates
        (HasNamedDeflectionCalculation namedDeflectionCalculationWithoutPrintedFormulas)
        namedDeflectionCalculationWithoutPrintedFormulas.SourceFormulaAt
  | .universalFreeFallNotFullProcessEquivalence =>
      PaperFidelity.Separates
        (ReducedEquivalenceReadout.HasUniversalFreeFallAndMechanicalEquivalence freeFallWithoutFullEquivalence)
        freeFallWithoutFullEquivalence.HasFullProcessEquivalence
  | .universalFreeFallNotArbitraryFieldRemoval =>
      PaperFidelity.Separates
        (ReducedEquivalenceReadout.HasUniversalFreeFallAndMechanicalEquivalence freeFallWithoutFullEquivalence)
        freeFallWithoutFullEquivalence.EliminatesArbitraryGravitationalField
  | .positivePotentialFrequencyShiftNotRedshift =>
      PaperFidelity.Separates
        (positivePotentialBlueShift.FormulaDomainAt ∧
          positivePotentialBlueShift.EquationTwoAAt ∧
            0 < positivePotentialBlueShift.potentialDifferenceValue)
        (0 <
          (positivePotentialBlueShift.emittedFrequencyValue -
            positivePotentialBlueShift.receivedFrequencyValue) /
              positivePotentialBlueShift.emittedFrequencyValue)
  | .predictedSolarShiftNotConclusiveObservation =>
      PaperFidelity.Separates
        (gravityExplanation.gravitational = (2 : Real) / 10 ^ 6 /\
          gravityExplanation.MatchesRecordWithin nominalRelativeShift nominalRelativeShift /\
          nongravitationalExplanation.MatchesRecordWithin nominalRelativeShift nominalRelativeShift /\
          gravityExplanation.observed = nongravitationalExplanation.observed)
        ((forall shifts : ShiftDecomposition,
            shifts.MatchesRecordWithin nominalRelativeShift nominalRelativeShift ->
              0 < shifts.gravitational) \/
          (forall shifts : ShiftDecomposition,
            shifts.MatchesRecordWithin nominalRelativeShift nominalRelativeShift ->
              Not (0 < shifts.gravitational)))
  | .coordinateLightSpeedNotHuygensCalculation =>
      PaperFidelity.Separates
        (ReducedHuygensReadout.HasPositionDependentCoordinateLightSpeed variableSpeedWithoutHuygensCalculation)
        variableSpeedWithoutHuygensCalculation.HasHuygensDeflectionCalculation
  | .positiveCalibratedShiftNotExactGravity =>
      PaperFidelity.Separates
        ((shiftRecordAccess (nominalRelativeShift / 2)).RecordConstrainsValueAt
          () nominalRelativeShift (fun gravitational => 0 < gravitational))
        (exists gravitational,
          (shiftRecordAccess (nominalRelativeShift / 2)).RecordDeterminesValueAt
            () nominalRelativeShift gravitational)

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
  | positiveCalibratedShiftNotExactGravity =>
      exact the_calibrated_record_determines_sign_but_not_exact_gravity
  | namedOpticalCalculationNotPrintedFrequencyFormulas =>
      exact named_optical_calculation_does_not_supply_printed_equations_two_two_a_and_three
  | namedDeflectionNotPrintedRayFormula =>
      exact named_deflection_calculation_does_not_supply_printed_formulas
  | universalFreeFallNotFullProcessEquivalence =>
      have witness := universal_free_fall_does_not_entail_full_process_equivalence
      exact ⟨witness.1, witness.2.1⟩
  | universalFreeFallNotArbitraryFieldRemoval =>
      have witness := universal_free_fall_does_not_entail_full_process_equivalence
      exact ⟨witness.1, witness.2.2⟩
  | positivePotentialFrequencyShiftNotRedshift =>
      obtain ⟨domain, frequencyFormula, positivePotential,
        notRedshift⟩ :=
        equation_two_a_with_positive_potential_does_not_predict_redshift
      exact ⟨⟨domain, frequencyFormula, positivePotential⟩, notRedshift⟩
  | predictedSolarShiftNotConclusiveObservation =>
      have alternatives := the_same_positive_record_has_two_admissible_explanations
      have inconclusive := this_record_neither_establishes_nor_refutes_positive_gravity
      refine ⟨⟨?_, alternatives.1, alternatives.2.1, alternatives.2.2⟩, ?_⟩
      · rfl
      · intro asserted
        exact asserted.elim inconclusive.1 inconclusive.2
  | coordinateLightSpeedNotHuygensCalculation =>
      exact position_dependent_light_speed_does_not_perform_huygens_calculation

theorem fidelity_certificate
    {T : LightGravityTypes}
    (context : SemanticContext T)
    (equivalence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equivalence)
    (energyWeight : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyWeight)
    (frequencyShift : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .frequencyShift)
    (spectralAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solarSpectralAssessment)
    (coordinateLightSpeed : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coordinateLightSpeed)
    (lightDeflection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightDeflection)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | equivalence => exact equivalence
  | energyWeight => exact energyWeight
  | frequencyShift => exact frequencyShift
  | solarSpectralAssessment => exact spectralAssessment
  | coordinateLightSpeed => exact coordinateLightSpeed
  | lightDeflection => exact lightDeflection

end Fidelity

end PhysicsLogic.Papers.Einstein1911
