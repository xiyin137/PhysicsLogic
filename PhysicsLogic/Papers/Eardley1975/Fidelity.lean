import PhysicsLogic.Papers.Eardley1975.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Eardley1975

Field-dependent compact-body mass, printed neutron-star sensitivity formulas, scalar dipole radiation, intrinsic orbital clock variation, and separately qualified observational implications remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Eardley1975

open PhysicsLogic.Logic

namespace Fidelity

open SensitivityFormulaReadout.Countermodels
open BinaryPulsarFramework.Countermodels
open SourceFormulaCountermodels

def nongeodeticResultDependencySteps : List StepId :=
  [.deriveNongeodeticResult, .stateEIHSetup, .supplyMassCalculation]

def sensitivityResultDependencySteps : List StepId :=
  [.deriveSensitivityResult, .stateSensitivitySetup, .supplyNeutronCalculation,
   .supplyBlackHoleCalculation]

def dipoleResultDependencySteps : List StepId :=
  [.deriveDipoleResult, .stateEIHSetup, .supplyMassCalculation,
   .deriveSensitivityResult, .stateSensitivitySetup, .supplyNeutronCalculation,
   .supplyBlackHoleCalculation, .stateDipoleSetup, .supplyDipoleCalculation,
   .stateObservedParameters, .supplyPsrAssessment]

def clockResultDependencySteps : List StepId :=
  [.deriveClockResult, .stateEIHSetup, .supplyMassCalculation, .stateClockSetup,
   .supplyClockCalculation, .stateSpinDownTimescale, .stateTimingInterpretation,
   .interpretLocalGravitationalClockVariation]

def complementaryResultDependencySteps : List StepId :=
  [.deriveComplementaryResult, .deriveDipoleResult, .stateEIHSetup,
   .supplyMassCalculation, .deriveSensitivityResult, .stateSensitivitySetup,
   .supplyNeutronCalculation, .supplyBlackHoleCalculation, .stateDipoleSetup,
   .supplyDipoleCalculation, .stateObservedParameters, .supplyPsrAssessment,
   .deriveClockResult, .stateClockSetup, .supplyClockCalculation,
   .stateSpinDownTimescale, .stateTimingInterpretation,
   .interpretLocalGravitationalClockVariation, .stateComplementaryAssessment,
   .retainMaskingScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .eihSetup, expectedSteps := [.stateEIHSetup] },
   { claim := .massCalculation, expectedSteps := [.supplyMassCalculation] },
   { claim := .nongeodeticResult, expectedSteps := nongeodeticResultDependencySteps },
   { claim := .sensitivitySetup, expectedSteps := [.stateSensitivitySetup] },
   { claim := .neutronCalculation, expectedSteps := [.supplyNeutronCalculation] },
   { claim := .blackHoleCalculation, expectedSteps := [.supplyBlackHoleCalculation] },
   { claim := .sensitivityResult, expectedSteps := sensitivityResultDependencySteps },
   { claim := .dipoleSetup, expectedSteps := [.stateDipoleSetup] },
   { claim := .dipoleCalculation, expectedSteps := [.supplyDipoleCalculation] },
   { claim := .observedParameters, expectedSteps := [.stateObservedParameters] },
   { claim := .psrAssessment, expectedSteps := [.supplyPsrAssessment] },
   { claim := .dipoleResult, expectedSteps := dipoleResultDependencySteps },
   { claim := .clockSetup, expectedSteps := [.stateClockSetup] },
   { claim := .clockCalculation, expectedSteps := [.supplyClockCalculation] },
   { claim := .spinDownTimescale, expectedSteps := [.stateSpinDownTimescale] },
   { claim := .timingInterpretation, expectedSteps := [.stateTimingInterpretation] },
   { claim := .equivalenceInterpretation, expectedSteps := [.interpretLocalGravitationalClockVariation] },
   { claim := .clockResult, expectedSteps := clockResultDependencySteps },
   { claim := .complementaryAssessment, expectedSteps := [.stateComplementaryAssessment] },
   { claim := .maskingScope, expectedSteps := [.retainMaskingScope] },
   { claim := .complementaryResult, expectedSteps := complementaryResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .eihSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .massCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .nongeodeticResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .sensitivitySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .neutronCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .blackHoleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .sensitivityResult,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation] },
   { claim := .dipoleSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .dipoleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .observedParameters,
     expectedStatuses := [.controlledApproximation] },
   { claim := .psrAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dipoleResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .clockSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .clockCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .spinDownTimescale,
     expectedStatuses := [.openObligation] },
   { claim := .timingInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .equivalenceInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .clockResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple, .openObligation] },
   { claim := .complementaryAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .maskingScope,
     expectedStatuses := [.openObligation] },
   { claim := .complementaryResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .paperDerivation, .physicalPrinciple, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .generalizedEIH, expectedRoutes := [] },
   { route := .compactSensitivities, expectedRoutes := [] },
   { route := .dipoleRadiation, expectedRoutes := [.generalizedEIH, .compactSensitivities] },
   { route := .varyingGClock, expectedRoutes := [.generalizedEIH] },
   { route := .observationalComplementarity, expectedRoutes := [.dipoleRadiation, .varyingGClock] }]

inductive BoundaryId where
  | namedSensitivityNotPrintedStructureEquation
  | differentSensitivitiesNotCalculatedDipole
  | calculatedDipoleNotObservedBinaryExcess
  | intrinsicClockVariationNotTimeDilation
  | namedScalarMassNotSensitivityWeightedCharge
  | labeledSensitivitiesNotForceCrossTerm
  | identicalSensitivitiesNotNonzeroDipole
  | eccentricOrbitNotCircularDecay
  | observedMassFunctionNotReducedMass
  | blackHoleCompanionNotClockSignal
  | localGravityNotWrongSignedPulseResponse
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSensitivityNotPrintedStructureEquation =>
      PaperFidelity.Separates
        (NamedNeutronStarSensitivityAt wrongNamedNeutronStarSensitivity ∧ wrongNamedNeutronStarSensitivity.EquationEightAt)
        (wrongNamedNeutronStarSensitivity.SourceFormulaAt)
  | .differentSensitivitiesNotCalculatedDipole =>
      PaperFidelity.Separates
        (distinctSensitivitiesWithoutDipoleCalculation.HasDifferentCompactBodySensitivities)
        (distinctSensitivitiesWithoutDipoleCalculation.HasCompletedScalarDipoleCalculation)
  | .calculatedDipoleNotObservedBinaryExcess =>
      PaperFidelity.Separates
        (calculatedDipoleWithoutObservedExcess.HasCompletedScalarDipoleCalculation)
        (calculatedDipoleWithoutObservedExcess.HasObservedExcessRadiation)
  | .intrinsicClockVariationNotTimeDilation =>
      PaperFidelity.Separates
        (intrinsicClockVariationWithoutPureTimeDilation.HasOrbitalLocalClockVariation)
        (intrinsicClockVariationWithoutPureTimeDilation.HasPureTimeDilationExplanation)
  | .namedScalarMassNotSensitivityWeightedCharge =>
      PaperFidelity.Separates
        (namedScalarChargeIgnoringCompactSensitivity.firstSensitivityValue =
            1 / 2 /\
          namedScalarChargeIgnoringCompactSensitivity.firstScalarMassSolarValue =
            1 / 16)
        namedScalarChargeIgnoringCompactSensitivity.SourceFormulaAt
  | .labeledSensitivitiesNotForceCrossTerm =>
      PaperFidelity.Separates
        (pairForceMissingSensitivityCrossTerm.firstSensitivityValue = 1 / 2 /\
          pairForceMissingSensitivityCrossTerm.secondSensitivityValue = 1 / 2 /\
            pairForceMissingSensitivityCrossTerm.modifiedForceFactorValue =
              15 / 16)
        pairForceMissingSensitivityCrossTerm.SourceFormulaAt
  | .identicalSensitivitiesNotNonzeroDipole =>
      PaperFidelity.Separates
        (identicalSensitivitiesWithInventedDipole.firstSensitivityValue =
            identicalSensitivitiesWithInventedDipole.secondSensitivityValue /\
          0 < identicalSensitivitiesWithInventedDipole.scalarDipoleMomentValue)
        identicalSensitivitiesWithInventedDipole.SourceFormulaAt
  | .eccentricOrbitNotCircularDecay =>
      PaperFidelity.Separates
        (eccentricOrbitWithoutPrintedEnhancement.orbitalEccentricityValue =
            3 / 5 /\
          eccentricOrbitWithoutPrintedEnhancement.fractionalOrbitalDecayPerYearValue =
            -(1 / 272000))
        eccentricOrbitWithoutPrintedEnhancement.SourceFormulaAt
  | .observedMassFunctionNotReducedMass =>
      PaperFidelity.Separates
        (observedPsrMassFunctionMistakenForReducedMass.ReportedObservationAt /\
          observedPsrMassFunctionMistakenForReducedMass.reducedMassSolarValue =
            observedPsrMassFunctionMistakenForReducedMass.observedMassFunctionSolarValue)
        observedPsrMassFunctionMistakenForReducedMass.SourceFormulaAt
  | .blackHoleCompanionNotClockSignal =>
      PaperFidelity.Separates
        (blackHoleCompanionWithInventedClockSignal.companionSensitivityValue =
            1 /\
          0 <
            blackHoleCompanionWithInventedClockSignal.fractionalLocalGravityVariationValue)
        blackHoleCompanionWithInventedClockSignal.SourceFormulaAt
  | .localGravityNotWrongSignedPulseResponse =>
      PaperFidelity.Separates
        (0 <
            localGravityWithWrongSignedPulseResponse.fractionalLocalGravityVariationValue /\
          0 <
            localGravityWithWrongSignedPulseResponse.fractionalPulsePeriodVariationValue)
        localGravityWithWrongSignedPulseResponse.SourceFormulaAt

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedSensitivityNotPrintedStructureEquation =>
      exact by have w := named_neutron_star_sensitivity_does_not_supply_equations_eight_and_nine; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | differentSensitivitiesNotCalculatedDipole =>
      exact distinct_compact_sensitivities_do_not_supply_scalar_dipole_radiation
  | calculatedDipoleNotObservedBinaryExcess =>
      exact calculated_scalar_dipole_does_not_establish_an_observed_binary_excess
  | intrinsicClockVariationNotTimeDilation =>
      exact true_orbital_clock_variation_is_not_pure_external_time_dilation
  | namedScalarMassNotSensitivityWeightedCharge =>
      have witness :=
        named_scalar_mass_does_not_supply_sensitivity_weighted_scalar_charge
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | labeledSensitivitiesNotForceCrossTerm =>
      have witness := sensitivity_labels_do_not_supply_the_force_cross_term
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | identicalSensitivitiesNotNonzeroDipole =>
      have witness :=
        identical_compact_sensitivities_do_not_support_a_nonzero_dipole
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | eccentricOrbitNotCircularDecay =>
      have witness :=
        eccentric_binary_decay_requires_the_printed_eccentricity_factor
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | observedMassFunctionNotReducedMass =>
      have witness := measured_psr_mass_function_is_not_the_binary_reduced_mass
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | blackHoleCompanionNotClockSignal =>
      have witness :=
        black_hole_companion_cannot_support_a_nonzero_local_clock_signal
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | localGravityNotWrongSignedPulseResponse =>
      have witness :=
        local_gravity_variation_does_not_allow_the_wrong_pulse_response_sign
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : BinaryPulsarTypes}
    (context : SemanticContext T)
    (generalizedEIH : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedEIH)
    (compactSensitivities : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactSensitivities)
    (dipoleRadiation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dipoleRadiation)
    (varyingGClock : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .varyingGClock)
    (observationalComplementarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalComplementarity)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | generalizedEIH => exact generalizedEIH
  | compactSensitivities => exact compactSensitivities
  | dipoleRadiation => exact dipoleRadiation
  | varyingGClock => exact varyingGClock
  | observationalComplementarity => exact observationalComplementarity

end Fidelity

end PhysicsLogic.Papers.Eardley1975
