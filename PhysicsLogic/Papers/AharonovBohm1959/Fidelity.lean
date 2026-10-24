import PhysicsLogic.Papers.AharonovBohm1959.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Aharonov and Bohm's 1959 Paper

The reviewed ledgers retain scalar and covariant phases, the printed
shielded-flux phase formula, field-free magnetic interference, shielding,
grating diffraction, a proposed but unperformed experimental test, exact
fixed-flux scattering, and unresolved interpretive alternatives.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AharonovBohm1959

open PhysicsLogic.Logic

namespace Fidelity

def scalarPotentialInterferenceDependencySteps : List StepId :=
  [.deriveScalarResult, .stateScalarSetup, .supplyScalarCalculation,
    .stateScalarBridge]

def covariantClosedLoopPhaseDependencySteps : List StepId :=
  [.deriveCovariantResult, .stateCovariantSetup, .deriveScalarResult,
    .stateScalarSetup, .supplyScalarCalculation, .stateScalarBridge,
    .supplyCovariantCalculation]

def printedShieldedFluxPhaseFormulaDependencySteps : List StepId :=
  [.retainPrintedShieldedFluxPhaseFormula, .stateMagneticSetup,
    .supplyMagneticCalculation]

def fieldFreeMagneticInterferenceDependencySteps : List StepId :=
  [.deriveMagneticResult, .stateMagneticSetup, .supplyMagneticCalculation,
    .supplyMagneticObservation, .stateMagneticBridge]

def shieldingRobustnessDependencySteps : List StepId :=
  [.deriveShieldingResult, .stateShieldingSetup,
    .supplyShieldingAssessment]

def fluxGratingDiffractionDependencySteps : List StepId :=
  [.deriveGratingResult, .stateGratingSetup, .supplyGratingCalculation]

def proposedControlledFluxExperimentDependencySteps : List StepId :=
  [.derivePracticalResult, .deriveMagneticResult, .stateMagneticSetup,
    .supplyMagneticCalculation, .supplyMagneticObservation,
    .stateMagneticBridge, .statePracticalSetup,
    .supplyPracticalAssessment]

def exactFixedFluxScatteringDependencySteps : List StepId :=
  [.deriveExactResult, .stateExactSetup, .supplyExactCalculation]

def openInterpretationScopeDependencySteps : List StepId :=
  [.retainInterpretationScope, .stateInterpretationSetup,
    .deriveMagneticResult, .stateMagneticSetup, .supplyMagneticCalculation,
    .supplyMagneticObservation, .stateMagneticBridge, .deriveExactResult,
    .stateExactSetup, .supplyExactCalculation,
    .supplyInterpretationAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .scalarResult,
     expectedSteps := scalarPotentialInterferenceDependencySteps },
   { claim := .covariantResult,
     expectedSteps := covariantClosedLoopPhaseDependencySteps },
   { claim := .magneticPhaseFormula,
     expectedSteps := printedShieldedFluxPhaseFormulaDependencySteps },
   { claim := .magneticResult,
     expectedSteps := fieldFreeMagneticInterferenceDependencySteps },
   { claim := .shieldingResult,
     expectedSteps := shieldingRobustnessDependencySteps },
   { claim := .gratingResult,
     expectedSteps := fluxGratingDiffractionDependencySteps },
   { claim := .practicalResult,
     expectedSteps := proposedControlledFluxExperimentDependencySteps },
   { claim := .exactResult,
     expectedSteps := exactFixedFluxScatteringDependencySteps },
   { claim := .interpretationResult,
     expectedSteps := openInterpretationScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .scalarResult,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .covariantResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .magneticPhaseFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .magneticResult,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .shieldingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .gratingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .practicalResult,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation,
         .importedResult, .controlledApproximation] },
   { claim := .exactResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .interpretationResult,
     expectedStatuses :=
       [.openObligation, .physicalPrinciple, .interpretiveInference,
         .paperDerivation, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .scalarPotential, expectedRoutes := [] },
   { route := .covariantPhase, expectedRoutes := [.scalarPotential] },
   { route := .magneticInterference, expectedRoutes := [] },
   { route := .shielding, expectedRoutes := [] },
   { route := .grating, expectedRoutes := [] },
   { route := .practicalTest,
     expectedRoutes := [.magneticInterference] },
   { route := .exactScattering, expectedRoutes := [] },
   { route := .interpretation,
     expectedRoutes := [.magneticInterference, .exactScattering] }]

inductive BoundaryId where
  | namedScalarPhaseNotPrintedTwoTubeFormula
  | namedMagneticPhaseNotPrintedShieldedFluxFormula
  | fieldFreeSetupNotEstablishedInterference
  | calculatedClosedLoopPhaseNotInterferenceReadout
  | gaugeIndependentFluxPhaseNotInterferometricReadout
  | implicationValuedCalculationsNotApplicableWithoutSetup
  | implicationValuedCalculationsNotNonvacuousWithoutSetup
  | completedInterferenceNotTheoryWorldGrounding
  | theoryWorldGroundingNotInterferenceRoute
deriving DecidableEq, Repr

open ElectromagneticPotentialFramework.Countermodels
open PhysicsLogic.Framework.FieldFreeMagneticInterferenceContext.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedScalarPhaseNotPrintedTwoTubeFormula =>
      PaperFidelity.Separates
        (hasNamedScalarPhaseCalculation
          wrongPrintedScalarTwoTubePhaseModel)
        (realizesPrintedScalarTwoTubePhaseFormula
          wrongPrintedScalarTwoTubePhaseModel)
  | .namedMagneticPhaseNotPrintedShieldedFluxFormula =>
      PaperFidelity.Separates
        (hasNamedMagneticPhaseCalculation
          wrongPrintedShieldedFluxPhaseModel)
        (realizesPrintedShieldedFluxPhaseFormula
          wrongPrintedShieldedFluxPhaseModel)
  | .fieldFreeSetupNotEstablishedInterference =>
      PaperFidelity.Separates
        (setupWithoutClosedLoopPhase.SelectedFieldFreeSetupAt
          setupWithoutClosedLoopPhaseModel)
        (setupWithoutClosedLoopPhase.EstablishedFieldFreeMagneticInterferenceAt
          setupWithoutClosedLoopPhaseModel)
  | .calculatedClosedLoopPhaseNotInterferenceReadout =>
      PaperFidelity.Separates
        (phaseWithoutInterferenceReadout.SelectedFieldFreeSetupAt
            phaseWithoutInterferenceReadoutModel ∧
          phaseWithoutInterferenceReadout.ClosedCirculationCalculationAt
            phaseWithoutInterferenceReadoutModel)
        (phaseWithoutInterferenceReadout.EstablishedFieldFreeMagneticInterferenceAt
          phaseWithoutInterferenceReadoutModel)
  | .gaugeIndependentFluxPhaseNotInterferometricReadout =>
      PaperFidelity.Separates
        phaseWithoutInterferenceReadoutModel.RepresentativeIndependentSelectedFluxPhaseAt
        (phaseWithoutInterferenceReadout.RepresentativeIndependentInterferometricFluxPhaseAt
          phaseWithoutInterferenceReadoutModel)
  | .implicationValuedCalculationsNotApplicableWithoutSetup =>
      PaperFidelity.Separates
        (vacuousRoutesWithoutFieldFreeSetup.ClosedCirculationCalculationAt
            vacuousRoutesWithoutFieldFreeSetupModel ∧
          vacuousRoutesWithoutFieldFreeSetup.InterferenceCalculationAt
              vacuousRoutesWithoutFieldFreeSetupModel ∧
            vacuousRoutesWithoutFieldFreeSetup.FluxInterpretationBridgeAt
              vacuousRoutesWithoutFieldFreeSetupModel)
        (vacuousRoutesWithoutFieldFreeSetup.FieldFreeMagneticInterferenceRouteApplicableAt
          vacuousRoutesWithoutFieldFreeSetupModel)
  | .implicationValuedCalculationsNotNonvacuousWithoutSetup =>
      PaperFidelity.Separates
        (vacuousRoutesWithoutFieldFreeSetup.ClosedCirculationCalculationAt
            vacuousRoutesWithoutFieldFreeSetupModel ∧
          vacuousRoutesWithoutFieldFreeSetup.InterferenceCalculationAt
              vacuousRoutesWithoutFieldFreeSetupModel ∧
            vacuousRoutesWithoutFieldFreeSetup.FluxInterpretationBridgeAt
              vacuousRoutesWithoutFieldFreeSetupModel)
        (vacuousRoutesWithoutFieldFreeSetup.NonvacuousFieldFreeMagneticInterferenceAt
          vacuousRoutesWithoutFieldFreeSetupModel)
  | .completedInterferenceNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (completedFieldFreeInterference.EstablishedFieldFreeMagneticInterferenceAt
          completedFieldFreeInterferenceModel)
        (completedFieldFreeInterference.TheoryModelGroundingAt
          rejectedTheoryInterpretation .selected .selected
            completedFieldFreeInterferenceModel)
  | .theoryWorldGroundingNotInterferenceRoute =>
      PaperFidelity.Separates
        (phaseWithoutInterferenceReadout.TheoryModelGroundingAt
          allClaimsDeclaredTrue .selected .selected
            phaseWithoutInterferenceReadoutModel)
        (phaseWithoutInterferenceReadout.FieldFreeMagneticInterferenceRouteApplicableAt
          phaseWithoutInterferenceReadoutModel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedScalarPhaseNotPrintedTwoTubeFormula =>
      exact named_scalar_phase_calculation_does_not_supply_printed_two_tube_formula
  | namedMagneticPhaseNotPrintedShieldedFluxFormula =>
      exact named_magnetic_phase_calculation_does_not_supply_printed_flux_formula
  | fieldFreeSetupNotEstablishedInterference =>
      exact field_free_setup_does_not_supply_closed_loop_phase
  | calculatedClosedLoopPhaseNotInterferenceReadout =>
      obtain ⟨setup, phase, notReadout⟩ :=
        calculated_phase_does_not_supply_interference_readout
      exact ⟨⟨setup, phase⟩, notReadout⟩
  | gaugeIndependentFluxPhaseNotInterferometricReadout =>
      exact representative_independent_flux_phase_does_not_supply_interference_readout
  | implicationValuedCalculationsNotApplicableWithoutSetup =>
      obtain ⟨circulation, interference, bridge, notApplicable⟩ :=
        implication_valued_routes_without_setup_are_not_applicable
      exact ⟨⟨circulation, interference, bridge⟩, notApplicable⟩
  | implicationValuedCalculationsNotNonvacuousWithoutSetup =>
      obtain ⟨circulation, interference, bridge, notNonvacuous⟩ :=
        implication_valued_routes_without_setup_are_not_directly_nonvacuous
      exact ⟨⟨circulation, interference, bridge⟩, notNonvacuous⟩
  | completedInterferenceNotTheoryWorldGrounding =>
      exact completed_interference_does_not_supply_theory_model_grounding
  | theoryWorldGroundingNotInterferenceRoute =>
      exact theory_model_grounding_does_not_supply_interference_route

theorem fidelity_certificate
    {T : AharonovBohmTypes}
    (context : SemanticContext T)
    (scalar : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalarPotential)
    (covariant : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .covariantPhase)
    (magnetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticInterference)
    (shielding : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shielding)
    (grating : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .grating)
    (practical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalTest)
    (exactScattering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactScattering)
    (interpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretation) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | scalarPotential => exact scalar
  | covariantPhase => exact covariant
  | magneticInterference => exact magnetic
  | shielding => exact shielding
  | grating => exact grating
  | practicalTest => exact practical
  | exactScattering => exact exactScattering
  | interpretation => exact interpretation

end Fidelity

end PhysicsLogic.Papers.AharonovBohm1959
