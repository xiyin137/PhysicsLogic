import PhysicsLogic.Papers.OregRefaelVonOppen2010.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for OregRefaelVonOppen2010

Uniform helical-wire phase formulas, distinct Zeeman, pairing, chemical-potential and pairing-sign interfaces, calculated self-conjugate boundary modes, and proposed experimental and braiding programs remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OregRefaelVonOppen2010

open PhysicsLogic.Logic

namespace Fidelity

open HelicalWireFramework.Countermodels

def uniformResultDependencySteps : List StepId :=
  [.deriveUniformResult, .stateUniformSetup, .supplyUniformCalculation]

def helicalSetupDependencySteps : List StepId :=
  [.deriveHelicalSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateHelicalLocalSetup]

def helicalResultDependencySteps : List StepId :=
  [.deriveHelicalResult, .deriveHelicalSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateHelicalLocalSetup, .supplyHelicalCalculation]

def zeemanSetupDependencySteps : List StepId :=
  [.deriveZeemanSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateZeemanLocalSetup]

def zeemanResultDependencySteps : List StepId :=
  [.deriveZeemanResult, .deriveZeemanSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateZeemanLocalSetup, .supplyZeemanCalculation]

def pairingSetupDependencySteps : List StepId :=
  [.derivePairingSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .statePairingLocalSetup]

def pairingResultDependencySteps : List StepId :=
  [.derivePairingResult, .derivePairingSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .statePairingLocalSetup, .supplyPairingCalculation]

def chemicalSetupDependencySteps : List StepId :=
  [.deriveChemicalSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateChemicalLocalSetup]

def chemicalResultDependencySteps : List StepId :=
  [.deriveChemicalResult, .deriveChemicalSetup, .deriveUniformResult,
   .stateUniformSetup, .supplyUniformCalculation, .stateChemicalLocalSetup,
   .supplyChemicalCalculation]

def signSetupDependencySteps : List StepId :=
  [.deriveSignSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateSignLocalSetup]

def signResultDependencySteps : List StepId :=
  [.deriveSignResult, .deriveSignSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateSignLocalSetup, .supplySignCalculation]

def experimentalSetupDependencySteps : List StepId :=
  [.deriveExperimentalSetup, .deriveChemicalResult, .deriveChemicalSetup,
   .deriveUniformResult, .stateUniformSetup, .supplyUniformCalculation,
   .stateChemicalLocalSetup, .supplyChemicalCalculation, .deriveSignResult,
   .deriveSignSetup, .stateSignLocalSetup, .supplySignCalculation,
   .stateExperimentalLocalSetup]

def experimentalResultDependencySteps : List StepId :=
  [.deriveExperimentalResult, .deriveExperimentalSetup, .deriveChemicalResult,
   .deriveChemicalSetup, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .stateChemicalLocalSetup, .supplyChemicalCalculation,
   .deriveSignResult, .deriveSignSetup, .stateSignLocalSetup, .supplySignCalculation,
   .stateExperimentalLocalSetup, .supplyExperimentalCalculation,
   .stateVortexExpectation, .retainExperimentalOpenScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveUniformResult, .stateUniformSetup,
   .supplyUniformCalculation, .deriveHelicalResult, .deriveHelicalSetup,
   .stateHelicalLocalSetup, .supplyHelicalCalculation, .deriveZeemanResult,
   .deriveZeemanSetup, .stateZeemanLocalSetup, .supplyZeemanCalculation,
   .derivePairingResult, .derivePairingSetup, .statePairingLocalSetup,
   .supplyPairingCalculation, .deriveChemicalResult, .deriveChemicalSetup,
   .stateChemicalLocalSetup, .supplyChemicalCalculation, .deriveSignResult,
   .deriveSignSetup, .stateSignLocalSetup, .supplySignCalculation,
   .deriveExperimentalResult, .deriveExperimentalSetup, .stateExperimentalLocalSetup,
   .supplyExperimentalCalculation, .stateVortexExpectation, .retainExperimentalOpenScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .uniformSetup, expectedSteps := [.stateUniformSetup] },
   { claim := .uniformCalculation, expectedSteps := [.supplyUniformCalculation] },
   { claim := .uniformResult, expectedSteps := uniformResultDependencySteps },
   { claim := .helicalLocalSetup, expectedSteps := [.stateHelicalLocalSetup] },
   { claim := .helicalSetup, expectedSteps := helicalSetupDependencySteps },
   { claim := .helicalCalculation, expectedSteps := [.supplyHelicalCalculation] },
   { claim := .helicalResult, expectedSteps := helicalResultDependencySteps },
   { claim := .zeemanLocalSetup, expectedSteps := [.stateZeemanLocalSetup] },
   { claim := .zeemanSetup, expectedSteps := zeemanSetupDependencySteps },
   { claim := .zeemanCalculation, expectedSteps := [.supplyZeemanCalculation] },
   { claim := .zeemanResult, expectedSteps := zeemanResultDependencySteps },
   { claim := .pairingLocalSetup, expectedSteps := [.statePairingLocalSetup] },
   { claim := .pairingSetup, expectedSteps := pairingSetupDependencySteps },
   { claim := .pairingCalculation, expectedSteps := [.supplyPairingCalculation] },
   { claim := .pairingResult, expectedSteps := pairingResultDependencySteps },
   { claim := .chemicalLocalSetup, expectedSteps := [.stateChemicalLocalSetup] },
   { claim := .chemicalSetup, expectedSteps := chemicalSetupDependencySteps },
   { claim := .chemicalCalculation, expectedSteps := [.supplyChemicalCalculation] },
   { claim := .chemicalResult, expectedSteps := chemicalResultDependencySteps },
   { claim := .signLocalSetup, expectedSteps := [.stateSignLocalSetup] },
   { claim := .signSetup, expectedSteps := signSetupDependencySteps },
   { claim := .signCalculation, expectedSteps := [.supplySignCalculation] },
   { claim := .signResult, expectedSteps := signResultDependencySteps },
   { claim := .experimentalLocalSetup, expectedSteps := [.stateExperimentalLocalSetup] },
   { claim := .experimentalSetup, expectedSteps := experimentalSetupDependencySteps },
   { claim := .experimentalCalculation, expectedSteps := [.supplyExperimentalCalculation] },
   { claim := .vortexExpectation, expectedSteps := [.stateVortexExpectation] },
   { claim := .experimentalOpenScope, expectedSteps := [.retainExperimentalOpenScope] },
   { claim := .experimentalResult, expectedSteps := experimentalResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .uniformSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .uniformCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .uniformResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .helicalLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .helicalSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .helicalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .helicalResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .zeemanLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .zeemanSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .zeemanCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .zeemanResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .pairingLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .pairingSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .pairingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .pairingResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .chemicalLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .chemicalSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .chemicalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chemicalResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .signLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .signSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .signCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .signResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .experimentalLocalSetup,
     expectedStatuses := [.authorExpectation] },
   { claim := .experimentalSetup,
     expectedStatuses := [.authorExpectation, .paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .experimentalCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .vortexExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .experimentalOpenScope,
     expectedStatuses := [.openObligation] },
   { claim := .experimentalResult,
     expectedStatuses := [.openObligation, .authorExpectation, .paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .uniformPhase, expectedRoutes := [] },
   { route := .helicalLiquid, expectedRoutes := [.uniformPhase] },
   { route := .zeemanInterface, expectedRoutes := [.uniformPhase] },
   { route := .pairingInterface, expectedRoutes := [.uniformPhase] },
   { route := .chemicalInterface, expectedRoutes := [.uniformPhase] },
   { route := .pairingSign, expectedRoutes := [.uniformPhase] },
   { route := .experimentalAssessment, expectedRoutes := [.chemicalInterface, .pairingSign] },
   { route := .completeScopedResult, expectedRoutes := [.uniformPhase, .helicalLiquid, .zeemanInterface, .pairingInterface, .chemicalInterface, .pairingSign, .experimentalAssessment] }]

open PhysicsLogic.Framework
open FermionicModeAlgebra

inductive BoundaryId where
  | literalSelfConjugacyNotUnitNormalization
  | printedSecondPhaseNotLiteralSelfConjugacy
  | gappedBulkNotSolvedInterface
  | zeroModeNotMajoranaSelfConjugacy
  | calculatedMajoranaNotBraidingProtocol
  | proposedSignatureNotMaterialRealization
  | wireAxesNotPrintedBdGHamiltonian
  | positiveMassNotPerpendicularZeemanField
  | linearGapCrossingNotGradientCommutator
  | oscillatorZeroModeNotGappedOtherBranch
  | oppositeBulkPhasesNotPrintedDecayRates
  | printedDecayRatesNotWavefunctionMatching
  | weakSmoothBackscatteringNotStrictLocalProhibition
  | centralSpinGapNotPairingSignDoublet
  | weakCouplingNotExactlyDegenerateMajoranas
  | fractionalJosephsonPeriodNotConventionalPeriod
  | helicalConductanceNotOutsideGapPlateau
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .literalSelfConjugacyNotUnitNormalization =>
      PaperFidelity.Separates
        (FermionicModeAlgebra.Countermodels.twoOrbitals.NonvacuousLinearMajoranaAt
          FermionicModeAlgebra.Countermodels.spinCoefficients)
        (FermionicModeAlgebra.Countermodels.twoOrbitals.linearOperator
            FermionicModeAlgebra.Countermodels.spinCoefficients *
          FermionicModeAlgebra.Countermodels.twoOrbitals.linearOperator
            FermionicModeAlgebra.Countermodels.spinCoefficients = (1 : Operator (Fin 4)))
  | .printedSecondPhaseNotLiteralSelfConjugacy =>
      PaperFidelity.Separates
        (FermionicModeAlgebra.Countermodels.twoOrbitals.NonvacuousLinearMajoranaAt
            FermionicModeAlgebra.Countermodels.oppositeSpinCoefficients ∧
          star (LinearInterfaceFormulaReadout.printedSecondCrossingOperator
            FermionicModeAlgebra.Countermodels.twoOrbitals) =
          -(LinearInterfaceFormulaReadout.printedSecondCrossingOperator
            FermionicModeAlgebra.Countermodels.twoOrbitals))
        (SelfConjugateAt (LinearInterfaceFormulaReadout.printedSecondCrossingOperator
          FermionicModeAlgebra.Countermodels.twoOrbitals))
  | .gappedBulkNotSolvedInterface =>
      PaperFidelity.Separates
        (gappedBulk gappedBulkWithoutBoundarySolution)
        (solvedBoundaryMode gappedBulkWithoutBoundarySolution)
  | .zeroModeNotMajoranaSelfConjugacy =>
      PaperFidelity.Separates
        (zeroEnergyBoundState zeroEnergyWithoutSelfConjugacy)
        (selfConjugateMode zeroEnergyWithoutSelfConjugacy)
  | .calculatedMajoranaNotBraidingProtocol =>
      PaperFidelity.Separates
        (calculatedMajoranaMode majoranaWithoutBraidingProtocol)
        (completedBraidingProtocol majoranaWithoutBraidingProtocol)
  | .proposedSignatureNotMaterialRealization =>
      PaperFidelity.Separates
        (experimentalSignatureProposed signatureWithoutMaterialRealization)
        (materialRealization signatureWithoutMaterialRealization)
  | .wireAxesNotPrintedBdGHamiltonian =>
      PaperFidelity.Separates
        (0 < wrongSpinOrbitHamiltonianCoefficient.electronMassValue ∧
          wrongSpinOrbitHamiltonianCoefficient.SourceAxesAt)
        wrongSpinOrbitHamiltonianCoefficient.EquationHZeroAt
  | .positiveMassNotPerpendicularZeemanField =>
      PaperFidelity.Separates
        (0 < parallelSpinOrbitAndZeemanAxes.electronMassValue)
        parallelSpinOrbitAndZeemanAxes.SourceAxesAt
  | .linearGapCrossingNotGradientCommutator =>
      PaperFidelity.Separates
        linearCrossingWithoutGradientCommutator.LinearGapCrossingAt
        linearCrossingWithoutGradientCommutator.SourceGradientCommutatorAt
  | .oscillatorZeroModeNotGappedOtherBranch =>
      PaperFidelity.Separates
        (zeroOscillatorModeWithoutExcitedGap.minusOscillatorEnergySquaredAt 0 = 0)
        (0 < zeroOscillatorModeWithoutExcitedGap.plusOscillatorEnergySquaredAt 0)
  | .oppositeBulkPhasesNotPrintedDecayRates =>
      PaperFidelity.Separates
        chemicalPhaseBoundaryWithoutPrintedDecayRates.OppositeBulkPhasesAt
        chemicalPhaseBoundaryWithoutPrintedDecayRates.PrintedDecayRatesAt
  | .printedDecayRatesNotWavefunctionMatching =>
      PaperFidelity.Separates
        correctDecayWithoutChemicalMatchingCoefficients.PrintedDecayRatesAt
        correctDecayWithoutChemicalMatchingCoefficients.EquationMuMatchingCoefficientsAt
  | .weakSmoothBackscatteringNotStrictLocalProhibition =>
      PaperFidelity.Separates
        (SmoothBackscatteringSuppressedAt
          weakSmoothButNonzeroLocalBackscattering)
        (LocalBackscatteringStrictlyForbiddenAt
          weakSmoothButNonzeroLocalBackscattering)
  | .centralSpinGapNotPairingSignDoublet =>
      PaperFidelity.Separates
        (centralSpinGapWithOnlyOnePairingSignMode.pairingMagnitudeValue <
          centralSpinGapWithOnlyOnePairingSignMode.zeemanGapValue)
        centralSpinGapWithOnlyOnePairingSignMode.PairingSignDoubletAt
  | .weakCouplingNotExactlyDegenerateMajoranas =>
      PaperFidelity.Separates
        (TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout
          |>.PairingSignDoubletAt)
        (PairingModesRemainExactlyDegenerateAt
          TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout)
  | .fractionalJosephsonPeriodNotConventionalPeriod =>
      PaperFidelity.Separates
        (TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout
          |>.FractionalJosephsonFluxPeriodsAt)
        (FractionalAndConventionalFluxPeriodsAgreeAt
          TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout)
  | .helicalConductanceNotOutsideGapPlateau =>
      PaperFidelity.Separates
        (TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout
          |>.CleanConductancePlateausAt)
        (InsideAndOutsideConductancePlateausAgreeAt
          TransportAndPairingSignatureReadout.originalTransportAndPairingSignatureReadout)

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
  | literalSelfConjugacyNotUnitNormalization =>
      exact ⟨FermionicModeAlgebra.Countermodels.self_conjugacy_does_not_fix_the_majorana_normalization.1,
        FermionicModeAlgebra.Countermodels.self_conjugacy_does_not_fix_the_majorana_normalization.2.2⟩
  | printedSecondPhaseNotLiteralSelfConjugacy =>
      have convention := LinearInterfaceFormulaReadout.printed_second_crossing_needs_an_explicit_self_conjugate_phase
        FermionicModeAlgebra.Countermodels.twoOrbitals FermionicModeAlgebra.Countermodels.actual_two_orbital_car
      exact ⟨⟨FermionicModeAlgebra.Countermodels.actual_spin_coefficients_give_nonvacuous_majoranas.2,
        convention.1⟩, convention.2.1⟩
  | gappedBulkNotSolvedInterface =>
      exact a_gapped_bulk_phase_does_not_solve_the_interface_equation
  | zeroModeNotMajoranaSelfConjugacy =>
      exact a_zero_energy_bound_state_is_not_automatically_majorana
  | calculatedMajoranaNotBraidingProtocol =>
      exact a_calculated_majorana_mode_does_not_complete_a_braiding_protocol
  | proposedSignatureNotMaterialRealization =>
      exact a_proposed_signature_does_not_establish_material_realization
  | wireAxesNotPrintedBdGHamiltonian =>
      exact selected_wire_axes_do_not_supply_printed_bdg_hamiltonian
  | positiveMassNotPerpendicularZeemanField =>
      exact positive_mass_does_not_make_zeeman_field_perpendicular
  | linearGapCrossingNotGradientCommutator =>
      exact linear_gap_crossing_does_not_supply_gradient_commutator
  | oscillatorZeroModeNotGappedOtherBranch =>
      exact oscillator_zero_mode_does_not_imply_gapped_other_branch
  | oppositeBulkPhasesNotPrintedDecayRates =>
      exact opposite_bulk_phases_do_not_supply_interface_decay_rates
  | printedDecayRatesNotWavefunctionMatching =>
      exact printed_decay_rates_do_not_supply_piecewise_matching_coefficients
  | weakSmoothBackscatteringNotStrictLocalProhibition =>
      exact weak_smooth_backscattering_does_not_forbid_local_backscattering
  | centralSpinGapNotPairingSignDoublet =>
      exact persistent_central_gap_does_not_imply_pairing_sign_doublet
  | weakCouplingNotExactlyDegenerateMajoranas =>
      exact weak_coupling_splits_the_two_pairing_sign_majorana_modes
  | fractionalJosephsonPeriodNotConventionalPeriod =>
      exact fractional_josephson_period_is_not_conventional_period
  | helicalConductanceNotOutsideGapPlateau =>
      exact helical_and_ordinary_conductance_plateaus_are_distinct

theorem fidelity_certificate
    {T : OregTypes}
    (context : SemanticContext T)
    (uniformPhase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uniformPhase)
    (helicalLiquid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .helicalLiquid)
    (zeemanInterface : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeemanInterface)
    (pairingInterface : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pairingInterface)
    (chemicalInterface : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chemicalInterface)
    (pairingSign : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pairingSign)
    (experimentalAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalAssessment)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | uniformPhase => exact uniformPhase
  | helicalLiquid => exact helicalLiquid
  | zeemanInterface => exact zeemanInterface
  | pairingInterface => exact pairingInterface
  | chemicalInterface => exact chemicalInterface
  | pairingSign => exact pairingSign
  | experimentalAssessment => exact experimentalAssessment
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.OregRefaelVonOppen2010
