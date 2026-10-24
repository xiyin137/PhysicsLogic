import PhysicsLogic.Papers.Laughlin1983.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Laughlin's 1983 Quantum Hall Paper

The reviewed argument keeps the printed many-body wavefunction and plasma
mapping, independent variational evidence, distinct screening/counting and
approximate quasielectron charge calculations, excitation algebra, gapped
fluid interpretation, localization, Hall response, and unresolved scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Laughlin1983

open PhysicsLogic.Logic

namespace Fidelity

def printedJastrowWavefunctionDependencySteps : List StepId :=
  [.deriveEquationSixWavefunction, .stateTrialSetup,
    .supplyTrialCalculation]

def antisymmetricFractionalFillingDependencySteps : List StepId :=
  [.deriveAntisymmetricFilling, .stateTrialSetup, .supplyTrialCalculation]

def independentVariationalEvidenceDependencySteps : List StepId :=
  [.deriveRobustSupport, .stateFiniteEvidence,
    .supplyDiagonalizationCalculation, .stateEnergyEvidence,
    .supplyEnergyCalculation, .stateEvidenceIndependence]

def printedPlasmaMappingDependencySteps : List StepId :=
  [.derivePlasmaMapping, .deriveJastrowIdentity, .stateTrialSetup,
    .supplyTrialCalculation, .deriveEquationSixWavefunction,
    .supplyPlasmaCalculation]

def interpretedUniformQuantumFluidDependencySteps : List StepId :=
  [.deriveUniformQuantumFluid, .derivePlasmaMapping,
    .deriveJastrowIdentity, .stateTrialSetup, .supplyTrialCalculation,
    .deriveEquationSixWavefunction, .supplyPlasmaCalculation,
    .deriveFluidPhase, .supplyFluidAssessment, .stateQuantumBridge]

def screenedQuasiholeFractionalChargeDependencySteps : List StepId :=
  [.deriveScreeningCharge, .stateFluxSetup, .derivePlasmaMapping,
    .deriveJastrowIdentity, .stateTrialSetup, .supplyTrialCalculation,
    .deriveEquationSixWavefunction, .supplyPlasmaCalculation,
    .deriveQuasiholeInsertion, .supplyFluxCalculation,
    .stateCompleteScreening, .supplyScreeningCalculation]

def independentlyCountedFractionalChargeDependencySteps : List StepId :=
  [.deriveCountingCharge, .stateCountingSetup,
    .deriveAntisymmetricFilling, .stateTrialSetup,
    .supplyTrialCalculation, .stateCountingInputs,
    .supplyCountingCalculation]

def approximateQuasielectronChargeDependencySteps : List StepId :=
  [.deriveQuasielectronCharge, .derivePlasmaMapping,
    .deriveJastrowIdentity, .stateTrialSetup, .supplyTrialCalculation,
    .deriveEquationSixWavefunction, .supplyPlasmaCalculation,
    .deriveAntisymmetricFilling, .stateQuasielectronSetup,
    .stateCompleteScreening, .supplyQuasielectronCalculation]

def independentFractionalChargeAgreementDependencySteps : List StepId :=
  [.deriveChargeAgreement, .deriveScreeningCharge, .stateFluxSetup,
    .derivePlasmaMapping, .deriveJastrowIdentity, .stateTrialSetup,
    .supplyTrialCalculation, .deriveEquationSixWavefunction,
    .supplyPlasmaCalculation, .deriveQuasiholeInsertion,
    .supplyFluxCalculation, .stateCompleteScreening,
    .supplyScreeningCalculation, .deriveCountingCharge,
    .stateCountingSetup, .deriveAntisymmetricFilling,
    .stateCountingInputs, .supplyCountingCalculation]

def symmetricExcitationAlgebraDependencySteps : List StepId :=
  [.deriveStateSpaceGeneration, .deriveJastrowIdentity,
    .stateTrialSetup, .supplyTrialCalculation, .stateAlgebraSetup,
    .supplyAlgebraCalculation]

def gappedFluidAndLosslessTransportDependencySteps : List StepId :=
  [.deriveTransportConclusion, .stateCompressionSetup,
    .deriveUniformQuantumFluid, .derivePlasmaMapping,
    .deriveJastrowIdentity, .stateTrialSetup, .supplyTrialCalculation,
    .deriveEquationSixWavefunction, .supplyPlasmaCalculation,
    .deriveFluidPhase, .supplyFluidAssessment, .stateQuantumBridge,
    .stateCompressionInputs, .supplyTransportCalculation]

def preservedLocalizedFractionalChargeDependencySteps : List StepId :=
  [.stateLocalizedCharge, .deriveScreeningCharge, .stateFluxSetup,
    .derivePlasmaMapping, .deriveJastrowIdentity, .stateTrialSetup,
    .supplyTrialCalculation, .deriveEquationSixWavefunction,
    .supplyPlasmaCalculation, .deriveQuasiholeInsertion,
    .supplyFluxCalculation, .stateCompleteScreening,
    .supplyScreeningCalculation, .stateLocalizedAdmissibility,
    .stateChargePreservation]

def impurityLocalizedFractionalHallPlateauDependencySteps : List StepId :=
  [.deriveHallPlateau, .stateLocalizedCharge, .deriveScreeningCharge,
    .stateFluxSetup, .derivePlasmaMapping, .deriveJastrowIdentity,
    .stateTrialSetup, .supplyTrialCalculation,
    .deriveEquationSixWavefunction, .supplyPlasmaCalculation,
    .deriveQuasiholeInsertion, .supplyFluxCalculation,
    .stateCompleteScreening, .supplyScreeningCalculation,
    .stateLocalizedAdmissibility, .stateChargePreservation,
    .stateImpurityLocalization, .stateGaugeRelation,
    .supplyHallCalculation]

def unresolvedQuantumHallScopeDependencySteps : List StepId :=
  [.retainQualifiedScope, .statePaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .wavefunctionFormula,
     expectedSteps := printedJastrowWavefunctionDependencySteps },
   { claim := .antisymmetricFilling,
     expectedSteps := antisymmetricFractionalFillingDependencySteps },
   { claim := .robustSupport,
     expectedSteps := independentVariationalEvidenceDependencySteps },
   { claim := .plasmaMapping,
     expectedSteps := printedPlasmaMappingDependencySteps },
   { claim := .quantumFluid,
     expectedSteps := interpretedUniformQuantumFluidDependencySteps },
   { claim := .screeningCharge,
     expectedSteps := screenedQuasiholeFractionalChargeDependencySteps },
   { claim := .countingCharge,
     expectedSteps := independentlyCountedFractionalChargeDependencySteps },
   { claim := .quasielectronCharge,
     expectedSteps := approximateQuasielectronChargeDependencySteps },
   { claim := .chargeAgreement,
     expectedSteps := independentFractionalChargeAgreementDependencySteps },
   { claim := .stateSpaceGeneration,
     expectedSteps := symmetricExcitationAlgebraDependencySteps },
   { claim := .transportConclusion,
     expectedSteps := gappedFluidAndLosslessTransportDependencySteps },
   { claim := .localizedCharge,
     expectedSteps := preservedLocalizedFractionalChargeDependencySteps },
   { claim := .hallPlateau,
     expectedSteps := impurityLocalizedFractionalHallPlateauDependencySteps },
   { claim := .scopeConclusion,
     expectedSteps := unresolvedQuantumHallScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .wavefunctionFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .antisymmetricFilling,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .robustSupport,
     expectedStatuses := [.interpretiveInference,
       .controlledApproximation, .paperDerivation] },
   { claim := .plasmaMapping,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .quantumFluid,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult, .interpretiveInference] },
   { claim := .screeningCharge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .countingCharge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .quasielectronCharge,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple] },
   { claim := .chargeAgreement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .stateSpaceGeneration,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .transportConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult, .interpretiveInference] },
   { claim := .localizedCharge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .hallPlateau,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .scopeConclusion,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .trialStateConstruction, expectedRoutes := [] },
   { route := .variationalSupport, expectedRoutes := [] },
   { route := .plasmaFluid, expectedRoutes := [.trialStateConstruction] },
   { route := .screeningFractionalCharge,
     expectedRoutes := [.plasmaFluid] },
   { route := .countingFractionalCharge,
     expectedRoutes := [.trialStateConstruction] },
   { route := .quasielectronApproximation,
     expectedRoutes := [.trialStateConstruction,
       .screeningFractionalCharge] },
   { route := .excitationAlgebra,
     expectedRoutes := [.trialStateConstruction] },
   { route := .transportHallAndScope,
     expectedRoutes := [.plasmaFluid, .screeningFractionalCharge,
       .countingFractionalCharge] }]

inductive BoundaryId where
  | namedJastrowStateNotPrintedEquationSix
  | namedPlasmaMappingNotPrintedEquationsSevenAndEight
  | variationalSupportNotExactGroundState
  | plasmaMappingNotQuantumIncompressibility
  | incompressibilityNotLocalizedFractionalExcitations
  | incompressibilityNotFractionalHallPlateau
  | exactFractionalValueNotFunctionalChargeAssignment
  | unitFillingChargeAssignmentNotFractionalCharge
  | excitationGapNotIncompressibleFluidInterpretation
deriving DecidableEq, Repr

open QuantumHallFramework.Countermodels
open PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels
open PhysicsLogic.Framework.GappedIncompressibleFluidContext.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedJastrowStateNotPrintedEquationSix =>
      PaperFidelity.Separates
        (hasNamedJastrowState wrongEquationSixWavefunctionModel)
        (retainsEquationSixWavefunction wrongEquationSixWavefunctionModel)
  | .namedPlasmaMappingNotPrintedEquationsSevenAndEight =>
      PaperFidelity.Separates
        (hasNamedBoltzmannPlasmaMapping wrongNamedBoltzmannPlasmaMapping)
        (retainsEquationsSevenAndEight wrongNamedBoltzmannPlasmaMapping)
  | .variationalSupportNotExactGroundState =>
      PaperFidelity.Separates
        (HasVariationalTrialSupportAt supportedTrialStateWithNonzeroResidual)
        (IsExactGroundStateAt supportedTrialStateWithNonzeroResidual)
  | .plasmaMappingNotQuantumIncompressibility =>
      PaperFidelity.Separates
        (HasPlasmaRepresentationAt plasmaRepresentationWithoutQuantumGap)
        (HasQuantumIncompressibilityBridgeAt
          plasmaRepresentationWithoutQuantumGap)
  | .incompressibilityNotLocalizedFractionalExcitations =>
      PaperFidelity.Separates
        (HasIncompressibleFluidAt incompressibleFluidWithoutLocalizedPlateau)
        (HasLocalizedFractionalExcitationsAt
          incompressibleFluidWithoutLocalizedPlateau)
  | .incompressibilityNotFractionalHallPlateau =>
      PaperFidelity.Separates
        (HasIncompressibleFluidAt incompressibleFluidWithoutLocalizedPlateau)
        (HasHallPlateauAt incompressibleFluidWithoutLocalizedPlateau)
  | .exactFractionalValueNotFunctionalChargeAssignment =>
      PaperFidelity.Separates
        (missingAssignmentModel.chargeAt
            missingAssignmentModel.quasihole missingAssignmentModel.regime =
          missingAssignmentModel.filling *
            missingAssignmentModel.electronChargeMagnitude)
        (missingAssignmentContext.FractionalHallQuasiholeChargeRouteApplicableAt
          missingAssignmentModel)
  | .unitFillingChargeAssignmentNotFractionalCharge =>
      PaperFidelity.Separates
        (unitFillingModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
            unitFillingModel.selectedChargeModel ∧
          unitFillingModel.chargeAt
              unitFillingModel.quasihole unitFillingModel.regime =
            unitFillingModel.filling *
              unitFillingModel.electronChargeMagnitude)
        (unitFillingContext.EstablishedFractionalHallQuasiholeChargeAt
          unitFillingModel)
  | .excitationGapNotIncompressibleFluidInterpretation =>
      PaperFidelity.Separates
        (gapWithoutInterpretationModel.excitationSpectrumGapped
          gapWithoutInterpretationModel.description
            gapWithoutInterpretationModel.fluid
              gapWithoutInterpretationModel.regime)
        (gapWithoutInterpretationModel.incompressibleQuantumFluid
          gapWithoutInterpretationModel.fluid
            gapWithoutInterpretationModel.regime)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedJastrowStateNotPrintedEquationSix =>
      exact named_jastrow_state_does_not_supply_equation_six_wavefunction
  | namedPlasmaMappingNotPrintedEquationsSevenAndEight =>
      exact
        named_boltzmann_plasma_mapping_does_not_supply_equations_seven_and_eight
  | variationalSupportNotExactGroundState =>
      exact variational_support_does_not_establish_exact_ground_state
  | plasmaMappingNotQuantumIncompressibility =>
      exact plasma_mapping_alone_does_not_establish_quantum_incompressibility
  | incompressibilityNotLocalizedFractionalExcitations =>
      obtain ⟨fluid, notLocalized, _noPlateau⟩ :=
        incompressibility_alone_does_not_establish_fractional_hall_plateau
      exact ⟨fluid, notLocalized⟩
  | incompressibilityNotFractionalHallPlateau =>
      obtain ⟨fluid, _notLocalized, noPlateau⟩ :=
        incompressibility_alone_does_not_establish_fractional_hall_plateau
      exact ⟨fluid, noPlateau⟩
  | exactFractionalValueNotFunctionalChargeAssignment =>
      exact exact_fractional_value_without_charge_assignment_is_not_applicable
  | unitFillingChargeAssignmentNotFractionalCharge =>
      obtain ⟨assignment, exactValue, notFractional⟩ :=
        assignment_and_exact_value_at_unit_filling_do_not_establish_fractionality
      exact ⟨⟨assignment, exactValue⟩, notFractional⟩
  | excitationGapNotIncompressibleFluidInterpretation =>
      obtain ⟨gap, notFluid, _notSuppressed⟩ :=
        an_excitation_gap_does_not_definitionally_supply_fluid_interpretation
      exact ⟨gap, notFluid⟩

theorem fidelity_certificate
    {T : LaughlinTypes}
    (context : SemanticContext T)
    (trial : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .trialStateConstruction)
    (variational : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalSupport)
    (plasma : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .plasmaFluid)
    (screening : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .screeningFractionalCharge)
    (counting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .countingFractionalCharge)
    (quasielectron : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasielectronApproximation)
    (algebra : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitationAlgebra)
    (transport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transportHallAndScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | trialStateConstruction => exact trial
  | variationalSupport => exact variational
  | plasmaFluid => exact plasma
  | screeningFractionalCharge => exact screening
  | countingFractionalCharge => exact counting
  | quasielectronApproximation => exact quasielectron
  | excitationAlgebra => exact algebra
  | transportHallAndScope => exact transport

end Fidelity

end PhysicsLogic.Papers.Laughlin1983
