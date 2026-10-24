import PhysicsLogic.Papers.LaughlinHall1981.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for LaughlinHall1981

Landau-gauge energy formulas, ideal and dirty flux insertion, mobility-gap adiabatic following, independently calculated integer transfer, protected Hall response, edge equilibration, and unresolved tunneling remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LaughlinHall1981

open PhysicsLogic.Logic

namespace Fidelity

open IdealStateCenterEnergyFormulaReadout.Countermodels
open HallResistanceCorrectionFormulaReadout.Countermodels
open HallTransportFramework.Countermodels

def currentResultDependencySteps : List StepId :=
  [.deriveCurrentResult, .stateLoopSetup, .calculateCurrentPhaseRigidity]

def idealResultDependencySteps : List StepId :=
  [.deriveIdealResult, .stateIdealSetup, .retainIdealStateCenterEnergySourceFormula,
   .calculateIdealFluxTransfer]

def quantizedTransferDependencySteps : List StepId :=
  [.deriveQuantizedTransfer, .stateLoopSetup, .calculateAdiabaticFollowing,
   .calculateIntegratedTransfer, .calculateIntegerTransfer, .calculateChargeCorrespondence]

def protectedBridgeDependencySteps : List StepId :=
  [.realizeProtectedHallBridge, .deriveCurrentResult, .stateLoopSetup,
   .calculateCurrentPhaseRigidity, .deriveQuantizedTransfer, .calculateAdiabaticFollowing,
   .calculateIntegratedTransfer, .calculateIntegerTransfer, .calculateChargeCorrespondence,
   .supplyConductanceBridge]

def quantizedConductanceDependencySteps : List StepId :=
  [.deriveQuantizedConductance, .stateIdealSetup, .deriveIdealResult,
   .retainIdealStateCenterEnergySourceFormula, .calculateIdealFluxTransfer, .stateLoopSetup,
   .realizeProtectedHallBridge, .deriveCurrentResult, .calculateCurrentPhaseRigidity,
   .deriveQuantizedTransfer, .calculateAdiabaticFollowing, .calculateIntegratedTransfer,
   .calculateIntegerTransfer, .calculateChargeCorrespondence, .supplyConductanceBridge]

def edgeResultDependencySteps : List StepId :=
  [.deriveEdgeResult, .deriveQuantizedConductance, .stateIdealSetup, .deriveIdealResult,
   .retainIdealStateCenterEnergySourceFormula, .calculateIdealFluxTransfer, .stateLoopSetup,
   .realizeProtectedHallBridge, .deriveCurrentResult, .calculateCurrentPhaseRigidity,
   .deriveQuantizedTransfer, .calculateAdiabaticFollowing, .calculateIntegratedTransfer,
   .calculateIntegerTransfer, .calculateChargeCorrespondence, .supplyConductanceBridge,
   .stateEdgeInputs, .calculateEdgeEquilibration]

def errorResultDependencySteps : List StepId :=
  [.deriveErrorResult, .retainFluxOpen, .retainGeometryOpen, .retainTunnelingOpen,
   .stateThermalProposal, .calculateResistanceCorrection]

def completeResultDependencySteps : List StepId :=
  [.deriveCompleteResult, .deriveCurrentResult, .stateLoopSetup,
   .calculateCurrentPhaseRigidity, .deriveIdealResult, .stateIdealSetup,
   .retainIdealStateCenterEnergySourceFormula, .calculateIdealFluxTransfer,
   .deriveQuantizedTransfer, .calculateAdiabaticFollowing, .calculateIntegratedTransfer,
   .calculateIntegerTransfer, .calculateChargeCorrespondence, .deriveQuantizedConductance,
   .realizeProtectedHallBridge, .supplyConductanceBridge, .deriveEdgeResult, .stateEdgeInputs,
   .calculateEdgeEquilibration, .deriveErrorResult, .retainFluxOpen, .retainGeometryOpen,
   .retainTunnelingOpen, .stateThermalProposal, .calculateResistanceCorrection]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .loopSetup, expectedSteps := [.stateLoopSetup] },
   { claim := .currentCalculation, expectedSteps := [.calculateCurrentPhaseRigidity] },
   { claim := .currentResult, expectedSteps := currentResultDependencySteps },
   { claim := .idealSetup, expectedSteps := [.stateIdealSetup] },
   { claim := .idealStateCenterEnergyFormula, expectedSteps := [.retainIdealStateCenterEnergySourceFormula] },
   { claim := .idealCalculation, expectedSteps := [.calculateIdealFluxTransfer] },
   { claim := .idealResult, expectedSteps := idealResultDependencySteps },
   { claim := .followingCalculation, expectedSteps := [.calculateAdiabaticFollowing] },
   { claim := .transportCalculation, expectedSteps := [.calculateIntegratedTransfer] },
   { claim := .indexCalculation, expectedSteps := [.calculateIntegerTransfer] },
   { claim := .correspondenceCalculation, expectedSteps := [.calculateChargeCorrespondence] },
   { claim := .quantizedTransfer, expectedSteps := quantizedTransferDependencySteps },
   { claim := .conductanceBridge, expectedSteps := [.supplyConductanceBridge] },
   { claim := .protectedBridge, expectedSteps := protectedBridgeDependencySteps },
   { claim := .quantizedConductance, expectedSteps := quantizedConductanceDependencySteps },
   { claim := .edgeInputs, expectedSteps := [.stateEdgeInputs] },
   { claim := .edgeCalculation, expectedSteps := [.calculateEdgeEquilibration] },
   { claim := .edgeResult, expectedSteps := edgeResultDependencySteps },
   { claim := .fluxOpen, expectedSteps := [.retainFluxOpen] },
   { claim := .geometryOpen, expectedSteps := [.retainGeometryOpen] },
   { claim := .tunnelingOpen, expectedSteps := [.retainTunnelingOpen] },
   { claim := .thermalProposal, expectedSteps := [.stateThermalProposal] },
   { claim := .correctionCalculation, expectedSteps := [.calculateResistanceCorrection] },
   { claim := .errorResult, expectedSteps := errorResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .loopSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .currentCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .currentResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .idealSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .idealStateCenterEnergyFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .idealCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .idealResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .followingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transportCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .indexCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .correspondenceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .quantizedTransfer,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .conductanceBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .protectedBridge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .quantizedConductance,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .edgeInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .edgeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .edgeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .fluxOpen,
     expectedStatuses := [.openObligation] },
   { claim := .geometryOpen,
     expectedStatuses := [.openObligation] },
   { claim := .tunnelingOpen,
     expectedStatuses := [.openObligation] },
   { claim := .thermalProposal,
     expectedStatuses := [.authorExpectation] },
   { claim := .correctionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .errorResult,
     expectedStatuses := [.paperDerivation, .openObligation, .authorExpectation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .currentAndPhaseRigidity, expectedRoutes := [] },
   { route := .idealFluxTransfer, expectedRoutes := [] },
   { route := .dirtyInteractingQuantization, expectedRoutes := [.currentAndPhaseRigidity, .idealFluxTransfer] },
   { route := .edgeEquilibration, expectedRoutes := [.dirtyInteractingQuantization] },
   { route := .qualifiedErrors, expectedRoutes := [] },
   { route := .completePaper, expectedRoutes := [.currentAndPhaseRigidity, .idealFluxTransfer, .dirtyInteractingQuantization, .edgeEquilibration, .qualifiedErrors] }]

inductive BoundaryId where
  | namedLandauGaugeShiftNotPrintedEquations
  | mobilityGapNotDensityOfStatesGap
  | mobilityGapFollowingNotIntegerTransfer
  | exactGaugeReturnNotSameDirtyInteger
  | allowedDirtyIntegerNotNonzeroTransfer
  | quantizedBulkNotClosedTunnelingScope
  | localizedZeroCurrentNotHallQuantization
  | edgeThermalizationNotHallQuantizationError
  | finiteResistanceDeficitNotPrintedCorrection
  | correctionMagnitudeNotSourceDeficitSign
  | printedCorrectionNotZeroDeficit
  | finiteResistanceCorrectionNotThermalDominance
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedLandauGaugeShiftNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedLandauGaugeStateShiftAt wrongNamedLandauGaugeReadout)
        (wrongNamedLandauGaugeReadout.SourceFormulaAt)
  | .mobilityGapNotDensityOfStatesGap =>
      PaperFidelity.Separates
        (mobilityGapWithLocalizedStatesAtFermi.HasExtendedStateMobilityGap)
        (mobilityGapWithLocalizedStatesAtFermi.HasDensityOfStatesGap)
  | .mobilityGapFollowingNotIntegerTransfer =>
      PaperFidelity.Separates
        (mobilityGapFollowingWithHalfUnitTransfer.HasMobilityGapAndAdiabaticFollowing)
        (mobilityGapFollowingWithHalfUnitTransfer.HasIntegerChargeTransfer)
  | .exactGaugeReturnNotSameDirtyInteger =>
      PaperFidelity.Separates
        (idealTwoElectronTransferWithZeroDirtyTransfer.HasGaugeReturnAndIdealTransfer)
        (idealTwoElectronTransferWithZeroDirtyTransfer.HasSameDirtyTransfer)
  | .allowedDirtyIntegerNotNonzeroTransfer =>
      PaperFidelity.Separates
        (idealTwoElectronTransferWithZeroDirtyTransfer.HasAllowedDirtyIntegerTransfer)
        (idealTwoElectronTransferWithZeroDirtyTransfer.HasNonzeroDirtyIntegerTransfer)
  | .quantizedBulkNotClosedTunnelingScope =>
      PaperFidelity.Separates
        (quantizedBulkWithUnresolvedTunneling.HasQuantizedHallConductance)
        (quantizedBulkWithUnresolvedTunneling.HasClosedTunnelingScope)
  | .localizedZeroCurrentNotHallQuantization =>
      PaperFidelity.Separates
        (localizedZeroCurrentWithoutHallQuantization.HasLocalizedZeroCurrent)
        (localizedZeroCurrentWithoutHallQuantization.HasQuantizedHallConductance)
  | .edgeThermalizationNotHallQuantizationError =>
      PaperFidelity.Separates
        (thermalizedEdgeWithoutHallQuantizationError.HasGapCollapseAndThermalization)
        (thermalizedEdgeWithoutHallQuantizationError.HasEdgeInducedHallError)
  | .finiteResistanceDeficitNotPrintedCorrection =>
      PaperFidelity.Separates
        (reducedHallResistanceWithWrongMagnitude.FormulaDomainAt ∧
          reducedHallResistanceWithWrongMagnitude.MeasuredHallResistanceReducedAt)
        (reducedHallResistanceWithWrongMagnitude.EquationTwelveAt)
  | .correctionMagnitudeNotSourceDeficitSign =>
      PaperFidelity.Separates
        (positiveEquationTwelveCorrection.FormulaDomainAt ∧
          positiveEquationTwelveCorrection.EquationTwelveAt)
        (positiveEquationTwelveCorrection.MeasuredHallResistanceReducedAt)
  | .printedCorrectionNotZeroDeficit =>
      PaperFidelity.Separates
        (originalEquationTwelveReadout.SourceFormulaAt)
        (originalEquationTwelveReadout.hallResistanceChangeValue = 0)
  | .finiteResistanceCorrectionNotThermalDominance =>
      PaperFidelity.Separates
        (finiteResistanceCorrectionWithUnresolvedTunneling.HasFiniteResistanceAndHallDeficit)
        (finiteResistanceCorrectionWithUnresolvedTunneling.HasExcludedCompetingErrorSources)

set_option maxRecDepth 2200000 in
set_option maxHeartbeats 2000000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedLandauGaugeShiftNotPrintedEquations =>
      exact named_landau_gauge_shift_does_not_supply_equations_seven_through_nine
  | mobilityGapNotDensityOfStatesGap =>
      exact mobility_gap_does_not_require_a_density_of_states_gap
  | mobilityGapFollowingNotIntegerTransfer =>
      exact mobility_gap_setup_and_following_do_not_supply_integer_transfer
  | exactGaugeReturnNotSameDirtyInteger =>
      exact exact_gauge_return_does_not_preserve_the_ideal_hall_integer
  | allowedDirtyIntegerNotNonzeroTransfer =>
      exact allowed_dirty_integer_transfer_need_not_be_nonzero
  | quantizedBulkNotClosedTunnelingScope =>
      exact bulk_quantization_does_not_close_tunneling_scope
  | localizedZeroCurrentNotHallQuantization =>
      exact localized_zero_current_does_not_establish_hall_quantization
  | edgeThermalizationNotHallQuantizationError =>
      exact edge_thermalization_does_not_generate_a_hall_quantization_error
  | finiteResistanceDeficitNotPrintedCorrection =>
      obtain ⟨domain, reduced, notFormula⟩ :=
        finite_normal_resistance_and_hall_deficit_do_not_supply_equation_twelve
      exact ⟨⟨domain, reduced⟩, notFormula⟩
  | correctionMagnitudeNotSourceDeficitSign =>
      obtain ⟨domain, magnitude, notReduced⟩ :=
        equation_twelve_magnitude_does_not_determine_the_source_deficit_sign
      exact ⟨⟨domain, magnitude⟩, notReduced⟩
  | printedCorrectionNotZeroDeficit =>
      exact original_equation_twelve_has_a_physical_nonzero_witness
  | finiteResistanceCorrectionNotThermalDominance =>
      exact
        finite_resistance_correction_does_not_establish_thermal_error_dominance

theorem fidelity_certificate
    {T : LaughlinTypes}
    (context : SemanticContext T)
    (currentAndPhaseRigidity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .currentAndPhaseRigidity)
    (idealFluxTransfer : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .idealFluxTransfer)
    (dirtyInteractingQuantization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dirtyInteractingQuantization)
    (edgeEquilibration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .edgeEquilibration)
    (qualifiedErrors : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedErrors)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | currentAndPhaseRigidity => exact currentAndPhaseRigidity
  | idealFluxTransfer => exact idealFluxTransfer
  | dirtyInteractingQuantization => exact dirtyInteractingQuantization
  | edgeEquilibration => exact edgeEquilibration
  | qualifiedErrors => exact qualifiedErrors
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.LaughlinHall1981
