import PhysicsLogic.Papers.ArovasSchriefferWilczek1984.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ArovasSchriefferWilczek1984

All original source claims preserve Laughlin quasiparticle wavefunctions, adiabatic loop phase, fractional quasihole and quasiparticle charge, two-quasihole exchange, third-particle path dependence, statistical-potential equations, arbitrary flux, and variational qualification.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ArovasSchriefferWilczek1984

open PhysicsLogic.Logic

namespace Fidelity

open FractionalStatisticsFramework.Countermodels

def localizedStatesDependencySteps : List StepId :=
  [.deriveLocalizedStates, .stateQuantumHallSetup, .supplyQuasiparticleStates]

def adiabaticSetupDependencySteps : List StepId :=
  [.deriveAdiabaticSetup, .deriveLocalizedStates, .stateQuantumHallSetup,
   .supplyQuasiparticleStates, .stateAdiabaticLocalInputs]

def adiabaticPhaseDependencySteps : List StepId :=
  [.deriveAdiabaticPhase, .deriveAdiabaticSetup, .deriveLocalizedStates,
   .stateQuantumHallSetup, .supplyQuasiparticleStates, .stateAdiabaticLocalInputs,
   .supplyAdiabaticCalculation]

def quasiholeChargeDependencySteps : List StepId :=
  [.deriveQuasiholeCharge, .stateQuasiholeAdmissibility, .deriveAdiabaticPhase,
   .deriveAdiabaticSetup, .deriveLocalizedStates, .stateQuantumHallSetup,
   .supplyQuasiparticleStates, .stateAdiabaticLocalInputs, .supplyAdiabaticCalculation,
   .supplyDensityCalculation, .supplyQuasiholeChargeCalculation]

def quasiparticleChargeDependencySteps : List StepId :=
  [.deriveQuasiparticleCharge, .deriveLocalizedStates, .stateQuantumHallSetup,
   .supplyQuasiparticleStates, .stateQuasiparticleAdmissibility,
   .supplyQuasiparticleChargeCalculation]

def statisticsSetupDependencySteps : List StepId :=
  [.deriveStatisticsSetup, .deriveAdiabaticPhase, .deriveAdiabaticSetup,
   .deriveLocalizedStates, .stateQuantumHallSetup, .supplyQuasiparticleStates,
   .stateAdiabaticLocalInputs, .supplyAdiabaticCalculation, .stateStatisticsLocalInputs]

def exchangePhaseDependencySteps : List StepId :=
  [.deriveExchangePhase, .deriveStatisticsSetup, .deriveAdiabaticPhase, .deriveAdiabaticSetup,
   .deriveLocalizedStates, .stateQuantumHallSetup, .supplyQuasiparticleStates,
   .stateAdiabaticLocalInputs, .supplyAdiabaticCalculation, .stateStatisticsLocalInputs,
   .supplyStatisticsCalculation]

def fractionalStatisticsDependencySteps : List StepId :=
  [.deriveFractionalStatistics, .deriveExchangePhase, .deriveStatisticsSetup,
   .deriveAdiabaticPhase, .deriveAdiabaticSetup, .deriveLocalizedStates,
   .stateQuantumHallSetup, .supplyQuasiparticleStates, .stateAdiabaticLocalInputs,
   .supplyAdiabaticCalculation, .stateStatisticsLocalInputs, .supplyStatisticsCalculation,
   .stateClassificationBridge, .stateNonintegralFilling]

def pathDependentScopeDependencySteps : List StepId :=
  [.derivePathDependentScope, .stateThirdParticleSetup, .stateThirdParticleAssessment]

def potentialSetupDependencySteps : List StepId :=
  [.statePotentialSetup, .deriveQuasiholeCharge, .stateQuasiholeAdmissibility,
   .deriveAdiabaticPhase, .deriveAdiabaticSetup, .deriveLocalizedStates,
   .stateQuantumHallSetup, .supplyQuasiparticleStates, .stateAdiabaticLocalInputs,
   .supplyAdiabaticCalculation, .supplyDensityCalculation, .supplyQuasiholeChargeCalculation,
   .deriveExchangePhase, .deriveStatisticsSetup, .stateStatisticsLocalInputs,
   .supplyStatisticsCalculation, .deriveFractionalStatistics, .stateClassificationBridge,
   .stateNonintegralFilling]

def potentialReformulationDependencySteps : List StepId :=
  [.derivePotentialReformulation, .statePotentialSetup, .deriveQuasiholeCharge,
   .stateQuasiholeAdmissibility, .deriveAdiabaticPhase, .deriveAdiabaticSetup,
   .deriveLocalizedStates, .stateQuantumHallSetup, .supplyQuasiparticleStates,
   .stateAdiabaticLocalInputs, .supplyAdiabaticCalculation, .supplyDensityCalculation,
   .supplyQuasiholeChargeCalculation, .deriveExchangePhase, .deriveStatisticsSetup,
   .stateStatisticsLocalInputs, .supplyStatisticsCalculation, .deriveFractionalStatistics,
   .stateClassificationBridge, .stateNonintegralFilling, .supplyPotentialCalculation]

def fluxSetupDependencySteps : List StepId :=
  [.deriveFluxSetup, .deriveQuasiholeCharge, .stateQuasiholeAdmissibility,
   .deriveAdiabaticPhase, .deriveAdiabaticSetup, .deriveLocalizedStates,
   .stateQuantumHallSetup, .supplyQuasiparticleStates, .stateAdiabaticLocalInputs,
   .supplyAdiabaticCalculation, .supplyDensityCalculation, .supplyQuasiholeChargeCalculation,
   .stateFluxLocalInputs]

def fluxChargeDependencySteps : List StepId :=
  [.deriveFluxCharge, .deriveFluxSetup, .deriveQuasiholeCharge, .stateQuasiholeAdmissibility,
   .deriveAdiabaticPhase, .deriveAdiabaticSetup, .deriveLocalizedStates,
   .stateQuantumHallSetup, .supplyQuasiparticleStates, .stateAdiabaticLocalInputs,
   .supplyAdiabaticCalculation, .supplyDensityCalculation, .supplyQuasiholeChargeCalculation,
   .stateFluxLocalInputs, .supplyFluxCalculation]

def scopeResultDependencySteps : List StepId :=
  [.retainQualifiedScope, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .stateSetup, expectedSteps := [.stateQuantumHallSetup] },
   { claim := .stateCalculation, expectedSteps := [.supplyQuasiparticleStates] },
   { claim := .localizedStates, expectedSteps := localizedStatesDependencySteps },
   { claim := .adiabaticLocalInputs, expectedSteps := [.stateAdiabaticLocalInputs] },
   { claim := .adiabaticSetup, expectedSteps := adiabaticSetupDependencySteps },
   { claim := .adiabaticCalculation, expectedSteps := [.supplyAdiabaticCalculation] },
   { claim := .adiabaticPhase, expectedSteps := adiabaticPhaseDependencySteps },
   { claim := .densityCalculation, expectedSteps := [.supplyDensityCalculation] },
   { claim := .quasiholeAdmissibility, expectedSteps := [.stateQuasiholeAdmissibility] },
   { claim := .quasiholeChargeCalculation, expectedSteps := [.supplyQuasiholeChargeCalculation] },
   { claim := .quasiholeCharge, expectedSteps := quasiholeChargeDependencySteps },
   { claim := .quasiparticleAdmissibility, expectedSteps := [.stateQuasiparticleAdmissibility] },
   { claim := .quasiparticleChargeCalculation, expectedSteps := [.supplyQuasiparticleChargeCalculation] },
   { claim := .quasiparticleCharge, expectedSteps := quasiparticleChargeDependencySteps },
   { claim := .statisticsLocalInputs, expectedSteps := [.stateStatisticsLocalInputs] },
   { claim := .statisticsSetup, expectedSteps := statisticsSetupDependencySteps },
   { claim := .statisticsCalculation, expectedSteps := [.supplyStatisticsCalculation] },
   { claim := .exchangePhase, expectedSteps := exchangePhaseDependencySteps },
   { claim := .classificationBridge, expectedSteps := [.stateClassificationBridge] },
   { claim := .nonintegralFilling, expectedSteps := [.stateNonintegralFilling] },
   { claim := .fractionalStatistics, expectedSteps := fractionalStatisticsDependencySteps },
   { claim := .thirdParticleSetup, expectedSteps := [.stateThirdParticleSetup] },
   { claim := .thirdParticleAssessment, expectedSteps := [.stateThirdParticleAssessment] },
   { claim := .pathDependentScope, expectedSteps := pathDependentScopeDependencySteps },
   { claim := .potentialSetup, expectedSteps := potentialSetupDependencySteps },
   { claim := .potentialCalculation, expectedSteps := [.supplyPotentialCalculation] },
   { claim := .potentialReformulation, expectedSteps := potentialReformulationDependencySteps },
   { claim := .fluxLocalInputs, expectedSteps := [.stateFluxLocalInputs] },
   { claim := .fluxSetup, expectedSteps := fluxSetupDependencySteps },
   { claim := .fluxCalculation, expectedSteps := [.supplyFluxCalculation] },
   { claim := .fluxCharge, expectedSteps := fluxChargeDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .stateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .stateCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .localizedStates,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .adiabaticLocalInputs,
     expectedStatuses := [.controlledApproximation] },
   { claim := .adiabaticSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .adiabaticCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .adiabaticPhase,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .importedResult] },
   { claim := .densityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .quasiholeAdmissibility,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .quasiholeChargeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .quasiholeCharge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult] },
   { claim := .quasiparticleAdmissibility,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .quasiparticleChargeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .quasiparticleCharge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .statisticsLocalInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .statisticsSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .statisticsCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .exchangePhase,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult] },
   { claim := .classificationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .nonintegralFilling,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fractionalStatistics,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .thirdParticleSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .thirdParticleAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .pathDependentScope,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .potentialSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .potentialCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .potentialReformulation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult, .interpretiveInference] },
   { claim := .fluxLocalInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .fluxSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .fluxCalculation,
     expectedStatuses := [.authorExpectation] },
   { claim := .fluxCharge,
     expectedStatuses := [.authorExpectation, .physicalPrinciple, .paperDerivation, .controlledApproximation, .importedResult] },
   { claim := .scopeAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .scopeResult,
     expectedStatuses := [.logicalRule, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .quasiparticleStates, expectedRoutes := [] },
   { route := .adiabaticCycle, expectedRoutes := [.quasiparticleStates] },
   { route := .quasiholeCharge, expectedRoutes := [.adiabaticCycle] },
   { route := .quasiparticleCharge, expectedRoutes := [.quasiparticleStates] },
   { route := .fractionalStatistics, expectedRoutes := [.adiabaticCycle] },
   { route := .statisticalPotential, expectedRoutes := [.fractionalStatistics, .quasiholeCharge] },
   { route := .arbitraryFluxTube, expectedRoutes := [.quasiholeCharge] },
   { route := .scope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedStatisticalPotentialNotPrintedEquationThirteen
  | namedStatisticalPotentialNotPrintedEquationFourteen
  | namedStatisticalPotentialNotCompleteSourceFormula
  | adiabaticSetupNotCalculatedCyclePhase
  | extraPhaseNotTraversalDurationIndependence
  | exactFractionalValueNotChargeAssignment
  | unitFillingChargeValueNotFractionality
  | fullWindingNotExchangePhase
  | calculatedExchangeNotFractionalClassification
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedStatisticalPotentialNotPrintedEquationThirteen =>
      PaperFidelity.Separates
        (HasNamedStatisticalPotentialAt wrongStatisticalPotentialFormulaReadout)
        (wrongStatisticalPotentialFormulaReadout.EquationThirteenAt)
  | .namedStatisticalPotentialNotPrintedEquationFourteen =>
      PaperFidelity.Separates
        (HasNamedStatisticalPotentialAt wrongStatisticalPotentialFormulaReadout)
        (wrongStatisticalPotentialFormulaReadout.EquationFourteenAt)
  | .namedStatisticalPotentialNotCompleteSourceFormula =>
      PaperFidelity.Separates
        (HasNamedStatisticalPotentialAt wrongStatisticalPotentialFormulaReadout)
        (wrongStatisticalPotentialFormulaReadout.SourceFormulaAt)
  | .adiabaticSetupNotCalculatedCyclePhase =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.setupWithoutCalculatedPhaseModel.SelectedSetupAt)
        (PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.setupWithoutCalculatedPhase.EstablishedAdiabaticCyclePhaseAt PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.setupWithoutCalculatedPhaseModel)
  | .extraPhaseNotTraversalDurationIndependence =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.calculatedPhaseWithoutDurationIndependence.additionalPhaseObtained () () () ())
        (PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.calculatedPhaseWithoutDurationIndependence.EstablishedAdiabaticCyclePhaseAt PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.calculatedPhaseWithoutDurationIndependenceModel)
  | .exactFractionalValueNotChargeAssignment =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentModel.chargeAt PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentModel.quasihole PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentModel.regime = PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentModel.filling * PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentModel.electronChargeMagnitude)
        (PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentContext.FractionalHallQuasiholeChargeRouteApplicableAt PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.missingAssignmentModel)
  | .unitFillingChargeValueNotFractionality =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.unitFillingModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.unitFillingModel.selectedChargeModel)
        (PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.unitFillingContext.EstablishedFractionalHallQuasiholeChargeAt PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.unitFillingModel)
  | .fullWindingNotExchangePhase =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.setupWithoutExchangeCalculation.SelectedSetupAt PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.setupWithoutExchangeCalculationModel)
        (PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.setupWithoutExchangeCalculation.EstablishedPlanarExchangeStatisticsAt PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.setupWithoutExchangeCalculationModel)
  | .calculatedExchangeNotFractionalClassification =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.phasesWithoutFractionalInterpretation.PhaseCalculationAt PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.phasesWithoutFractionalInterpretationModel)
        (PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.phasesWithoutFractionalInterpretation.EstablishedPlanarExchangeStatisticsAt PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.phasesWithoutFractionalInterpretationModel)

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
  | namedStatisticalPotentialNotPrintedEquationThirteen =>
      have witness := a_named_statistical_potential_does_not_supply_equations_thirteen_and_fourteen
      exact ⟨witness.1, witness.2.1⟩
  | namedStatisticalPotentialNotPrintedEquationFourteen =>
      have witness := a_named_statistical_potential_does_not_supply_equations_thirteen_and_fourteen
      exact ⟨witness.1, witness.2.2.1⟩
  | namedStatisticalPotentialNotCompleteSourceFormula =>
      have witness := a_named_statistical_potential_does_not_supply_equations_thirteen_and_fourteen
      exact ⟨witness.1, witness.2.2.2⟩
  | adiabaticSetupNotCalculatedCyclePhase =>
      exact PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.setup_does_not_establish_an_adiabatic_cycle_phase
  | extraPhaseNotTraversalDurationIndependence =>
      exact PhysicsLogic.Framework.AdiabaticCyclePhaseContext.Countermodels.an_extra_phase_alone_does_not_establish_the_shared_result
  | exactFractionalValueNotChargeAssignment =>
      exact PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.exact_fractional_value_without_charge_assignment_is_not_applicable
  | unitFillingChargeValueNotFractionality =>
      have witness := PhysicsLogic.Framework.FractionalHallQuasiholeChargeContext.Countermodels.assignment_and_exact_value_at_unit_filling_do_not_establish_fractionality
      exact ⟨witness.1, witness.2.2⟩
  | fullWindingNotExchangePhase =>
      have witness := PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.setup_and_full_winding_do_not_supply_exchange_phase
      exact ⟨witness.1, witness.2.2⟩
  | calculatedExchangeNotFractionalClassification =>
      have witness := PhysicsLogic.Framework.PlanarExchangeStatisticsContext.Countermodels.calculated_exchange_phase_does_not_classify_itself
      exact ⟨witness.2.1, witness.2.2⟩

theorem fidelity_certificate
    {T : ArovasTypes}
    (context : SemanticContext T)
    (quasiparticleStates : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiparticleStates)
    (adiabaticCycle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCycle)
    (quasiholeCharge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiholeCharge)
    (quasiparticleCharge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiparticleCharge)
    (fractionalStatistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fractionalStatistics)
    (statisticalPotential : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalPotential)
    (arbitraryFluxTube : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryFluxTube)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | quasiparticleStates => exact quasiparticleStates
  | adiabaticCycle => exact adiabaticCycle
  | quasiholeCharge => exact quasiholeCharge
  | quasiparticleCharge => exact quasiparticleCharge
  | fractionalStatistics => exact fractionalStatistics
  | statisticalPotential => exact statisticalPotential
  | arbitraryFluxTube => exact arbitraryFluxTube
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.ArovasSchriefferWilczek1984

