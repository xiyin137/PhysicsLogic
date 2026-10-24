import PhysicsLogic.Papers.Berry1984.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Berry's 1984 Geometrical Phase

The reviewed ledgers retain the adiabatic/interference premise, printed
curvature and phase equations, two-level degeneracy and spin formulas,
transported-box flux formulas, application-specific observation bridges,
and the final qualified synthesis without identifying distinct routes.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Berry1984

open PhysicsLogic.Logic

namespace Fidelity

def adiabaticInterferenceDependencySteps : List StepId :=
  [.deriveAdiabaticResult, .stateAdiabaticSetup,
    .supplyAdiabaticCalculation, .stateInterferenceBridge]

def printedCurvaturePhaseFormulaDependencySteps : List StepId :=
  [.retainPrintedPhaseFormula, .deriveAdiabaticResult,
    .stateAdiabaticSetup, .supplyAdiabaticCalculation,
    .stateInterferenceBridge, .stateCurvatureSetup,
    .supplyCurvatureCalculation]

def interpretedCurvatureHolonomyDependencySteps : List StepId :=
  [.deriveCurvatureResult, .deriveAdiabaticResult,
    .stateAdiabaticSetup, .supplyAdiabaticCalculation,
    .stateInterferenceBridge, .stateCurvatureSetup,
    .supplyCurvatureCalculation, .retainPrintedPhaseFormula,
    .stateHolonomyInterpretationBridge]

def printedTwoLevelDegeneracyFormulaDependencySteps : List StepId :=
  [.retainPrintedDegeneracyFormula, .deriveCurvatureResult,
    .deriveAdiabaticResult, .stateAdiabaticSetup,
    .supplyAdiabaticCalculation, .stateInterferenceBridge,
    .stateCurvatureSetup, .supplyCurvatureCalculation,
    .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
    .stateDegeneracySetup, .supplyDegeneracyCalculation]

def twoLevelDegeneracyApplicationDependencySteps : List StepId :=
  [.deriveDegeneracyResult, .deriveCurvatureResult,
    .deriveAdiabaticResult, .stateAdiabaticSetup,
    .supplyAdiabaticCalculation, .stateInterferenceBridge,
    .stateCurvatureSetup, .supplyCurvatureCalculation,
    .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
    .stateDegeneracySetup, .supplyDegeneracyCalculation,
    .retainPrintedDegeneracyFormula]

def printedSpinFormulaDependencySteps : List StepId :=
  [.retainPrintedSpinFormula, .deriveCurvatureResult,
    .deriveAdiabaticResult, .stateAdiabaticSetup,
    .supplyAdiabaticCalculation, .stateInterferenceBridge,
    .stateCurvatureSetup, .supplyCurvatureCalculation,
    .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
    .stateSpinSetup, .supplySpinCalculation]

def observedSpinApplicationDependencySteps : List StepId :=
  [.deriveSpinResult, .deriveCurvatureResult,
    .deriveAdiabaticResult, .stateAdiabaticSetup,
    .supplyAdiabaticCalculation, .stateInterferenceBridge,
    .stateCurvatureSetup, .supplyCurvatureCalculation,
    .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
    .stateSpinSetup, .supplySpinCalculation,
    .retainPrintedSpinFormula, .stateSpinObservationBridge]

def printedTransportedBoxFluxFormulaDependencySteps : List StepId :=
  [.retainPrintedAharonovBohmFormula, .stateAharonovBohmSetup,
    .supplyAharonovBohmCalculation]

def observedTransportedBoxFluxDependencySteps : List StepId :=
  [.deriveAharonovBohmResult, .stateAharonovBohmSetup,
    .supplyAharonovBohmCalculation, .retainPrintedAharonovBohmFormula,
    .stateAharonovBohmObservationBridge]

def qualifiedCompleteGeometricalPhaseDependencySteps : List StepId :=
  [.deriveScopedConclusion, .deriveAdiabaticResult,
    .stateAdiabaticSetup, .supplyAdiabaticCalculation,
    .stateInterferenceBridge, .deriveCurvatureResult,
    .stateCurvatureSetup, .supplyCurvatureCalculation,
    .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
    .deriveDegeneracyResult, .stateDegeneracySetup,
    .supplyDegeneracyCalculation, .retainPrintedDegeneracyFormula,
    .deriveSpinResult, .stateSpinSetup, .supplySpinCalculation,
    .retainPrintedSpinFormula, .stateSpinObservationBridge,
    .deriveAharonovBohmResult, .stateAharonovBohmSetup,
    .supplyAharonovBohmCalculation, .retainPrintedAharonovBohmFormula,
    .stateAharonovBohmObservationBridge, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .adiabaticResult,
     expectedSteps := adiabaticInterferenceDependencySteps },
   { claim := .phaseFormula,
     expectedSteps := printedCurvaturePhaseFormulaDependencySteps },
   { claim := .curvatureResult,
     expectedSteps := interpretedCurvatureHolonomyDependencySteps },
   { claim := .degeneracyFormula,
     expectedSteps := printedTwoLevelDegeneracyFormulaDependencySteps },
   { claim := .degeneracyResult,
     expectedSteps := twoLevelDegeneracyApplicationDependencySteps },
   { claim := .spinFormula,
     expectedSteps := printedSpinFormulaDependencySteps },
   { claim := .spinResult,
     expectedSteps := observedSpinApplicationDependencySteps },
   { claim := .aharonovBohmFormula,
     expectedSteps := printedTransportedBoxFluxFormulaDependencySteps },
   { claim := .aharonovBohmResult,
     expectedSteps := observedTransportedBoxFluxDependencySteps },
   { claim := .scopedConclusion,
     expectedSteps := qualifiedCompleteGeometricalPhaseDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .adiabaticResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .phaseFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .curvatureResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .degeneracyFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .degeneracyResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .spinFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .spinResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] },
   { claim := .aharonovBohmFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .aharonovBohmResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .scopedConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .adiabaticCycle, expectedRoutes := [] },
   { route := .curvatureFlux, expectedRoutes := [.adiabaticCycle] },
   { route := .nearDegeneracy,
     expectedRoutes := [.curvatureFlux] },
   { route := .spinningParticle,
     expectedRoutes := [.curvatureFlux] },
   { route := .aharonovBohm, expectedRoutes := [] },
   { route := .scope,
     expectedRoutes :=
       [.nearDegeneracy, .spinningParticle, .aharonovBohm] }]

inductive BoundaryId where
  | namedCurvatureFluxNotPrintedPhaseFormula
  | namedTwoLevelReductionNotPrintedFormulaPackage
  | namedSpinPhaseNotPrintedFormulaPackage
  | namedTransportedBoxPhaseNotPrintedFluxPackage
  | slowLocalContinuationNotClosedCycle
  | connectionInvariantNotCurvatureHolonomy
  | completedHolonomyCalculationNotPhysicalSignificance
  | returnedEigenrayNotReturnedEigenvector
  | zeroLocalConnectionNotTrivialClosedFramePhase
  | traceOneAtDegeneracyNotSpectralProjector
  | spectrumNotSelectedBranchAssignment
  | spectrumNotMatchedCurvatureReadout
deriving DecidableEq, Repr

open TwoLevelDegeneracyFormulaReadout
open SpinFormulaReadout
open TransportedBoxFluxFormulaReadout
open GeometricalPhaseFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedCurvatureFluxNotPrintedPhaseFormula =>
      PaperFidelity.Separates
        (Countermodels.hasNamedCurvatureFlux
          Countermodels.wrongPrintedPhaseFormulaModel)
        (Countermodels.realizesPrintedEquationsSixAndNine
          Countermodels.wrongPrintedPhaseFormulaModel)
  | .namedTwoLevelReductionNotPrintedFormulaPackage =>
      PaperFidelity.Separates
        (TwoLevelDegeneracyFormulaReadout.Countermodels.NamedTwoLevelReductionOutputAt
          TwoLevelDegeneracyFormulaReadout.Countermodels.wrongNamedTwoLevelFormulaReadout)
        (TwoLevelDegeneracyFormulaReadout.Countermodels.wrongNamedTwoLevelFormulaReadout.SourceFormulaAt)
  | .namedSpinPhaseNotPrintedFormulaPackage =>
      PaperFidelity.Separates
        (SpinFormulaReadout.Countermodels.NamedSpinPhaseOutputAt
          SpinFormulaReadout.Countermodels.wrongNamedSpinFormulaReadout)
        (SpinFormulaReadout.Countermodels.wrongNamedSpinFormulaReadout.SourceFormulaAt)
  | .namedTransportedBoxPhaseNotPrintedFluxPackage =>
      PaperFidelity.Separates
        (TransportedBoxFluxFormulaReadout.Countermodels.NamedTransportedBoxFluxOutputAt
          TransportedBoxFluxFormulaReadout.Countermodels.wrongNamedTransportedBoxFluxReadout)
        (TransportedBoxFluxFormulaReadout.Countermodels.wrongNamedTransportedBoxFluxReadout.SourceFormulaAt)
  | .slowLocalContinuationNotClosedCycle =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.openCycleModel.cycleIsSlowEnough () () ∧
          PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.openCycleModel.localContinuationDefined () () ())
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.openCycleModel.Setup
  | .connectionInvariantNotCurvatureHolonomy =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connectionWithoutCurvatureModel.Setup ∧
          PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connectionWithoutCurvatureModel.cycleInvariantObtainedFromConnection
            () () () ())
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connectionWithoutCurvatureModel.HolonomyCalculation
  | .completedHolonomyCalculationNotPhysicalSignificance =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.calculationWithoutSignificanceModel.Setup ∧
          PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.calculationWithoutSignificanceModel.HolonomyCalculation)
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.calculationWithoutSignificanceModel.SignificanceBridge
  | .returnedEigenrayNotReturnedEigenvector =>
      PaperFidelity.Separates
        TwoLevelGeometry.Countermodels.ClosedHamiltonianWithReturnedEigenray
        (TwoLevelGeometry.ClosedEigenframe TwoLevelGeometry.realEigenframe)
  | .zeroLocalConnectionNotTrivialClosedFramePhase =>
      PaperFidelity.Separates
        TwoLevelGeometry.Countermodels.ZeroLocalConnectionWithPeriodicGauge
        (TwoLevelGeometry.closedFrameIntegralPhase TwoLevelGeometry.periodicEigenframe = 1)
  | .traceOneAtDegeneracyNotSpectralProjector =>
      PaperFidelity.Separates
        TwoLevelGeometry.Countermodels.TraceOneAtDegeneracy
        (TwoLevelGeometry.upperProjector TwoLevelGeometry.Countermodels.degeneracy *
          TwoLevelGeometry.upperProjector TwoLevelGeometry.Countermodels.degeneracy =
            TwoLevelGeometry.upperProjector TwoLevelGeometry.Countermodels.degeneracy)
  | .spectrumNotSelectedBranchAssignment =>
      PaperFidelity.Separates
        TwoLevelDegeneracyFormulaReadout.Countermodels.BranchLabelsRetainTheSpectrum
        TwoLevelDegeneracyFormulaReadout.Countermodels.branchSwappedReadout.EigenvalueReadoutAt
  | .spectrumNotMatchedCurvatureReadout =>
      PaperFidelity.Separates
        (TwoLevelDegeneracyFormulaReadout.Countermodels.wrongCurvatureReadout.CanonicalHamiltonianAt /\
          TwoLevelDegeneracyFormulaReadout.Countermodels.wrongCurvatureReadout.EigenvalueReadoutAt)
        TwoLevelDegeneracyFormulaReadout.Countermodels.wrongCurvatureReadout.SpectralCurvatureReadoutAt

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedCurvatureFluxNotPrintedPhaseFormula =>
      exact Countermodels.named_curvature_flux_does_not_supply_printed_phase_formula
  | namedTwoLevelReductionNotPrintedFormulaPackage =>
      exact
        TwoLevelDegeneracyFormulaReadout.Countermodels.named_two_level_reduction_does_not_supply_printed_formulas
  | namedSpinPhaseNotPrintedFormulaPackage =>
      exact SpinFormulaReadout.Countermodels.named_spin_phase_does_not_supply_printed_formulas
  | namedTransportedBoxPhaseNotPrintedFluxPackage =>
      exact
        TransportedBoxFluxFormulaReadout.Countermodels.named_transport_box_phase_does_not_supply_printed_formulas
  | slowLocalContinuationNotClosedCycle =>
      obtain ⟨slow, continuation, notSetup⟩ :=
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.slow_local_continuation_does_not_supply_closed_cycle
      exact ⟨⟨slow, continuation⟩, notSetup⟩
  | connectionInvariantNotCurvatureHolonomy =>
      obtain ⟨setup, connection, notCalculation⟩ :=
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connection_invariant_does_not_supply_curvature_route
      exact ⟨⟨setup, connection⟩, notCalculation⟩
  | completedHolonomyCalculationNotPhysicalSignificance =>
      obtain ⟨setup, calculation, notSignificance⟩ :=
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.holonomy_calculation_does_not_supply_physical_significance
      exact ⟨⟨setup, calculation⟩, notSignificance⟩
  | returnedEigenrayNotReturnedEigenvector =>
      exact TwoLevelGeometry.Countermodels.closed_hamiltonian_and_returned_ray_do_not_return_the_real_eigenvector
  | zeroLocalConnectionNotTrivialClosedFramePhase =>
      exact TwoLevelGeometry.Countermodels.zero_nonperiodic_connection_does_not_give_a_trivial_closed_frame_phase
  | traceOneAtDegeneracyNotSpectralProjector =>
      exact TwoLevelGeometry.Countermodels.a_trace_one_matrix_at_degeneracy_is_not_a_spectral_projector
  | spectrumNotSelectedBranchAssignment =>
      exact TwoLevelDegeneracyFormulaReadout.Countermodels.branch_swapping_keeps_the_spectrum_but_not_the_selected_eigenprojectors
  | spectrumNotMatchedCurvatureReadout =>
      exact TwoLevelDegeneracyFormulaReadout.Countermodels.the_actual_spectrum_does_not_identify_an_unmatched_curvature_readout

theorem fidelity_certificate
    {T : BerryTypes}
    (context : SemanticContext T)
    (adiabatic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCycle)
    (curvature : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .curvatureFlux)
    (degeneracy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearDegeneracy)
    (spin : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinningParticle)
    (aharonovBohm : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .aharonovBohm)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | adiabaticCycle => exact adiabatic
  | curvatureFlux => exact curvature
  | nearDegeneracy => exact degeneracy
  | spinningParticle => exact spin
  | aharonovBohm => exact aharonovBohm
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Berry1984
