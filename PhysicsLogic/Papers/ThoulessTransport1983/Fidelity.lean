import PhysicsLogic.Papers.ThoulessTransport1983.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ThoulessTransport1983

All original source claims preserve printed filled-band current and curvature transport formulas, finite-torus versus infinite-band quantization, gap-dependent topological index, node crossings, phase-dependent gap closures, and unconstrained alternating-soliton charge.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ThoulessTransport1983

open PhysicsLogic.Logic

namespace Fidelity

open ParticleTransportFramework.Countermodels
open PhysicsLogic.Framework.AdiabaticCycleTransportContext.Countermodels

def currentFormulaDependencySteps : List StepId :=
  [.retainPrintedCurrentFormula, .stateInfiniteSetup, .calculateAdiabaticCurrents]

def currentResultDependencySteps : List StepId :=
  [.deriveCurrentResult, .stateInfiniteSetup, .calculateAdiabaticCurrents,
   .retainPrintedCurrentFormula]

def torusResultDependencySteps : List StepId :=
  [.deriveTorusResult, .stateTorusExample, .calculateTorusTransfer]

def quantizedTransportDependencySteps : List StepId :=
  [.deriveQuantizedTransport, .stateInfiniteSetup, .calculateBandFollowing,
   .calculateFilledBandTransport, .calculateChernIndex, .calculateParticleCorrespondence]

def transportFormulaDependencySteps : List StepId :=
  [.retainPrintedTransportFormula, .stateTransportIntegral]

def chernCalculationDependencySteps : List StepId :=
  [.calculateBlochChernReading, .deriveQuantizedTransport, .stateInfiniteSetup,
   .calculateBandFollowing, .calculateFilledBandTransport, .calculateChernIndex,
   .calculateParticleCorrespondence, .stateBlochSubstitution, .stateTransportIntegral,
   .supplyTopologicalIndexCalculation]

def nodeCalculationDependencySteps : List StepId :=
  [.calculateNodeFluxReading, .deriveQuantizedTransport, .stateInfiniteSetup,
   .calculateBandFollowing, .calculateFilledBandTransport, .calculateChernIndex,
   .calculateParticleCorrespondence, .stateBlochSubstitution, .stateTransportIntegral,
   .supplyTopologicalIndexCalculation]

def topologyResultDependencySteps : List StepId :=
  [.deriveTopologyResult, .calculateBlochChernReading, .deriveQuantizedTransport,
   .stateInfiniteSetup, .calculateBandFollowing, .calculateFilledBandTransport,
   .calculateChernIndex, .calculateParticleCorrespondence, .stateBlochSubstitution,
   .stateTransportIntegral, .supplyTopologicalIndexCalculation, .calculateNodeFluxReading,
   .retainPrintedTransportFormula]

def competingResultDependencySteps : List StepId :=
  [.deriveCompetingResult, .stateCompetingSetup, .calculatePhaseInteger,
   .calculateTranslationRelation, .retainGapClosureQualification,
   .retainHalfIntegerQualification, .stateIncommensurateExpectation]

def solitonResultDependencySteps : List StepId :=
  [.deriveSolitonResult, .deriveQuantizedTransport, .stateInfiniteSetup,
   .calculateBandFollowing, .calculateFilledBandTransport, .calculateChernIndex,
   .calculateParticleCorrespondence, .stateTypeAScope, .stateTypeBSetup,
   .calculateSolitonTranslations, .calculatePrangeRelation]

def completeResultDependencySteps : List StepId :=
  [.deriveCompleteResult, .deriveCurrentResult, .stateInfiniteSetup,
   .calculateAdiabaticCurrents, .retainPrintedCurrentFormula, .deriveTorusResult,
   .stateTorusExample, .calculateTorusTransfer, .deriveQuantizedTransport,
   .calculateBandFollowing, .calculateFilledBandTransport, .calculateChernIndex,
   .calculateParticleCorrespondence, .deriveTopologyResult, .calculateBlochChernReading,
   .stateBlochSubstitution, .stateTransportIntegral, .supplyTopologicalIndexCalculation,
   .calculateNodeFluxReading, .retainPrintedTransportFormula, .deriveCompetingResult,
   .stateCompetingSetup, .calculatePhaseInteger, .calculateTranslationRelation,
   .retainGapClosureQualification, .retainHalfIntegerQualification,
   .stateIncommensurateExpectation, .deriveSolitonResult, .stateTypeAScope, .stateTypeBSetup,
   .calculateSolitonTranslations, .calculatePrangeRelation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .infiniteSetup, expectedSteps := [.stateInfiniteSetup] },
   { claim := .currentCalculation, expectedSteps := [.calculateAdiabaticCurrents] },
   { claim := .currentFormula, expectedSteps := currentFormulaDependencySteps },
   { claim := .currentResult, expectedSteps := currentResultDependencySteps },
   { claim := .torusExample, expectedSteps := [.stateTorusExample] },
   { claim := .torusCalculation, expectedSteps := [.calculateTorusTransfer] },
   { claim := .torusResult, expectedSteps := torusResultDependencySteps },
   { claim := .followingCalculation, expectedSteps := [.calculateBandFollowing] },
   { claim := .transportCalculation, expectedSteps := [.calculateFilledBandTransport] },
   { claim := .indexCalculation, expectedSteps := [.calculateChernIndex] },
   { claim := .correspondenceCalculation, expectedSteps := [.calculateParticleCorrespondence] },
   { claim := .quantizedTransport, expectedSteps := quantizedTransportDependencySteps },
   { claim := .blochSubstitution, expectedSteps := [.stateBlochSubstitution] },
   { claim := .transportIntegral, expectedSteps := [.stateTransportIntegral] },
   { claim := .transportFormula, expectedSteps := transportFormulaDependencySteps },
   { claim := .topologyCalculation, expectedSteps := [.supplyTopologicalIndexCalculation] },
   { claim := .chernCalculation, expectedSteps := chernCalculationDependencySteps },
   { claim := .nodeCalculation, expectedSteps := nodeCalculationDependencySteps },
   { claim := .topologyResult, expectedSteps := topologyResultDependencySteps },
   { claim := .competingSetup, expectedSteps := [.stateCompetingSetup] },
   { claim := .phaseInteger, expectedSteps := [.calculatePhaseInteger] },
   { claim := .translationRelation, expectedSteps := [.calculateTranslationRelation] },
   { claim := .gapClosure, expectedSteps := [.retainGapClosureQualification] },
   { claim := .halfInteger, expectedSteps := [.retainHalfIntegerQualification] },
   { claim := .incommensurateExpectation, expectedSteps := [.stateIncommensurateExpectation] },
   { claim := .competingResult, expectedSteps := competingResultDependencySteps },
   { claim := .typeAScope, expectedSteps := [.stateTypeAScope] },
   { claim := .typeBSetup, expectedSteps := [.stateTypeBSetup] },
   { claim := .solitonTranslations, expectedSteps := [.calculateSolitonTranslations] },
   { claim := .prangeCalculation, expectedSteps := [.calculatePrangeRelation] },
   { claim := .solitonResult, expectedSteps := solitonResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .infiniteSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .currentCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .currentFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .currentResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .torusExample,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .torusCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .torusResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .followingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .transportCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .indexCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .correspondenceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .quantizedTransport,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .blochSubstitution,
     expectedStatuses := [.paperDerivation] },
   { claim := .transportIntegral,
     expectedStatuses := [.paperDerivation] },
   { claim := .transportFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .topologyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chernCalculation,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .nodeCalculation,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .topologyResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .competingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .phaseInteger,
     expectedStatuses := [.paperDerivation] },
   { claim := .translationRelation,
     expectedStatuses := [.paperDerivation] },
   { claim := .gapClosure,
     expectedStatuses := [.paperDerivation] },
   { claim := .halfInteger,
     expectedStatuses := [.paperDerivation] },
   { claim := .incommensurateExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .competingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .typeAScope,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .typeBSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .solitonTranslations,
     expectedStatuses := [.paperDerivation] },
   { claim := .prangeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .solitonResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .adiabaticCurrentFormulas, expectedRoutes := [] },
   { route := .finiteTorusTransfer, expectedRoutes := [] },
   { route := .infiniteFilledBandQuantization, expectedRoutes := [.adiabaticCurrentFormulas] },
   { route := .topologicalReadings, expectedRoutes := [.infiniteFilledBandQuantization] },
   { route := .competingPeriods, expectedRoutes := [] },
   { route := .solitonCharges, expectedRoutes := [.infiniteFilledBandQuantization] },
   { route := .completePaper, expectedRoutes := [.adiabaticCurrentFormulas, .finiteTorusTransfer, .infiniteFilledBandQuantization, .topologicalReadings, .competingPeriods, .solitonCharges] }]

inductive BoundaryId where
  | namedCurrentNotPrintedEquationTwoSeven
  | namedTransportNotPrintedEquationFourFive
  | finiteTorusCycleNotIntegerTransport
  | selectedOpenGapNotAllPhaseOpenGap
  | commensurateIntegerIndicesNotPrintedEquationFiveThree
  | gapClosureNotPhaseIndependentIndex
  | alternatingSolitonsNotIntegerCharge
  | cycleSetupNotAdiabaticFollowing
  | adiabaticFollowingNotIntegratedTransport
  | integratedTransportNotIntegerIndex
  | closedCycleNotQuantizedTransport
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedCurrentNotPrintedEquationTwoSeven =>
      PaperFidelity.Separates
        (hasNamedFilledBandCurrentFormula wrongPrintedFilledBandCurrentModel)
        (realizesPrintedFilledBandCurrentFormula wrongPrintedFilledBandCurrentModel)
  | .namedTransportNotPrintedEquationFourFive =>
      PaperFidelity.Separates
        (hasNamedFilledBandTransportIntegral wrongPrintedFilledBandTransportFormulaModel)
        (realizesPrintedFilledBandTransportFormula wrongPrintedFilledBandTransportFormulaModel)
  | .finiteTorusCycleNotIntegerTransport =>
      PaperFidelity.Separates
        (finiteTorusWithHalfUnitTransport.HasFiniteTorusAdiabaticCycle)
        (finiteTorusWithHalfUnitTransport.HasIntegerTransport)
  | .selectedOpenGapNotAllPhaseOpenGap =>
      PaperFidelity.Separates
        (openSelectedGapWithClosedSecondPhase.HasSelectedOpenGap)
        (openSelectedGapWithClosedSecondPhase.HasGapOpenAtEveryPhase)
  | .commensurateIntegerIndicesNotPrintedEquationFiveThree =>
      PaperFidelity.Separates
        (ReducedCommensurateTranslationReadout.HasCommensurateIntegerComponents
          commensurateIndicesWithoutPrintedTranslationEquation)
        (ReducedCommensurateTranslationReadout.SatisfiesEquationFiveThree
          commensurateIndicesWithoutPrintedTranslationEquation)
  | .gapClosureNotPhaseIndependentIndex =>
      PaperFidelity.Separates
        (gapClosureWithDistinctPhaseIndices.HasPhaseDependentGapClosure)
        (gapClosureWithDistinctPhaseIndices.HasPhaseIndependentTransportIndex)
  | .alternatingSolitonsNotIntegerCharge =>
      PaperFidelity.Separates
        (alternatingSolitonsWithHalfUnitCharge.HasAlternatingSolitons)
        (alternatingSolitonsWithHalfUnitCharge.HasIntegerSolitonCharge)
  | .cycleSetupNotAdiabaticFollowing =>
      PaperFidelity.Separates
        (setupWithoutFollowingModel.SelectedSetup)
        (setupWithoutFollowingModel.AdiabaticFollowingCalculation)
  | .adiabaticFollowingNotIntegratedTransport =>
      PaperFidelity.Separates
        (followingWithoutTransportModel.SelectedSetup)
        (followingWithoutTransportModel.IntegratedTransportCalculation)
  | .integratedTransportNotIntegerIndex =>
      PaperFidelity.Separates
        (transportWithoutIndexModel.IntegratedTransportCalculation)
        (transportWithoutIndexModel.IntegerCycleIndexCalculation)
  | .closedCycleNotQuantizedTransport =>
      PaperFidelity.Separates
        (missingCorrespondenceModel.SelectedSetup)
        (missingCorrespondenceModel.QuantizedTransport)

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
  | namedCurrentNotPrintedEquationTwoSeven =>
      exact named_filled_band_current_does_not_supply_equation_two_seven
  | namedTransportNotPrintedEquationFourFive =>
      exact named_filled_band_transport_integral_does_not_supply_equation_four_five
  | finiteTorusCycleNotIntegerTransport =>
      exact finite_torus_adiabatic_transport_need_not_be_integer
  | selectedOpenGapNotAllPhaseOpenGap =>
      exact selected_open_gap_does_not_supply_gap_at_every_phase
  | commensurateIntegerIndicesNotPrintedEquationFiveThree =>
      exact commensurate_integer_indices_do_not_supply_equation_five_three
  | gapClosureNotPhaseIndependentIndex =>
      exact gap_closure_does_not_preserve_one_phase_index
  | alternatingSolitonsNotIntegerCharge =>
      exact type_a_alternation_does_not_quantize_soliton_charge
  | cycleSetupNotAdiabaticFollowing =>
      have witness := selected_setup_does_not_supply_adiabatic_following
      exact ⟨witness.2.1, witness.2.2.1⟩
  | adiabaticFollowingNotIntegratedTransport =>
      have witness := adiabatic_following_does_not_supply_integrated_transport
      exact ⟨witness.2.1, witness.2.2.2.2.1⟩
  | integratedTransportNotIntegerIndex =>
      have witness := setup_following_and_transport_do_not_supply_an_integer_index
      exact ⟨witness.2.2.2.2.1, witness.2.2.2.2.2.2.1⟩
  | closedCycleNotQuantizedTransport =>
      have witness := a_closed_adiabatic_cycle_need_not_have_quantized_transport
      exact ⟨witness.1, witness.2.2⟩

theorem fidelity_certificate
    {T : ThoulessTypes}
    (context : SemanticContext T)
    (adiabaticCurrentFormulas : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCurrentFormulas)
    (finiteTorusTransfer : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTorusTransfer)
    (infiniteFilledBandQuantization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteFilledBandQuantization)
    (topologicalReadings : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topologicalReadings)
    (competingPeriods : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .competingPeriods)
    (solitonCharges : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solitonCharges)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | adiabaticCurrentFormulas => exact adiabaticCurrentFormulas
  | finiteTorusTransfer => exact finiteTorusTransfer
  | infiniteFilledBandQuantization => exact infiniteFilledBandQuantization
  | topologicalReadings => exact topologicalReadings
  | competingPeriods => exact competingPeriods
  | solitonCharges => exact solitonCharges
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.ThoulessTransport1983
