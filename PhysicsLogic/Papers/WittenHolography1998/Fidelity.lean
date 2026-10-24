import PhysicsLogic.Papers.WittenHolography1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for WittenHolography1998

The generating-functional conjecture, admissible classical saddle, printed scalar mass/dimension relations, protected spectrum, Hawking-Page action formulas, spin-selected saddles, and Hamiltonian/Hilbert-space dictionary remain separately justified.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenHolography1998

open PhysicsLogic.Logic

universe u1 u2 u3 u4 u5 u6 u7 u8

namespace Fidelity

open SourceMap
open HawkingPageActionFormulaReadout.Countermodels
open Countermodels

def saddleEvaluationDependencySteps : List StepId :=
  [.evaluateClassicalSaddle, .restrictToClassicalRegime,
   .restrictToAdmissibleSource, .extendBoundarySource, .solveBulkEquations,
   .supplyClassicalSaddleEvaluation]

def classicalCorrelatorPrescriptionDependencySteps : List StepId :=
  [.deriveClassicalCorrelatorPrescription, .proposeGeneratingFunctionalEquality,
   .restrictToAdmissibleSource, .evaluateClassicalSaddle,
   .restrictToClassicalRegime, .extendBoundarySource, .solveBulkEquations,
   .supplyClassicalSaddleEvaluation, .importCorrelatorExtraction,
   .identifySourceGeneratingRole]

def scalarDictionaryDependencySteps : List StepId :=
  [.assembleMassiveScalarDictionary, .identifyBoundarySources,
   .solveMassiveScalarAsymptotics, .deriveSourceWeight,
   .evaluateMassiveScalarTwoPointFunction, .identifyScalarDualPair]

def spectrumMatchDependencySteps : List StepId :=
  [.matchProtectedSpectrum, .computeProtectedOperatorFamilies,
   .importKaluzaKleinSpectrum, .importProtectedModeIdentification]

def actionCrossingDependencySteps : List StepId :=
  [.importHawkingPageActionCrossing, .retainHawkingPageActionSourceFormula]

def thermalTransitionDependencySteps : List StepId :=
  [.deriveSpinSelectedTransition, .importSpinStructureSelection,
   .identifyThermalAdSSpinStructures, .identifyBlackHoleSpinStructure,
   .importHawkingPageActionCrossing, .retainHawkingPageActionSourceFormula]

def hilbertIdentificationDependencySteps : List StepId :=
  [.proposeHilbertSpaceIdentification, .proposeGeneratingFunctionalEquality,
   .supplyHamiltonianBridge]

def generatorIdentificationDependencySteps : List StepId :=
  [.identifyDilationWithAdSEnergy, .importStateOperatorCorrespondence,
   .proposeHilbertSpaceIdentification, .proposeGeneratingFunctionalEquality,
   .supplyHamiltonianBridge]

def hamiltonianDictionaryDependencySteps : List StepId :=
  [.deriveHamiltonianMassDimension, .importStateOperatorCorrespondence,
   .identifyDilationWithAdSEnergy, .proposeHilbertSpaceIdentification,
   .proposeGeneratingFunctionalEquality, .supplyHamiltonianBridge,
   .importScalarLowestEnergy]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .conformalBoundary, expectedSteps := [.identifyConformalBoundary] },
   { claim := .boundarySource, expectedSteps := [.identifyBoundarySources] },
   { claim := .generatingFunctionalProposal, expectedSteps := [.proposeGeneratingFunctionalEquality] },
   { claim := .admissibleSource, expectedSteps := [.restrictToAdmissibleSource] },
   { claim := .classicalExtension, expectedSteps := [.extendBoundarySource] },
   { claim := .bulkEquations, expectedSteps := [.solveBulkEquations] },
   { claim := .sourceGeneratesCorrelators, expectedSteps := [.identifySourceGeneratingRole] },
   { claim := .supergravityRegime, expectedSteps := [.restrictToClassicalRegime] },
   { claim := .saddleCalculation, expectedSteps := [.supplyClassicalSaddleEvaluation] },
   { claim := .saddleEvaluation, expectedSteps := saddleEvaluationDependencySteps },
   { claim := .correlatorExtraction, expectedSteps := [.importCorrelatorExtraction] },
   { claim := .classicalCorrelatorPrescription, expectedSteps := classicalCorrelatorPrescriptionDependencySteps },
   { claim := .scalarAsymptotics, expectedSteps := [.solveMassiveScalarAsymptotics] },
   { claim := .scalarSourceWeight, expectedSteps := [.deriveSourceWeight] },
   { claim := .scalarTwoPoint, expectedSteps := [.evaluateMassiveScalarTwoPointFunction] },
   { claim := .scalarDuality, expectedSteps := [.identifyScalarDualPair] },
   { claim := .scalarDictionary, expectedSteps := scalarDictionaryDependencySteps },
   { claim := .protectedOperators, expectedSteps := [.computeProtectedOperatorFamilies] },
   { claim := .kkSpectrum, expectedSteps := [.importKaluzaKleinSpectrum] },
   { claim := .protectedIdentification, expectedSteps := [.importProtectedModeIdentification] },
   { claim := .spectrumMatch, expectedSteps := spectrumMatchDependencySteps },
   { claim := .spinSelection, expectedSteps := [.importSpinStructureSelection] },
   { claim := .thermalAdSSpins, expectedSteps := [.identifyThermalAdSSpinStructures] },
   { claim := .blackHoleSpin, expectedSteps := [.identifyBlackHoleSpinStructure] },
   { claim := .actionFormula, expectedSteps := [.retainHawkingPageActionSourceFormula] },
   { claim := .actionCrossing, expectedSteps := actionCrossingDependencySteps },
   { claim := .thermalTransition, expectedSteps := thermalTransitionDependencySteps },
   { claim := .stateOperator, expectedSteps := [.importStateOperatorCorrespondence] },
   { claim := .hamiltonianBridge, expectedSteps := [.supplyHamiltonianBridge] },
   { claim := .hilbertIdentification, expectedSteps := hilbertIdentificationDependencySteps },
   { claim := .generatorIdentification, expectedSteps := generatorIdentificationDependencySteps },
   { claim := .scalarEnergy, expectedSteps := [.importScalarLowestEnergy] },
   { claim := .hamiltonianDictionary, expectedSteps := hamiltonianDictionaryDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .conformalBoundary, expectedStatuses := [.paperDerivation] },
   { claim := .boundarySource, expectedStatuses := [.definition] },
   { claim := .generatingFunctionalProposal, expectedStatuses := [.conjecture] },
   { claim := .admissibleSource, expectedStatuses := [.controlledApproximation] },
   { claim := .classicalExtension, expectedStatuses := [.openObligation] },
   { claim := .bulkEquations, expectedStatuses := [.deferredCalculation] },
   { claim := .sourceGeneratesCorrelators, expectedStatuses := [.definition] },
   { claim := .supergravityRegime, expectedStatuses := [.controlledApproximation] },
   { claim := .saddleCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .saddleEvaluation, expectedStatuses := [.deferredCalculation, .controlledApproximation, .openObligation] },
   { claim := .correlatorExtraction, expectedStatuses := [.physicalPrinciple] },
   { claim := .classicalCorrelatorPrescription, expectedStatuses := [.paperDerivation, .conjecture, .controlledApproximation, .deferredCalculation,
       .openObligation, .physicalPrinciple, .definition] },
   { claim := .scalarAsymptotics, expectedStatuses := [.deferredCalculation] },
   { claim := .scalarSourceWeight, expectedStatuses := [.paperDerivation] },
   { claim := .scalarTwoPoint, expectedStatuses := [.deferredCalculation] },
   { claim := .scalarDuality, expectedStatuses := [.conjecture] },
   { claim := .scalarDictionary, expectedStatuses := [.paperDerivation, .definition, .deferredCalculation, .conjecture] },
   { claim := .protectedOperators, expectedStatuses := [.paperDerivation] },
   { claim := .kkSpectrum, expectedStatuses := [.importedResult] },
   { claim := .protectedIdentification, expectedStatuses := [.physicalPrinciple] },
   { claim := .spectrumMatch, expectedStatuses := [.paperDerivation, .importedResult, .physicalPrinciple] },
   { claim := .spinSelection, expectedStatuses := [.physicalPrinciple] },
   { claim := .thermalAdSSpins, expectedStatuses := [.paperDerivation] },
   { claim := .blackHoleSpin, expectedStatuses := [.paperDerivation] },
   { claim := .actionFormula, expectedStatuses := [.importedResult] },
   { claim := .actionCrossing, expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .thermalTransition, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .stateOperator, expectedStatuses := [.importedResult] },
   { claim := .hamiltonianBridge, expectedStatuses := [.physicalPrinciple] },
   { claim := .hilbertIdentification, expectedStatuses := [.conjecture, .physicalPrinciple] },
   { claim := .generatorIdentification, expectedStatuses := [.paperDerivation, .importedResult, .conjecture, .physicalPrinciple] },
   { claim := .scalarEnergy, expectedStatuses := [.importedResult] },
   { claim := .hamiltonianDictionary, expectedStatuses := [.paperDerivation, .importedResult, .conjecture, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .boundaryDictionary, expectedRoutes := [] },
   { route := .classicalCorrelators, expectedRoutes := [.boundaryDictionary] },
   { route := .scalarMassDimension, expectedRoutes := [.boundaryDictionary] },
   { route := .protectedSpectrum, expectedRoutes := [] },
   { route := .thermalExtension, expectedRoutes := [] },
   { route := .hamiltonianExtension, expectedRoutes := [.boundaryDictionary] }]

inductive BoundaryId where
  | functionalEqualityNotBulkSolution
  | massDimensionRelationNotOperatorPairing
  | namedHawkingPageNotPrintedActionFormula
  | actionCrossingNotContributingSaddles
  | stateOperatorAndSpectrumNotHilbertIdentification
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .functionalEqualityNotBulkSolution =>
      PaperFidelity.Separates
        ((∀ _source : Unit, (0 : Nat) = 0))
        ((∃ _solution : Empty, True))
  | .massDimensionRelationNotOperatorPairing =>
      PaperFidelity.Separates
        (ScalarMassDimensionRelation 4 0 4)
        SelectedBulkBoundaryOperatorPairing
  | .namedHawkingPageNotPrintedActionFormula =>
      PaperFidelity.Separates
        (NamedHawkingPageActionCrossingAt wrongNamedActionCrossingReadout)
        (wrongNamedActionCrossingReadout.SourceFormulaAt)
  | .actionCrossingNotContributingSaddles =>
      PaperFidelity.Separates
        (crossingWithoutContributingSaddles.HawkingPageActionCrossing)
        (crossingWithoutContributingSaddles.LargeNSaddleDominanceSwitch .ordinary)
  | .stateOperatorAndSpectrumNotHilbertIdentification =>
      PaperFidelity.Separates
        (unpairedHamiltonianFramework.CFTStateOperatorPrinciple ∧ unpairedHamiltonianFramework.ScalarLowestEnergyCalculation 0)
        (unpairedHamiltonianFramework.hilbertStateIdentification () ())

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | functionalEqualityNotBulkSolution =>
      exact functional_equality_does_not_supply_bulk_solution
  | massDimensionRelationNotOperatorPairing =>
      exact correct_mass_dimension_relation_does_not_identify_dual_pair
  | namedHawkingPageNotPrintedActionFormula =>
      exact named_hawking_page_crossing_does_not_supply_source_formulas
  | actionCrossingNotContributingSaddles =>
      exact action_crossing_does_not_supply_saddle_contributions
  | stateOperatorAndSpectrumNotHilbertIdentification =>
      exact by have w := state_operator_and_spectrum_do_not_supply_hilbert_identification; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩

theorem fidelity_certificate
    {Source : Type u1} {Operator : Type u2} {BulkField : Type u3}
    {BulkSolution : Type u4} {BoundaryPoint : Type u5} {Saddle : Type u6}
    {CFTState : Type u7} {BulkState : Type u8}
    (context : SemanticContext Source Operator BulkField BulkSolution
      BoundaryPoint Saddle CFTState BulkState)
    (boundaryDictionary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryDictionary)
    (classicalCorrelators : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalCorrelators)
    (scalarMassDimension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalarMassDimension)
    (protectedSpectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protectedSpectrum)
    (thermalExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalExtension)
    (hamiltonianExtension : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hamiltonianExtension)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | boundaryDictionary => exact boundaryDictionary
  | classicalCorrelators => exact classicalCorrelators
  | scalarMassDimension => exact scalarMassDimension
  | protectedSpectrum => exact protectedSpectrum
  | thermalExtension => exact thermalExtension
  | hamiltonianExtension => exact hamiltonianExtension

end Fidelity

end PhysicsLogic.Papers.WittenHolography1998
