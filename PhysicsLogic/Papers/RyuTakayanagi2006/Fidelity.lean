import PhysicsLogic.Papers.RyuTakayanagi2006.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for RyuTakayanagi2006

All original source claims preserve proposed static minimal-surface entropy, explicit area-over-four-G normalization, vacuum and thermal AdS3 formulas, higher-dimensional UV structure, qualitative strong/free comparison, thermal horizon matching, and open covariant/general proof scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RyuTakayanagi2006

open PhysicsLogic.Logic

namespace Fidelity

open EntanglementFramework.Countermodels
open PhysicsLogic.Framework.HolographicRegionEntropyContext.Countermodels

def areaFormulaDependencySteps : List StepId :=
  [.retainPrintedAreaFormula, .supplyStaticAreaProposal]

def vacuumFormulaDependencySteps : List StepId :=
  [.retainVacuumFormula, .stateVacuumSetup, .supplyVacuumCalculation]

def vacuumAgreementDependencySteps : List StepId :=
  [.deriveVacuumAgreement, .stateVacuumSetup, .supplyStaticAreaProposal,
   .supplyVacuumCalculation]

def thermalFormulaDependencySteps : List StepId :=
  [.retainThermalFormula, .stateThermalMassiveSetup, .supplyThermalMassiveCalculation]

def thermalMassiveAgreementDependencySteps : List StepId :=
  [.deriveThermalMassiveAgreement, .stateThermalMassiveSetup, .supplyStaticAreaProposal,
   .supplyThermalMassiveCalculation]

def higherResultDependencySteps : List StepId :=
  [.deriveHigherStructure, .stateHigherSetup, .supplyStaticAreaProposal,
   .supplyHigherCalculation]

def strongComparisonResultDependencySteps : List StepId :=
  [.retainQualitativeComparison, .deriveHigherStructure, .stateHigherSetup,
   .supplyStaticAreaProposal, .supplyHigherCalculation, .supplyStrongComparison]

def finiteTemperatureResultDependencySteps : List StepId :=
  [.deriveThermalHorizonResult, .stateFiniteTemperatureSetup, .supplyStaticAreaProposal,
   .supplyFiniteTemperatureCalculation]

def scopeConclusionDependencySteps : List StepId :=
  [.retainQualifiedScope, .deriveVacuumAgreement, .stateVacuumSetup,
   .supplyStaticAreaProposal, .supplyVacuumCalculation, .retainQualitativeComparison,
   .deriveHigherStructure, .stateHigherSetup, .supplyHigherCalculation,
   .supplyStrongComparison, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .vacuumSetup, expectedSteps := [.stateVacuumSetup] },
   { claim := .entropySetup, expectedSteps := [.defineEntanglementEntropy] },
   { claim := .areaProposal, expectedSteps := [.supplyStaticAreaProposal] },
   { claim := .areaFormula, expectedSteps := areaFormulaDependencySteps },
   { claim := .vacuumCalculation, expectedSteps := [.supplyVacuumCalculation] },
   { claim := .vacuumFormula, expectedSteps := vacuumFormulaDependencySteps },
   { claim := .vacuumAgreement, expectedSteps := vacuumAgreementDependencySteps },
   { claim := .thermalMassiveSetup, expectedSteps := [.stateThermalMassiveSetup] },
   { claim := .thermalMassiveCalculation, expectedSteps := [.supplyThermalMassiveCalculation] },
   { claim := .thermalFormula, expectedSteps := thermalFormulaDependencySteps },
   { claim := .thermalMassiveAgreement, expectedSteps := thermalMassiveAgreementDependencySteps },
   { claim := .higherSetup, expectedSteps := [.stateHigherSetup] },
   { claim := .higherCalculation, expectedSteps := [.supplyHigherCalculation] },
   { claim := .higherResult, expectedSteps := higherResultDependencySteps },
   { claim := .strongComparisonCalculation, expectedSteps := [.supplyStrongComparison] },
   { claim := .strongComparisonResult, expectedSteps := strongComparisonResultDependencySteps },
   { claim := .finiteTemperatureSetup, expectedSteps := [.stateFiniteTemperatureSetup] },
   { claim := .finiteTemperatureCalculation, expectedSteps := [.supplyFiniteTemperatureCalculation] },
   { claim := .finiteTemperatureResult, expectedSteps := finiteTemperatureResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeConclusion, expectedSteps := scopeConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .vacuumSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .entropySetup,
     expectedStatuses := [.definition] },
   { claim := .areaProposal,
     expectedStatuses := [.conjecture] },
   { claim := .areaFormula,
     expectedStatuses := [.conjecture] },
   { claim := .vacuumCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .vacuumFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .vacuumAgreement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture] },
   { claim := .thermalMassiveSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .thermalMassiveCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .thermalFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .thermalMassiveAgreement,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .conjecture] },
   { claim := .higherSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .higherCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .higherResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .conjecture] },
   { claim := .strongComparisonCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .strongComparisonResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .conjecture] },
   { claim := .finiteTemperatureSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .finiteTemperatureCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .finiteTemperatureResult,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .conjecture, .paperDerivation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeConclusion,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .conjecture, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .entanglementSetup, expectedRoutes := [] },
   { route := .areaProposal, expectedRoutes := [] },
   { route := .ads3VacuumCheck, expectedRoutes := [.entanglementSetup, .areaProposal] },
   { route := .thermalAndMassiveChecks, expectedRoutes := [.areaProposal] },
   { route := .higherDimensionalAreas, expectedRoutes := [.areaProposal] },
   { route := .strongCouplingComparison, expectedRoutes := [.higherDimensionalAreas] },
   { route := .finiteTemperatureHorizon, expectedRoutes := [.areaProposal] },
   { route := .scope, expectedRoutes := [.ads3VacuumCheck, .strongCouplingComparison] }]

inductive BoundaryId where
  | namedAdS3OutputsNotPrintedGeodesicFormula
  | namedAreaProposalNotAreaOverFourG
  | anchoredCodimensionSurfaceNotMinimal
  | minimalAnchoredSurfaceNotEntropyDictionary
  | controlledRegimeNotGlobalBulkValidity
  | matchingEntropyValuesNotRegionBoundaryMap
  | physicalDualityNotObservableDictionary
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedAdS3OutputsNotPrintedGeodesicFormula =>
      PaperFidelity.Separates
        (AdS3IntervalFormulaReadout.Countermodels.NamedAdS3IntervalOutputsAt AdS3IntervalFormulaReadout.Countermodels.wrongNamedOutputs)
        (AdS3IntervalFormulaReadout.Countermodels.wrongNamedOutputs.VacuumGeodesicAndEntropyFormulaAt)
  | .namedAreaProposalNotAreaOverFourG =>
      PaperFidelity.Separates
        (hasNamedStaticAreaProposal wrongPrintedAreaEntropyModel)
        (realizesPrintedAreaEntropyFormula wrongPrintedAreaEntropyModel)
  | .anchoredCodimensionSurfaceNotMinimal =>
      PaperFidelity.Separates
        (anchoredButNotSelected.surfaceAnchoredOn .anchored ())
        (anchoredButNotSelected.minimalOrExtremal .anchored)
  | .minimalAnchoredSurfaceNotEntropyDictionary =>
      PaperFidelity.Separates
        (selectedWithoutEntropyBridge.SelectedHolographicRegionSetupAt selectedWithoutEntropyBridgeModel)
        (selectedWithoutEntropyBridge.AreaEntropyBridgeAt selectedWithoutEntropyBridgeModel)
  | .controlledRegimeNotGlobalBulkValidity =>
      PaperFidelity.Separates
        (regimeRestricted.EstablishedHolographicRegionEntropyAt regimeRestrictedModel)
        (regimeRestricted.validity.GloballyValid .bulk)
  | .matchingEntropyValuesNotRegionBoundaryMap =>
      PaperFidelity.Separates
        (equalValuesWithoutRegionMap.regionEntropy true = equalValuesWithoutRegionMap.entropyFromArea (equalValuesWithoutRegionMap.surfaceArea ()))
        (equalValuesWithoutRegionMap.HolographicRegionSetupAt true false () .controlled)
  | .physicalDualityNotObservableDictionary =>
      PaperFidelity.Separates
        (physicallyDualWithoutObservableDictionary.duality.physicallyDual .boundary .bulk .controlled)
        (physicallyDualWithoutObservableDictionary.HolographicRegionSetupAt () () () .controlled)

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
  | namedAdS3OutputsNotPrintedGeodesicFormula =>
      exact AdS3IntervalFormulaReadout.Countermodels.named_ads3_interval_outputs_do_not_supply_source_formulas
  | namedAreaProposalNotAreaOverFourG =>
      exact named_static_area_proposal_does_not_supply_area_over_four_g
  | anchoredCodimensionSurfaceNotMinimal =>
      have witness := anchoring_and_codimension_do_not_supply_minimality
      exact ⟨witness.1, witness.2.2.2⟩
  | minimalAnchoredSurfaceNotEntropyDictionary =>
      have witness := minimal_anchored_surface_does_not_supply_entropy_dictionary
      exact ⟨witness.1, witness.2.2⟩
  | controlledRegimeNotGlobalBulkValidity =>
      exact established_controlled_regime_does_not_make_bulk_globally_valid
  | matchingEntropyValuesNotRegionBoundaryMap =>
      exact equal_entropy_and_area_values_do_not_supply_region_boundary_map
  | physicalDualityNotObservableDictionary =>
      exact physical_duality_does_not_supply_observable_dictionary

theorem fidelity_certificate
    {T : RTTypes}
    (context : SemanticContext T)
    (entanglementSetup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entanglementSetup)
    (areaProposal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .areaProposal)
    (ads3VacuumCheck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ads3VacuumCheck)
    (thermalAndMassiveChecks : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalAndMassiveChecks)
    (higherDimensionalAreas : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherDimensionalAreas)
    (strongCouplingComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingComparison)
    (finiteTemperatureHorizon : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTemperatureHorizon)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | entanglementSetup => exact entanglementSetup
  | areaProposal => exact areaProposal
  | ads3VacuumCheck => exact ads3VacuumCheck
  | thermalAndMassiveChecks => exact thermalAndMassiveChecks
  | higherDimensionalAreas => exact higherDimensionalAreas
  | strongCouplingComparison => exact strongCouplingComparison
  | finiteTemperatureHorizon => exact finiteTemperatureHorizon
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.RyuTakayanagi2006

