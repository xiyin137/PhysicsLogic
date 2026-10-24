import PhysicsLogic.Papers.RocekVerlinde1991.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for RocekVerlinde1991

Printed inverse-metric and dilaton transformations, actual parent-action construction, local dual reductions, holonomy sectors, one-loop scope, vector-axial interchange, and charge-sensitive correlations remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RocekVerlinde1991

open PhysicsLogic.Logic

namespace Fidelity

open Countermodels

def parentConstructionDependencySteps : List StepId :=
  [.buildParentAction, .stateBosonicSetup]

def originalReductionDependencySteps : List StepId :=
  [.recoverOriginal, .stateBosonicSetup, .supplyBosonicCalculation]

def dualReductionDependencySteps : List StepId :=
  [.produceDual, .stateBosonicSetup, .supplyBosonicCalculation]

def bosonicResultDependencySteps : List StepId :=
  [.deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual]

def oneLoopSetupDependencySteps : List StepId :=
  [.deriveOneLoopSetup, .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .stateOneLoopLocalSetup]

def oneLoopResultDependencySteps : List StepId :=
  [.deriveOneLoopResult, .deriveOneLoopSetup, .deriveBosonicResult,
   .stateBosonicSetup, .recoverOriginal, .supplyBosonicCalculation, .produceDual,
   .stateOneLoopLocalSetup, .calculateJacobian]

def globalSetupDependencySteps : List StepId :=
  [.deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup]

def globalEquivalenceDependencySteps : List StepId :=
  [.establishGlobalEquivalence, .deriveGlobalSetup, .deriveBosonicResult,
   .stateBosonicSetup, .recoverOriginal, .supplyBosonicCalculation, .produceDual,
   .stateGlobalLocalSetup, .calculateHolonomyRemoval]

def globalResultDependencySteps : List StepId :=
  [.deriveGlobalResult, .deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup,
   .recoverOriginal, .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence]

def quotientSetupDependencySteps : List StepId :=
  [.deriveQuotientSetup, .deriveGlobalResult, .deriveGlobalSetup,
   .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence, .stateQuotientLocalSetup]

def quotientExplanationMechanismDependencySteps : List StepId :=
  [.deriveQuotientExplanationMechanism, .deriveQuotientResult, .deriveQuotientSetup,
   .deriveGlobalResult, .deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup,
   .recoverOriginal, .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence, .stateQuotientLocalSetup,
   .calculateQuotients]

def quotientResultDependencySteps : List StepId :=
  [.deriveQuotientResult, .deriveQuotientSetup, .deriveGlobalResult,
   .deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence, .stateQuotientLocalSetup,
   .calculateQuotients]

def quotientExplanationTransferDependencySteps : List StepId :=
  [.deriveQuotientExplanationTransfer, .deriveQuotientExplanationMechanism,
   .deriveQuotientResult, .deriveQuotientSetup, .deriveGlobalResult,
   .deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence, .stateQuotientLocalSetup,
   .calculateQuotients]

def modeSetupDependencySteps : List StepId :=
  [.deriveModeSetup, .deriveQuotientResult, .deriveQuotientSetup, .deriveGlobalResult,
   .deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence, .stateQuotientLocalSetup,
   .calculateQuotients, .stateModeLocalSetup]

def modeResultDependencySteps : List StepId :=
  [.deriveModeResult, .deriveModeSetup, .deriveQuotientResult, .deriveQuotientSetup,
   .deriveGlobalResult, .deriveGlobalSetup, .deriveBosonicResult, .stateBosonicSetup,
   .recoverOriginal, .supplyBosonicCalculation, .produceDual, .stateGlobalLocalSetup,
   .calculateHolonomyRemoval, .establishGlobalEquivalence, .stateQuotientLocalSetup,
   .calculateQuotients, .stateModeLocalSetup, .calculateModeMap]

def n2ResultDependencySteps : List StepId :=
  [.deriveN2Result, .stateN2Setup, .calculateN2Dual]

def completePaperResultDependencySteps : List StepId :=
  [.assembleCompletePaper, .deriveBosonicResult, .stateBosonicSetup, .recoverOriginal,
   .supplyBosonicCalculation, .produceDual, .deriveOneLoopResult, .deriveOneLoopSetup,
   .stateOneLoopLocalSetup, .calculateJacobian, .deriveGlobalResult,
   .deriveGlobalSetup, .stateGlobalLocalSetup, .calculateHolonomyRemoval,
   .establishGlobalEquivalence, .deriveQuotientResult, .deriveQuotientSetup,
   .stateQuotientLocalSetup, .calculateQuotients, .deriveQuotientExplanationTransfer,
   .deriveQuotientExplanationMechanism, .deriveModeResult, .deriveModeSetup,
   .stateModeLocalSetup, .calculateModeMap, .deriveN2Result, .stateN2Setup,
   .calculateN2Dual]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .bosonicSetup, expectedSteps := [.stateBosonicSetup] },
   { claim := .bosonicCalculation, expectedSteps := [.supplyBosonicCalculation] },
   { claim := .parentConstruction, expectedSteps := parentConstructionDependencySteps },
   { claim := .originalReduction, expectedSteps := originalReductionDependencySteps },
   { claim := .dualReduction, expectedSteps := dualReductionDependencySteps },
   { claim := .bosonicResult, expectedSteps := bosonicResultDependencySteps },
   { claim := .oneLoopLocalSetup, expectedSteps := [.stateOneLoopLocalSetup] },
   { claim := .oneLoopSetup, expectedSteps := oneLoopSetupDependencySteps },
   { claim := .jacobianCalculation, expectedSteps := [.calculateJacobian] },
   { claim := .oneLoopResult, expectedSteps := oneLoopResultDependencySteps },
   { claim := .globalLocalSetup, expectedSteps := [.stateGlobalLocalSetup] },
   { claim := .globalSetup, expectedSteps := globalSetupDependencySteps },
   { claim := .holonomyCalculation, expectedSteps := [.calculateHolonomyRemoval] },
   { claim := .globalEquivalence, expectedSteps := globalEquivalenceDependencySteps },
   { claim := .globalResult, expectedSteps := globalResultDependencySteps },
   { claim := .quotientLocalSetup, expectedSteps := [.stateQuotientLocalSetup] },
   { claim := .quotientSetup, expectedSteps := quotientSetupDependencySteps },
   { claim := .quotientCalculation, expectedSteps := [.calculateQuotients] },
   { claim := .quotientExplanationMechanism, expectedSteps := quotientExplanationMechanismDependencySteps },
   { claim := .quotientResult, expectedSteps := quotientResultDependencySteps },
   { claim := .quotientExplanationTransfer, expectedSteps := quotientExplanationTransferDependencySteps },
   { claim := .modeLocalSetup, expectedSteps := [.stateModeLocalSetup] },
   { claim := .modeSetup, expectedSteps := modeSetupDependencySteps },
   { claim := .modeCalculation, expectedSteps := [.calculateModeMap] },
   { claim := .modeResult, expectedSteps := modeResultDependencySteps },
   { claim := .n2Setup, expectedSteps := [.stateN2Setup] },
   { claim := .n2Calculation, expectedSteps := [.calculateN2Dual] },
   { claim := .n2Result, expectedSteps := n2ResultDependencySteps },
   { claim := .completePaperResult, expectedSteps := completePaperResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .bosonicSetup, expectedStatuses := [.definition] },
   { claim := .bosonicCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .parentConstruction, expectedStatuses := [.deferredCalculation, .definition] },
   { claim := .originalReduction, expectedStatuses := [.deferredCalculation, .definition] },
   { claim := .dualReduction, expectedStatuses := [.deferredCalculation, .definition] },
   { claim := .bosonicResult, expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .oneLoopLocalSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .oneLoopSetup, expectedStatuses := [.controlledApproximation, .paperDerivation, .definition, .deferredCalculation] },
   { claim := .jacobianCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .oneLoopResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .definition, .deferredCalculation] },
   { claim := .globalLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .globalSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .definition, .deferredCalculation] },
   { claim := .holonomyCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .globalEquivalence, expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .globalResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .quotientLocalSetup, expectedStatuses := [.definition] },
   { claim := .quotientSetup, expectedStatuses := [.definition, .paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .quotientCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .quotientExplanationMechanism, expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple, .deferredCalculation] },
   { claim := .quotientResult, expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple, .deferredCalculation] },
   { claim := .quotientExplanationTransfer, expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple, .deferredCalculation] },
   { claim := .modeLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .modeSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .definition, .deferredCalculation] },
   { claim := .modeCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .modeResult, expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation, .definition,
     .deferredCalculation] },
   { claim := .n2Setup, expectedStatuses := [.definition] },
   { claim := .n2Calculation, expectedStatuses := [.deferredCalculation] },
   { claim := .n2Result, expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .completePaperResult, expectedStatuses := [.logicalRule, .paperDerivation, .definition, .deferredCalculation,
     .controlledApproximation, .physicalPrinciple, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .bosonicDualReduction, expectedRoutes := [] },
   { route := .oneLoopCorrection, expectedRoutes := [.bosonicDualReduction] },
   { route := .compactGlobalEquivalence, expectedRoutes := [.bosonicDualReduction] },
   { route := .quotientConstruction, expectedRoutes := [.compactGlobalEquivalence] },
   { route := .modeAndSingularity, expectedRoutes := [.quotientConstruction] },
   { route := .n2Duality, expectedRoutes := [] },
   { route := .completePaper, expectedRoutes := [.bosonicDualReduction, .oneLoopCorrection, .compactGlobalEquivalence,
     .quotientConstruction, .modeAndSingularity, .n2Duality] }]

inductive BoundaryId where
  | classicalMetricRuleNotOneLoopDilatonShift
  | selectedIsometryNotParentConstruction
  | localReductionNotGlobalHolonomyEquivalence
  | oneLoopConformalityNotAllOrders
  | gaugingInterchangeNotGlobalDuality
  | chargeDictionaryNotChargeSignInvariance
  | chargeDictionaryNotCorrelationAgreement
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .classicalMetricRuleNotOneLoopDilatonShift =>
      PaperFidelity.Separates
        (satisfiesInverseIsometryMetricRule classicalOnlyValueReport)
        (satisfiesLogarithmicDilatonShift classicalOnlyValueReport)
  | .selectedIsometryNotParentConstruction =>
      PaperFidelity.Separates
        (selectedIsometryWithoutConstructedParentAction.HasSelectedIsometry)
        (selectedIsometryWithoutConstructedParentAction.HasConstructedParentAction)
  | .localReductionNotGlobalHolonomyEquivalence =>
      PaperFidelity.Separates
        (localDualReductionsWithUnresolvedHolonomy.HasLocalDualReductions)
        (localDualReductionsWithUnresolvedHolonomy.HasGlobalCFTHolonomyEquivalence)
  | .oneLoopConformalityNotAllOrders =>
      PaperFidelity.Separates
        (oneLoopConformalityWithHigherOrderCorrection.HasOneLoopConformalTransfer)
        (oneLoopConformalityWithHigherOrderCorrection.HasAllOrdersConformalTransfer)
  | .gaugingInterchangeNotGlobalDuality =>
      PaperFidelity.Separates
        (gaugingInterchangeWithUnmatchedWindingSector.HasSignReversalMechanism ∧ gaugingInterchangeWithUnmatchedWindingSector.HasVectorAxialInterchange)
        (gaugingInterchangeWithUnmatchedWindingSector.HasCompleteGlobalDuality)
  | .chargeDictionaryNotChargeSignInvariance =>
      PaperFidelity.Separates
        (chargeDictionaryWithoutSignOrCorrelationInvariance.HasLeftChargeDictionary)
        (chargeDictionaryWithoutSignOrCorrelationInvariance.HasLeftChargeSignInvariance)
  | .chargeDictionaryNotCorrelationAgreement =>
      PaperFidelity.Separates
        (chargeDictionaryWithoutSignOrCorrelationInvariance.HasLeftChargeDictionary)
        (chargeDictionaryWithoutSignOrCorrelationInvariance.HasMappedCorrelationAgreement)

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
  | classicalMetricRuleNotOneLoopDilatonShift =>
      exact classical_inverse_metric_rule_does_not_supply_one_loop_dilaton_shift
  | selectedIsometryNotParentConstruction =>
      exact an_isometry_does_not_supply_the_parent_action_construction
  | localReductionNotGlobalHolonomyEquivalence =>
      exact local_dual_reduction_does_not_supply_global_cft_equivalence
  | oneLoopConformalityNotAllOrders =>
      exact one_loop_conformal_transfer_does_not_establish_all_orders
  | gaugingInterchangeNotGlobalDuality =>
      exact by have w := sign_reversal_and_gauging_interchange_do_not_by_themselves_establish_global_duality; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | chargeDictionaryNotChargeSignInvariance =>
      exact by have w := a_left_charge_dictionary_without_sign_invariance_does_not_establish_correlation_agreement; exact ⟨w.1, w.2.1⟩
  | chargeDictionaryNotCorrelationAgreement =>
      exact by have w := a_left_charge_dictionary_without_sign_invariance_does_not_establish_correlation_agreement; exact ⟨w.1, w.2.2⟩

theorem fidelity_certificate
    {T : RocekVerlindeTypes}
    (context : SemanticContext T)
    (bosonicDualReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bosonicDualReduction)
    (oneLoopCorrection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneLoopCorrection)
    (compactGlobalEquivalence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactGlobalEquivalence)
    (quotientConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quotientConstruction)
    (modeAndSingularity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modeAndSingularity)
    (n2Duality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .n2Duality)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | bosonicDualReduction => exact bosonicDualReduction
  | oneLoopCorrection => exact oneLoopCorrection
  | compactGlobalEquivalence => exact compactGlobalEquivalence
  | quotientConstruction => exact quotientConstruction
  | modeAndSingularity => exact modeAndSingularity
  | n2Duality => exact n2Duality
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.RocekVerlinde1991

