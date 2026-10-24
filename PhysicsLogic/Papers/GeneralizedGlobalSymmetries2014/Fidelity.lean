import PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for GeneralizedGlobalSymmetries2014

Higher-form kinematics, compact Ward selection rules, Maxwell one-form currents and mixed anomaly, the photon Goldstone interpretation, and the qualified low-dimensional infrared no-order argument remain independently classified.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014

open PhysicsLogic.Logic

namespace Fidelity

open HigherFormCountermodels
open SelectionRuleCountermodels
open InfraredHigherFormFramework.Countermodels

universe uG uDefect uCharged uPhase uSpacetime uLoop uTwoForm uThreeForm uPhoton uBackground

def abelianPositiveFormSymmetryDependencySteps : List StepId :=
  [.deriveAbelianity, .defineHigherFormSymmetry, .exchangePositiveFormDefects]

def linkedChargedOperatorActionDependencySteps : List StepId :=
  [.deriveLinkedChargedOperatorAction, .defineHigherFormSymmetry, .stateLinkingActionLaw]

def selectionRuleDependencySteps : List StepId :=
  [.deriveSelectionRule, .chooseCompactChargedLoop, .applyChargedLoopWardIdentity,
   .identifyNontrivialLoopCharge]

def closedMaxwellCurrentsDependencySteps : List StepId :=
  [.deriveCurrentClosure, .identifyMaxwellCurrents, .importExteriorDerivativeLinearity,
   .applyMaxwellEquation, .applyBianchiIdentity]

def twoMaxwellOneFormSymmetriesDependencySteps : List StepId :=
  [.deriveTwoOneFormSymmetries, .deriveCurrentClosure, .identifyMaxwellCurrents,
   .importExteriorDerivativeLinearity, .applyMaxwellEquation, .applyBianchiIdentity,
   .assignCurrentSectors, .applyCurrentSymmetryPrinciple]

def electricConservationObstructionDependencySteps : List StepId :=
  [.deriveElectricConservationObstruction, .coupleMagneticBackground,
   .identifyElectricConservationCriterion]

def maxwellMixedAnomalyDependencySteps : List StepId :=
  [.deriveMixedAnomaly, .deriveTwoOneFormSymmetries, .deriveCurrentClosure,
   .identifyMaxwellCurrents, .importExteriorDerivativeLinearity, .applyMaxwellEquation,
   .applyBianchiIdentity, .assignCurrentSectors, .applyCurrentSymmetryPrinciple,
   .rejectCurrentImprovement, .deriveElectricConservationObstruction,
   .coupleMagneticBackground, .identifyElectricConservationCriterion,
   .applyMixedAnomalyCriterion, .selectGenericMagneticBackground]

def loopOrderParametersDependencySteps : List StepId :=
  [.deriveLoopOrderParameters, .identifyWilsonTHooftLineData, .applyLineChargePrinciple]

def bothSymmetriesBrokenDependencySteps : List StepId :=
  [.deriveBothSymmetriesBroken, .deriveLoopOrderParameters, .identifyWilsonTHooftLineData,
   .applyLineChargePrinciple, .identifyCoulombLoopBehavior, .applyLoopBreakingCriterion]

def maxwellPhotonGoldstoneDependencySteps : List StepId :=
  [.derivePhotonGoldstoneConclusion, .assignCurrentSectors, .deriveBothSymmetriesBroken,
   .deriveLoopOrderParameters, .identifyWilsonTHooftLineData, .applyLineChargePrinciple,
   .identifyCoulombLoopBehavior, .applyLoopBreakingCriterion,
   .importCurrentPhotonMatrixElements, .applyPhotonGoldstonePrinciple]

def chargedOrderSuppressionDependencySteps : List StepId :=
  [.deriveChargedOrderSuppression, .identifyInfraredPotentialDivergence,
   .stateCoulombExpectationLaw]

def lowDimensionalSymmetryUnbrokenDependencySteps : List StepId :=
  [.deriveLowDimensionalSymmetryUnbroken, .identifyLowDimensionalNoOrderScope,
   .selectChargedOrderParameter, .deriveChargedOrderSuppression,
   .identifyInfraredPotentialDivergence, .stateCoulombExpectationLaw,
   .applyUnbrokenSymmetryCriterion]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .higherFormKinematics, expectedSteps := [.defineHigherFormSymmetry] },
   { claim := .positiveFormExchange, expectedSteps := [.exchangePositiveFormDefects] },
   { claim := .abelianPositiveFormSymmetry, expectedSteps := abelianPositiveFormSymmetryDependencySteps },
   { claim := .linkingActionLaw, expectedSteps := [.stateLinkingActionLaw] },
   { claim := .linkedChargedOperatorAction, expectedSteps := linkedChargedOperatorActionDependencySteps },
   { claim := .compactChargedLoopSetup, expectedSteps := [.chooseCompactChargedLoop] },
   { claim := .chargedLoopWardIdentity, expectedSteps := [.applyChargedLoopWardIdentity] },
   { claim := .nontrivialLoopCharge, expectedSteps := [.identifyNontrivialLoopCharge] },
   { claim := .selectionRule, expectedSteps := selectionRuleDependencySteps },
   { claim := .maxwellCurrentDefinitions, expectedSteps := [.identifyMaxwellCurrents] },
   { claim := .linearExteriorDerivative, expectedSteps := [.importExteriorDerivativeLinearity] },
   { claim := .maxwellEquation, expectedSteps := [.applyMaxwellEquation] },
   { claim := .bianchiIdentity, expectedSteps := [.applyBianchiIdentity] },
   { claim := .closedMaxwellCurrents, expectedSteps := closedMaxwellCurrentsDependencySteps },
   { claim := .currentSectorAssignments, expectedSteps := [.assignCurrentSectors] },
   { claim := .currentSymmetryPrinciple, expectedSteps := [.applyCurrentSymmetryPrinciple] },
   { claim := .twoMaxwellOneFormSymmetries, expectedSteps := twoMaxwellOneFormSymmetriesDependencySteps },
   { claim := .magneticBackgroundEquation, expectedSteps := [.coupleMagneticBackground] },
   { claim := .electricConservationCriterion, expectedSteps := [.identifyElectricConservationCriterion] },
   { claim := .noCurrentImprovement, expectedSteps := [.rejectCurrentImprovement] },
   { claim := .electricConservationObstruction, expectedSteps := electricConservationObstructionDependencySteps },
   { claim := .genericMagneticBackground, expectedSteps := [.selectGenericMagneticBackground] },
   { claim := .mixedAnomalyCriterion, expectedSteps := [.applyMixedAnomalyCriterion] },
   { claim := .maxwellMixedAnomaly, expectedSteps := maxwellMixedAnomalyDependencySteps },
   { claim := .loopRealizations, expectedSteps := [.identifyWilsonTHooftLineData] },
   { claim := .lineChargePrinciple, expectedSteps := [.applyLineChargePrinciple] },
   { claim := .loopOrderParameters, expectedSteps := loopOrderParametersDependencySteps },
   { claim := .coulombLoopBehavior, expectedSteps := [.identifyCoulombLoopBehavior] },
   { claim := .loopBreakingCriterion, expectedSteps := [.applyLoopBreakingCriterion] },
   { claim := .bothSymmetriesBroken, expectedSteps := bothSymmetriesBrokenDependencySteps },
   { claim := .currentPhotonMatrixElements, expectedSteps := [.importCurrentPhotonMatrixElements] },
   { claim := .photonGoldstonePrinciple, expectedSteps := [.applyPhotonGoldstonePrinciple] },
   { claim := .maxwellPhotonGoldstone, expectedSteps := maxwellPhotonGoldstoneDependencySteps },
   { claim := .lowDimensionalNoOrderScope, expectedSteps := [.identifyLowDimensionalNoOrderScope] },
   { claim := .selectedChargedOrderParameter, expectedSteps := [.selectChargedOrderParameter] },
   { claim := .infraredPotentialDivergence, expectedSteps := [.identifyInfraredPotentialDivergence] },
   { claim := .coulombExpectationLaw, expectedSteps := [.stateCoulombExpectationLaw] },
   { claim := .chargedOrderSuppression, expectedSteps := chargedOrderSuppressionDependencySteps },
   { claim := .unbrokenSymmetryCriterion, expectedSteps := [.applyUnbrokenSymmetryCriterion] },
   { claim := .lowDimensionalSymmetryUnbroken, expectedSteps := lowDimensionalSymmetryUnbrokenDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .higherFormKinematics,
     expectedStatuses := [.definition] },
   { claim := .positiveFormExchange,
     expectedStatuses := [.paperDerivation] },
   { claim := .abelianPositiveFormSymmetry,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .linkingActionLaw,
     expectedStatuses := [.definition] },
   { claim := .linkedChargedOperatorAction,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .compactChargedLoopSetup,
     expectedStatuses := [.definition] },
   { claim := .chargedLoopWardIdentity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nontrivialLoopCharge,
     expectedStatuses := [.definition] },
   { claim := .selectionRule,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .maxwellCurrentDefinitions,
     expectedStatuses := [.definition] },
   { claim := .linearExteriorDerivative,
     expectedStatuses := [.importedResult] },
   { claim := .maxwellEquation,
     expectedStatuses := [.importedResult] },
   { claim := .bianchiIdentity,
     expectedStatuses := [.importedResult] },
   { claim := .closedMaxwellCurrents,
     expectedStatuses := [.paperDerivation, .definition, .importedResult] },
   { claim := .currentSectorAssignments,
     expectedStatuses := [.definition] },
   { claim := .currentSymmetryPrinciple,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .twoMaxwellOneFormSymmetries,
     expectedStatuses := [.paperDerivation, .definition, .importedResult, .physicalPrinciple] },
   { claim := .magneticBackgroundEquation,
     expectedStatuses := [.paperDerivation] },
   { claim := .electricConservationCriterion,
     expectedStatuses := [.logicalRule] },
   { claim := .noCurrentImprovement,
     expectedStatuses := [.paperDerivation] },
   { claim := .electricConservationObstruction,
     expectedStatuses := [.paperDerivation, .logicalRule] },
   { claim := .genericMagneticBackground,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .mixedAnomalyCriterion,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .maxwellMixedAnomaly,
     expectedStatuses := [.paperDerivation, .definition, .importedResult, .physicalPrinciple, .logicalRule] },
   { claim := .loopRealizations,
     expectedStatuses := [.definition] },
   { claim := .lineChargePrinciple,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .loopOrderParameters,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple] },
   { claim := .coulombLoopBehavior,
     expectedStatuses := [.importedResult] },
   { claim := .loopBreakingCriterion,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .bothSymmetriesBroken,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple, .importedResult] },
   { claim := .currentPhotonMatrixElements,
     expectedStatuses := [.importedResult] },
   { claim := .photonGoldstonePrinciple,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .maxwellPhotonGoldstone,
     expectedStatuses := [.paperDerivation, .definition, .physicalPrinciple, .importedResult] },
   { claim := .lowDimensionalNoOrderScope,
     expectedStatuses := [.definition] },
   { claim := .selectedChargedOrderParameter,
     expectedStatuses := [.definition] },
   { claim := .infraredPotentialDivergence,
     expectedStatuses := [.importedResult] },
   { claim := .coulombExpectationLaw,
     expectedStatuses := [.importedResult] },
   { claim := .chargedOrderSuppression,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .unbrokenSymmetryCriterion,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .lowDimensionalSymmetryUnbroken,
     expectedStatuses := [.paperDerivation, .definition, .importedResult, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .higherFormKinematics, expectedRoutes := [] },
   { route := .compactSelectionRule, expectedRoutes := [] },
   { route := .maxwellOneFormSymmetries, expectedRoutes := [] },
   { route := .maxwellMixedAnomaly, expectedRoutes := [.maxwellOneFormSymmetries] },
   { route := .maxwellSpontaneousBreaking, expectedRoutes := [.maxwellOneFormSymmetries] },
   { route := .infraredNoOrder, expectedRoutes := [] }]

inductive BoundaryId where
  | commutingProductsNotContinuousDefectExchange
  | chargedCompactLoopNotZeroExpectation
  | chargedCompactLoopNotWardIdentity
  | lowDimensionAndCoulombLawNotInfraredDivergence
  | infraredDivergenceNotOrderSuppression
  | oneFormNoOrderNotAbsenceOfOtherOrder
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .commutingProductsNotContinuousDefectExchange =>
      PaperFidelity.Separates
        (orderedDefectProductsAgree .commutingProductsOnly)
        (continuousDefectExchangeWitnessed .commutingProductsOnly)
  | .chargedCompactLoopNotZeroExpectation =>
      PaperFidelity.Separates
        ((compactChargedLoopWithoutWardIdentity.CompactChargedLoopSetup ∧ compactChargedLoopWithoutWardIdentity.HasNontrivialCharge))
        (compactChargedLoopWithoutWardIdentity.ChargedLoopExpectationVanishes)
  | .chargedCompactLoopNotWardIdentity =>
      PaperFidelity.Separates
        ((compactChargedLoopWithoutWardIdentity.CompactChargedLoopSetup ∧ compactChargedLoopWithoutWardIdentity.HasNontrivialCharge))
        (compactChargedLoopWithoutWardIdentity.WardIdentity)
  | .lowDimensionAndCoulombLawNotInfraredDivergence =>
      PaperFidelity.Separates
        ((lowDimensionWithoutInfraredDivergence.HasContinuousLowDimensionalScopeAt ∧ lowDimensionWithoutInfraredDivergence.HasChargedOrderParameterAt ∧ lowDimensionWithoutInfraredDivergence.HasCoulombExpectationLawAt))
        (InfraredHigherFormFramework.InfraredPotentialDivergesAt lowDimensionWithoutInfraredDivergence)
  | .infraredDivergenceNotOrderSuppression =>
      PaperFidelity.Separates
        ((divergentPotentialWithoutSuppression.HasContinuousLowDimensionalScopeAt ∧ divergentPotentialWithoutSuppression.HasChargedOrderParameterAt ∧ divergentPotentialWithoutSuppression.InfraredPotentialDivergesAt))
        (InfraredHigherFormFramework.ChargedOrderExpectationSuppressedAt divergentPotentialWithoutSuppression)
  | .oneFormNoOrderNotAbsenceOfOtherOrder =>
      PaperFidelity.Separates
        ((InfraredHigherFormFramework.ChargedOrderExpectationSuppressedAt continuousOneFormInThreeDimensions ∧ ¬continuousOneFormInThreeDimensions.spontaneouslyBroken continuousOneFormInThreeDimensions.selectedSymmetry))
        (continuousOneFormInThreeDimensions.otherOrderValue = 0)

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
  | commutingProductsNotContinuousDefectExchange =>
      exact commuting_ordered_products_do_not_supply_continuous_defect_exchange
  | chargedCompactLoopNotZeroExpectation =>
      have witness := compact_nontrivially_charged_loop_need_not_have_zero_expectation
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.1⟩
  | chargedCompactLoopNotWardIdentity =>
      have witness := compact_nontrivially_charged_loop_need_not_have_zero_expectation
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩
  | lowDimensionAndCoulombLawNotInfraredDivergence =>
      have witness := low_dimension_and_coulomb_law_do_not_supply_infrared_divergence
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2.1⟩
  | infraredDivergenceNotOrderSuppression =>
      have witness := infrared_divergence_without_expectation_law_does_not_forbid_breaking
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2.1⟩
  | oneFormNoOrderNotAbsenceOfOtherOrder =>
      have witness := continuous_one_form_three_dimensional_infrared_limit_is_unbroken
      exact ⟨⟨witness.2.2.2.2.1, witness.2.2.2.2.2.1⟩, witness.2.2.2.2.2.2⟩

theorem fidelity_certificate
    {G : Type uG} {Defect : Type uDefect}
    {ChargedOperator : Type uCharged} {Phase : Type uPhase}
    {Spacetime : Type uSpacetime} {Loop : Type uLoop}
    {TwoForm : Type uTwoForm} {ThreeForm : Type uThreeForm}
    {Photon : Type uPhoton} {Background : Type uBackground}
    [Group G] [Group Phase]
    (context : SemanticContext G Defect ChargedOperator Phase Spacetime Loop
      TwoForm ThreeForm Photon Background)
    (higherFormKinematics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherFormKinematics)
    (compactSelectionRule : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactSelectionRule)
    (maxwellOneFormSymmetries : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellOneFormSymmetries)
    (maxwellMixedAnomaly : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellMixedAnomaly)
    (maxwellSpontaneousBreaking : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellSpontaneousBreaking)
    (infraredNoOrder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infraredNoOrder)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | higherFormKinematics => exact higherFormKinematics
  | compactSelectionRule => exact compactSelectionRule
  | maxwellOneFormSymmetries => exact maxwellOneFormSymmetries
  | maxwellMixedAnomaly => exact maxwellMixedAnomaly
  | maxwellSpontaneousBreaking => exact maxwellSpontaneousBreaking
  | infraredNoOrder => exact infraredNoOrder

end Fidelity

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014

