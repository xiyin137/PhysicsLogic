import PhysicsLogic.Papers.Young1979.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Young1979

Printed vector-gas recursion, partial substrate consistency, complete recursion equivalence, dislocation-transition calculation, critical response, and unresolved competing first-order melting remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Young1979

open PhysicsLogic.Logic

namespace Fidelity

open YoungRecursionFormulaReadout.Countermodels
open VectorCoulombGasFramework.DependencyCountermodels

def solidResultDependencySteps : List StepId :=
  [.deriveSolidResult, .stateSolidSetup, .supplySolidCalculation]

def recursionSetupDependencySteps : List StepId :=
  [.deriveRecursionSetup, .stateSolidSetup, .stateRecursionLocalSetup]

def recursionFormulaDependencySteps : List StepId :=
  [.retainRecursionFormula, .deriveRecursionSetup, .stateSolidSetup,
   .stateRecursionLocalSetup, .supplyRecursionCalculation]

def recursionResultDependencySteps : List StepId :=
  [.deriveRecursionResult, .deriveRecursionSetup, .stateSolidSetup,
   .stateRecursionLocalSetup, .supplyRecursionCalculation]

def periodicSubstrateResultDependencySteps : List StepId :=
  [.derivePeriodicSubstrateResult, .statePeriodicSubstrateSetup,
   .supplyPeriodicSubstrateCalculation]

def periodicSubstrateConsistencyResultDependencySteps : List StepId :=
  [.derivePeriodicSubstrateConsistencyResult, .deriveRecursionResult,
   .deriveRecursionSetup, .stateSolidSetup, .stateRecursionLocalSetup,
   .supplyRecursionCalculation, .derivePeriodicSubstrateResult,
   .statePeriodicSubstrateSetup, .supplyPeriodicSubstrateCalculation,
   .statePeriodicSubstrateConsistencyBridge]

def transitionResultDependencySteps : List StepId :=
  [.deriveTransitionResult, .deriveRecursionResult, .deriveRecursionSetup,
   .stateSolidSetup, .stateRecursionLocalSetup, .supplyRecursionCalculation,
   .supplyFlowCalculation, .stateUnbindingBridge]

def criticalFormulaDependencySteps : List StepId :=
  [.retainCriticalFormula, .deriveRecursionResult, .deriveRecursionSetup,
   .stateSolidSetup, .stateRecursionLocalSetup, .supplyRecursionCalculation,
   .supplyCriticalCalculation]

def criticalResultDependencySteps : List StepId :=
  [.deriveCriticalResult, .deriveRecursionResult, .deriveRecursionSetup,
   .stateSolidSetup, .stateRecursionLocalSetup, .supplyRecursionCalculation,
   .supplyCriticalCalculation]

def scopeSetupDependencySteps : List StepId :=
  [.retainScopeSetup, .deriveRecursionSetup, .stateSolidSetup, .stateRecursionLocalSetup]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .retainScopeSetup, .deriveRecursionSetup, .stateSolidSetup,
   .stateRecursionLocalSetup, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .solidSetup, expectedSteps := [.stateSolidSetup] },
   { claim := .solidCalculation, expectedSteps := [.supplySolidCalculation] },
   { claim := .solidResult, expectedSteps := solidResultDependencySteps },
   { claim := .recursionLocalSetup, expectedSteps := [.stateRecursionLocalSetup] },
   { claim := .recursionSetup, expectedSteps := recursionSetupDependencySteps },
   { claim := .recursionCalculation, expectedSteps := [.supplyRecursionCalculation] },
   { claim := .recursionFormula, expectedSteps := recursionFormulaDependencySteps },
   { claim := .recursionResult, expectedSteps := recursionResultDependencySteps },
   { claim := .periodicSubstrateSetup, expectedSteps := [.statePeriodicSubstrateSetup] },
   { claim := .periodicSubstrateCalculation, expectedSteps := [.supplyPeriodicSubstrateCalculation] },
   { claim := .periodicSubstrateResult, expectedSteps := periodicSubstrateResultDependencySteps },
   { claim := .periodicSubstrateConsistencyBridge, expectedSteps := [.statePeriodicSubstrateConsistencyBridge] },
   { claim := .periodicSubstrateConsistencyResult, expectedSteps := periodicSubstrateConsistencyResultDependencySteps },
   { claim := .flowCalculation, expectedSteps := [.supplyFlowCalculation] },
   { claim := .unbindingBridge, expectedSteps := [.stateUnbindingBridge] },
   { claim := .transitionResult, expectedSteps := transitionResultDependencySteps },
   { claim := .criticalCalculation, expectedSteps := [.supplyCriticalCalculation] },
   { claim := .criticalFormula, expectedSteps := criticalFormulaDependencySteps },
   { claim := .criticalResult, expectedSteps := criticalResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := scopeSetupDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .solidSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .solidCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .solidResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .recursionLocalSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .recursionSetup, expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .recursionCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .recursionFormula, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .recursionResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .periodicSubstrateSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .periodicSubstrateCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .periodicSubstrateResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .periodicSubstrateConsistencyBridge, expectedStatuses := [.paperDerivation] },
   { claim := .periodicSubstrateConsistencyResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .flowCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .unbindingBridge, expectedStatuses := [.interpretiveInference] },
   { claim := .transitionResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .interpretiveInference] },
   { claim := .criticalCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .criticalFormula, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .deferredCalculation] },
   { claim := .criticalResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .deferredCalculation] },
   { claim := .scopeSetup, expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .scopeAssessment, expectedStatuses := [.openObligation] },
   { claim := .scopeResult, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .renormalizedSolid, expectedRoutes := [] },
   { route := .selfConsistentRecursions, expectedRoutes := [.renormalizedSolid] },
   { route := .periodicSubstrateDerivation, expectedRoutes := [] },
   { route := .periodicSubstrateConsistencyCheck, expectedRoutes := [.selfConsistentRecursions, .periodicSubstrateDerivation] },
   { route := .dislocationTransition, expectedRoutes := [.selfConsistentRecursions] },
   { route := .criticalBehavior, expectedRoutes := [.selfConsistentRecursions] },
   { route := .scopeAndCaveats, expectedRoutes := [.selfConsistentRecursions] }]

inductive BoundaryId where
  | namedFlowOutputsNotPrintedRecursion
  | namedFlowOutputsNotPrintedCriticalEquations
  | substrateConsistencyNotTransitionCalculation
  | substrateConsistencyNotCriticalResponse
  | selectedRecursionNotFullSubstrateEquivalence
  | substrateConsistencyNotExclusionOfFirstOrderMelting
  | triangularFusionNotSquareUnitFusion
  | triangularGeometryNotUnitFusion
  | unitFusionNotPhysicalAngularForce
  | unitFusionNotNonzeroFugacity
  | nonzeroFugacityNotCompositeChannel
  | physicalAngularForceNotRadialOnly
  | triangularQuadraticChannelNotSquareChannel
  | physicalExponentNotScalarCoulombGasExponent
  | equalForcesNotCriticalExponent
  | shearLossNotZeroBulkModulus
  | shearLossNotLostOrientationalCorrelations
  | dislocationBulkNotTrueBulkModulus
  | bulkCorrectionNotPositiveSign
  | solidSideScopeNotDisclinationCalculation
  | criticalExponentNotExcludedFirstOrderMelting
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedFlowOutputsNotPrintedRecursion =>
      PaperFidelity.Separates
        (NamedFlowOutputsAt wrongNamedFlowOutputs)
        (wrongNamedFlowOutputs.EquationsTwentyFiveAt)
  | .namedFlowOutputsNotPrintedCriticalEquations =>
      PaperFidelity.Separates
        (NamedFlowOutputsAt wrongNamedFlowOutputs)
        (wrongNamedFlowOutputs.EquationsTwentySixThroughTwentyNineAt)
  | .substrateConsistencyNotTransitionCalculation =>
      PaperFidelity.Separates
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasOrientationalBiasWithoutPinning ∧ selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement)
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasCompletedTransitionCalculation)
  | .substrateConsistencyNotCriticalResponse =>
      PaperFidelity.Separates
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasOrientationalBiasWithoutPinning ∧ selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement)
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasCompletedCriticalResponseCalculation)
  | .selectedRecursionNotFullSubstrateEquivalence =>
      PaperFidelity.Separates
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement)
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasFullRecursionAgreement)
  | .substrateConsistencyNotExclusionOfFirstOrderMelting =>
      PaperFidelity.Separates
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.HasOrientationalBiasWithoutPinning ∧ selectedSubstrateRecursionWithOpenMeltingAlternatives.HasSelectedRecursionAgreement)
        (selectedSubstrateRecursionWithOpenMeltingAlternatives.ExcludesCompetingFirstOrderTransition)
  | .triangularFusionNotSquareUnitFusion =>
      PaperFidelity.Separates
        OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.HasTriangularUnitBurgersFusion
        (OriginalTriangularDefectReadout.squareSquaredLength
          OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.squareCompositeBurgersVector = 1)
  | .triangularGeometryNotUnitFusion =>
      PaperFidelity.Separates
        triangularGeometryWithoutUnitFusion.HasDistinctTriangularAndSquareDualGeometry
        triangularGeometryWithoutUnitFusion.HasTriangularUnitBurgersFusion
  | .unitFusionNotPhysicalAngularForce =>
      PaperFidelity.Separates
        triangularFusionWithoutAngularForce.HasTriangularUnitBurgersFusion
        triangularFusionWithoutAngularForce.HasPhysicalEqualRadialAndAngularForces
  | .unitFusionNotNonzeroFugacity =>
      PaperFidelity.Separates
        triangularFusionWithZeroFugacity.HasTriangularUnitBurgersFusion
        triangularFusionWithZeroFugacity.HasTriangularOnlyQuadraticFugacityChannel
  | .nonzeroFugacityNotCompositeChannel =>
      PaperFidelity.Separates
        (0 < nonzeroFugacityWithoutCompositeChannel.dislocationFugacityValue)
        nonzeroFugacityWithoutCompositeChannel.HasTriangularOnlyQuadraticFugacityChannel
  | .physicalAngularForceNotRadialOnly =>
      PaperFidelity.Separates
        OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.HasPhysicalEqualRadialAndAngularForces
        (OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.angularInteractionStrengthValue = 0)
  | .triangularQuadraticChannelNotSquareChannel =>
      PaperFidelity.Separates
        (0 < OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.triangularQuadraticFugacityCoefficientValue)
        (0 < OriginalTriangularDefectReadout.originalTriangularAndSquareBurgersGeometries.squareQuadraticFugacityCoefficientValue)
  | .physicalExponentNotScalarCoulombGasExponent =>
      PaperFidelity.Separates
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasPrintedEqualForceCriticalExponent
        (OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.physicalCriticalExponentValue = (1 / 2 : Real))
  | .equalForcesNotCriticalExponent =>
      PaperFidelity.Separates
        (equalForcesWithIncorrectExponent.angularInteractionStrengthValue =
          equalForcesWithIncorrectExponent.radialInteractionStrengthValue)
        equalForcesWithIncorrectExponent.HasPrintedEqualForceCriticalExponent
  | .shearLossNotZeroBulkModulus =>
      PaperFidelity.Separates
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasDislocationDrivenShearLoss
        (OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.trueBulkModulusValue = 0)
  | .shearLossNotLostOrientationalCorrelations =>
      PaperFidelity.Separates
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasDislocationDrivenShearLoss
        (OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.orientationalCorrelationExponentValue = 0)
  | .dislocationBulkNotTrueBulkModulus =>
      PaperFidelity.Separates
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasVacancyCorrectedTrueBulkModulus
        (OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.dislocationOnlyBulkModulusValue =
          OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.trueBulkModulusValue)
  | .bulkCorrectionNotPositiveSign =>
      PaperFidelity.Separates
        negativeVacancyInterstitialBulkCorrection.HasVacancyCorrectedTrueBulkModulus
        (0 < negativeVacancyInterstitialBulkCorrection.vacancyInterstitialBulkContributionValue)
  | .solidSideScopeNotDisclinationCalculation =>
      PaperFidelity.Separates
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasRestrictedSolidSideScope
        (0 < OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.analyzedDisclinationTransitionCount)
  | .criticalExponentNotExcludedFirstOrderMelting =>
      PaperFidelity.Separates
        OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.HasPrintedEqualForceCriticalExponent
        (0 < OriginalMeltingCriticalScopeReadout.originalEqualForceCriticalResponseAndOpenScope.excludedCompetingFirstOrderTransitionCount)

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
  | namedFlowOutputsNotPrintedRecursion =>
      exact by have w := named_flow_outputs_do_not_supply_equations_twenty_five_through_twenty_nine; exact ⟨w.1, w.2.1⟩
  | namedFlowOutputsNotPrintedCriticalEquations =>
      exact by have w := named_flow_outputs_do_not_supply_equations_twenty_five_through_twenty_nine; exact ⟨w.1, w.2.2⟩
  | substrateConsistencyNotTransitionCalculation =>
      exact by have w := periodic_substrate_consistency_does_not_require_transition_or_critical_results; exact ⟨⟨w.1, w.2.1⟩, w.2.2.1⟩
  | substrateConsistencyNotCriticalResponse =>
      exact by have w := periodic_substrate_consistency_does_not_require_transition_or_critical_results; exact ⟨⟨w.1, w.2.1⟩, w.2.2.2⟩
  | selectedRecursionNotFullSubstrateEquivalence =>
      exact single_recursion_coefficient_does_not_establish_full_substrate_equivalence
  | substrateConsistencyNotExclusionOfFirstOrderMelting =>
      exact by have w := periodic_substrate_consistency_does_not_exclude_first_order_transition; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | triangularFusionNotSquareUnitFusion =>
      exact triangular_unit_burgers_fusion_does_not_exist_for_two_square_unit_vectors
  | triangularGeometryNotUnitFusion =>
      exact triangular_lattice_geometry_does_not_by_itself_supply_unit_burgers_fusion
  | unitFusionNotPhysicalAngularForce =>
      exact unit_burgers_fusion_does_not_supply_the_physical_angular_force
  | unitFusionNotNonzeroFugacity =>
      exact unit_vector_fusion_does_not_supply_a_nonzero_dislocation_fugacity
  | nonzeroFugacityNotCompositeChannel =>
      exact nonzero_dislocation_fugacity_does_not_supply_the_composite_charge_channel
  | physicalAngularForceNotRadialOnly =>
      exact the_physical_angular_force_cannot_be_identified_with_a_radial_only_model
  | triangularQuadraticChannelNotSquareChannel =>
      exact the_triangular_quadratic_fugacity_channel_is_absent_on_the_square_lattice
  | physicalExponentNotScalarCoulombGasExponent =>
      exact the_physical_equal_force_exponent_is_not_the_scalar_coulomb_gas_exponent
  | equalForcesNotCriticalExponent =>
      exact equal_radial_and_angular_forces_do_not_by_themselves_fix_the_critical_exponent
  | shearLossNotZeroBulkModulus =>
      exact dislocation_shear_relaxation_does_not_make_the_true_bulk_modulus_vanish
  | shearLossNotLostOrientationalCorrelations =>
      exact dislocation_shear_relaxation_does_not_destroy_orientational_correlations
  | dislocationBulkNotTrueBulkModulus =>
      exact the_dislocation_only_bulk_response_is_not_the_true_bulk_modulus
  | bulkCorrectionNotPositiveSign =>
      exact a_distinct_vacancy_corrected_bulk_modulus_does_not_determine_the_correction_sign
  | solidSideScopeNotDisclinationCalculation =>
      exact a_solid_side_recursion_does_not_analyze_the_later_disclination_transition
  | criticalExponentNotExcludedFirstOrderMelting =>
      exact the_physical_critical_exponent_does_not_exclude_competing_first_order_melting

theorem fidelity_certificate
    {T : MeltingTypes}
    (context : SemanticContext T)
    (renormalizedSolid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .renormalizedSolid)
    (selfConsistentRecursions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfConsistentRecursions)
    (periodicSubstrateDerivation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicSubstrateDerivation)
    (periodicSubstrateConsistencyCheck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicSubstrateConsistencyCheck)
    (dislocationTransition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dislocationTransition)
    (criticalBehavior : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criticalBehavior)
    (scopeAndCaveats : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndCaveats)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | renormalizedSolid => exact renormalizedSolid
  | selfConsistentRecursions => exact selfConsistentRecursions
  | periodicSubstrateDerivation => exact periodicSubstrateDerivation
  | periodicSubstrateConsistencyCheck => exact periodicSubstrateConsistencyCheck
  | dislocationTransition => exact dislocationTransition
  | criticalBehavior => exact criticalBehavior
  | scopeAndCaveats => exact scopeAndCaveats

end Fidelity

end PhysicsLogic.Papers.Young1979
