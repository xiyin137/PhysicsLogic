import PhysicsLogic.Papers.HalperinNelson1978.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for HalperinNelson1978

Elastic recursion, dislocation unbinding, independent orientational stiffness, expected quarter exponent, disclination transition, and unexcluded competing melting mechanisms remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HalperinNelson1978

open PhysicsLogic.Logic

namespace Fidelity

open HalperinNelsonFormulaReadout.Countermodels
open MeltingFramework.Countermodels

def smoothResultDependencySteps : List StepId :=
  [.deriveSmoothResult, .stateSmoothSetup, .supplySmoothCalculation]

def dislocationFormulaDependencySteps : List StepId :=
  [.retainDislocationFormula, .deriveSmoothResult, .stateSmoothSetup,
   .supplySmoothCalculation, .supplyDislocationCalculation]

def dislocationResultDependencySteps : List StepId :=
  [.deriveDislocationResult, .deriveSmoothResult, .stateSmoothSetup,
   .supplySmoothCalculation, .supplyDislocationCalculation, .stateDislocationBridge]

def criticalFormulaDependencySteps : List StepId :=
  [.retainCriticalFormula, .deriveSmoothResult, .stateSmoothSetup,
   .supplySmoothCalculation, .supplyDislocationCalculation, .supplyCriticalCalculation]

def criticalResultDependencySteps : List StepId :=
  [.deriveCriticalResult, .deriveSmoothResult, .stateSmoothSetup,
   .supplySmoothCalculation, .supplyDislocationCalculation, .supplyCriticalCalculation]

def orientationalResultDependencySteps : List StepId :=
  [.deriveOrientationalResult, .deriveDislocationResult, .deriveSmoothResult,
   .stateSmoothSetup, .supplySmoothCalculation, .supplyDislocationCalculation,
   .stateDislocationBridge, .supplyOrientationalCalculation,
   .stateOrientationalExpectation]

def substrateResultDependencySteps : List StepId :=
  [.deriveSubstrateResult, .stateSubstrateSetup, .deriveDislocationResult,
   .deriveSmoothResult, .stateSmoothSetup, .supplySmoothCalculation,
   .supplyDislocationCalculation, .stateDislocationBridge, .supplySubstrateCalculation]

def scopeResultDependencySteps : List StepId :=
  [.retainScopedConclusion, .stateScopeSetup, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .smoothSetup, expectedSteps := [.stateSmoothSetup] },
   { claim := .smoothCalculation, expectedSteps := [.supplySmoothCalculation] },
   { claim := .smoothResult, expectedSteps := smoothResultDependencySteps },
   { claim := .dislocationCalculation, expectedSteps := [.supplyDislocationCalculation] },
   { claim := .dislocationFormula, expectedSteps := dislocationFormulaDependencySteps },
   { claim := .dislocationBridge, expectedSteps := [.stateDislocationBridge] },
   { claim := .dislocationResult, expectedSteps := dislocationResultDependencySteps },
   { claim := .criticalCalculation, expectedSteps := [.supplyCriticalCalculation] },
   { claim := .criticalFormula, expectedSteps := criticalFormulaDependencySteps },
   { claim := .criticalResult, expectedSteps := criticalResultDependencySteps },
   { claim := .orientationalCalculation, expectedSteps := [.supplyOrientationalCalculation] },
   { claim := .orientationalExpectation, expectedSteps := [.stateOrientationalExpectation] },
   { claim := .orientationalResult, expectedSteps := orientationalResultDependencySteps },
   { claim := .substrateSetup, expectedSteps := [.stateSubstrateSetup] },
   { claim := .substrateCalculation, expectedSteps := [.supplySubstrateCalculation] },
   { claim := .substrateResult, expectedSteps := substrateResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := [.stateScopeSetup] },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .smoothSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .smoothCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .smoothResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .dislocationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dislocationFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .dislocationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .dislocationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation, .interpretiveInference] },
   { claim := .criticalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .criticalFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .criticalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation] },
   { claim := .orientationalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .orientationalExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .orientationalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation, .interpretiveInference, .authorExpectation] },
   { claim := .substrateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .substrateCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .substrateResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation, .interpretiveInference] },
   { claim := .scopeSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .smoothSolid, expectedRoutes := [] },
   { route := .dislocationUnbinding, expectedRoutes := [.smoothSolid] },
   { route := .criticalBehavior, expectedRoutes := [.dislocationUnbinding] },
   { route := .orientationalPhase, expectedRoutes := [.dislocationUnbinding] },
   { route := .periodicSubstrate, expectedRoutes := [.smoothSolid, .dislocationUnbinding] },
   { route := .scopeAndAlternatives, expectedRoutes := [] }]

inductive BoundaryId where
  | namedMeltingOutputsNotShearFlow
  | namedMeltingOutputsNotCriticalRelation
  | stiffnessRelationNotQuarterExponent
  | dislocationUnbindingNotDisclinationUnbinding
  | controlledDislocationsNotExcludingFirstOrder
  | integerBurgersVectorsNotChargeNeutrality
  | positiveCoreEnergyNotChargeNeutrality
  | globalChargeNeutralityNotBoundDislocationPairs
  | zeroFugacityFixedPointNotPositiveShearCorrection
  | positiveFugacityNotPerturbativeControl
  | shearFlowNotIndependentBulkFlow
  | elasticFlowsNotIndependentFugacityFlow
  | exponentialTranslationNotExponentialHexaticOrder
  | algebraicHexaticOrderNotTrueLongRangeOrder
  | sixfoldOrderInvarianceNotFreeDisclinations
  | freeHexaticDislocationsNotFreeDisclinations
  | sourceStiffnessRelationNotUpperQuarterExponent
  | sourceMeltingExponentNotKTHalfExponent
  | boundedApproximationNotExactTruncatedDecimal
  | substrateIrrelevanceNotDislocationStability
  | dislocationStabilityNotSubstrateIrrelevance
  | stableSignsNotPrintedSubstrateEigenvalue
  | shortCommensurateVectorNotFloatingStability
  | stableSignsNotNonzeroSubstratePerturbation
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedMeltingOutputsNotShearFlow =>
      PaperFidelity.Separates
        (NamedMeltingOutputsAt wrongNamedOutputs)
        (wrongNamedOutputs.EquationsThreeThroughFiveAndCouplingAt)
  | .namedMeltingOutputsNotCriticalRelation =>
      PaperFidelity.Separates
        (NamedMeltingOutputsAt wrongNamedOutputs)
        (wrongNamedOutputs.CriticalCouplingAndEquationSevenAt)
  | .stiffnessRelationNotQuarterExponent =>
      PaperFidelity.Separates
        (stiffnessRelationWithoutQuarterTransition.HasCalculatedStiffnessRelation)
        (stiffnessRelationWithoutQuarterTransition.HasQuarterTransitionExponent)
  | .dislocationUnbindingNotDisclinationUnbinding =>
      PaperFidelity.Separates
        (controlledDislocationsWithOpenAlternativeMelting.HasControlledDislocationUnbinding)
        (controlledDislocationsWithOpenAlternativeMelting.HasFreeDisclinationTransition)
  | .controlledDislocationsNotExcludingFirstOrder =>
      PaperFidelity.Separates
        (controlledDislocationsWithOpenAlternativeMelting.HasControlledDislocationUnbinding)
        (controlledDislocationsWithOpenAlternativeMelting.ExcludesCompetingFirstOrderMelting)
  | .integerBurgersVectorsNotChargeNeutrality =>
      PaperFidelity.Separates
        (HasIntegerTriangularBurgersAssignment
          nonneutralIntegerTriangularDislocations)
        (HasZeroNetBurgersCharge nonneutralIntegerTriangularDislocations)
  | .positiveCoreEnergyNotChargeNeutrality =>
      PaperFidelity.Separates
        (HasPositiveDislocationCoreEnergy
          nonneutralIntegerTriangularDislocations)
        (HasZeroNetBurgersCharge nonneutralIntegerTriangularDislocations)
  | .globalChargeNeutralityNotBoundDislocationPairs =>
      PaperFidelity.Separates
        (HasNeutralBurgersPopulation neutralPopulationWithFreeDislocations)
        (HasOnlyBoundDislocations neutralPopulationWithFreeDislocations)
  | .zeroFugacityFixedPointNotPositiveShearCorrection =>
      PaperFidelity.Separates
        HalperinNelsonFormulaReadout.physicalCriticalTriangularCrystal.EquationsThreeThroughFiveAndCouplingAt
        (HasPositiveQuadraticShearCorrection
          HalperinNelsonFormulaReadout.physicalCriticalTriangularCrystal)
  | .positiveFugacityNotPerturbativeControl =>
      PaperFidelity.Separates
        (HasNonzeroDislocationFugacity uncontrolledLargeFugacityCrystal)
        (HasPerturbativelySmallDislocationFugacity
          uncontrolledLargeFugacityCrystal)
  | .shearFlowNotIndependentBulkFlow =>
      PaperFidelity.Separates
        crystalWithIndependentWrongBulkFlow.EquationThreeReducedShearFlowAt
        crystalWithIndependentWrongBulkFlow.EquationFourReducedBulkFlowAt
  | .elasticFlowsNotIndependentFugacityFlow =>
      PaperFidelity.Separates
        (crystalWithIndependentWrongFugacityFlow.EquationThreeReducedShearFlowAt /\
          crystalWithIndependentWrongFugacityFlow.EquationFourReducedBulkFlowAt)
        crystalWithIndependentWrongFugacityFlow.EquationFiveFugacityFlowAt
  | .exponentialTranslationNotExponentialHexaticOrder =>
      PaperFidelity.Separates
        (HasExponentialTranslationalCorrelation
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
        (HasExponentialOrientationalCorrelation
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
  | .algebraicHexaticOrderNotTrueLongRangeOrder =>
      PaperFidelity.Separates
        (HasAlgebraicOrientationalCorrelation
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
        (HasTrueLongRangeOrientationalOrder
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
  | .sixfoldOrderInvarianceNotFreeDisclinations =>
      PaperFidelity.Separates
        (HasSixfoldRotationallyInvariantOrderParameter
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
        (HasFreeIntermediateDisclinations
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
  | .freeHexaticDislocationsNotFreeDisclinations =>
      PaperFidelity.Separates
        (HasFreeIntermediateDislocations
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
        (HasFreeIntermediateDisclinations
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
  | .sourceStiffnessRelationNotUpperQuarterExponent =>
      PaperFidelity.Separates
        (HasPrintedSixfoldStiffnessRelation
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
        (HasExpectedQuarterExponentAtSelectedTemperature
          SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic)
  | .sourceMeltingExponentNotKTHalfExponent =>
      PaperFidelity.Separates
        (HasSourceBoundedMeltingExponent
          EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength)
        (HasKosterlitzThoulessHalfExponent
          EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength)
  | .boundedApproximationNotExactTruncatedDecimal =>
      PaperFidelity.Separates
        (HasSourceBoundedMeltingExponent
          alternateSourceCompatibleMeltingExponent)
        (HasExactTruncatedDecimalMeltingExponent
          alternateSourceCompatibleMeltingExponent)
  | .substrateIrrelevanceNotDislocationStability =>
      PaperFidelity.Separates
        irrelevantSubstrateWithUnstableElasticCoupling.HasIrrelevantSubstratePerturbation
        irrelevantSubstrateWithUnstableElasticCoupling.HasStableDislocationCoupling
  | .dislocationStabilityNotSubstrateIrrelevance =>
      PaperFidelity.Separates
        PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid.HasStableDislocationCoupling
        PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid.HasIrrelevantSubstratePerturbation
  | .stableSignsNotPrintedSubstrateEigenvalue =>
      PaperFidelity.Separates
        (stableSignsWithIncorrectSubstrateEigenvalue.HasIrrelevantSubstratePerturbation /\
          stableSignsWithIncorrectSubstrateEigenvalue.HasStableDislocationCoupling)
        stableSignsWithIncorrectSubstrateEigenvalue.HasPrintedSubstrateEigenvalue
  | .shortCommensurateVectorNotFloatingStability =>
      PaperFidelity.Separates
        (HasShortCommensurateSubstrateVector
          PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid)
        PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid.HasIrrelevantSubstratePerturbation
  | .stableSignsNotNonzeroSubstratePerturbation =>
      PaperFidelity.Separates
        (zeroAmplitudeSubstrateWithStableSigns.HasIrrelevantSubstratePerturbation /\
          zeroAmplitudeSubstrateWithStableSigns.HasStableDislocationCoupling)
        (HasNonzeroSubstratePerturbation zeroAmplitudeSubstrateWithStableSigns)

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
  | namedMeltingOutputsNotShearFlow =>
      exact by have w := named_melting_outputs_do_not_supply_equations_three_through_five_and_seven; exact ⟨w.1, w.2.1⟩
  | namedMeltingOutputsNotCriticalRelation =>
      exact by have w := named_melting_outputs_do_not_supply_equations_three_through_five_and_seven; exact ⟨w.1, w.2.2⟩
  | stiffnessRelationNotQuarterExponent =>
      exact stiffness_relation_does_not_supply_quarter_transition_expectation
  | dislocationUnbindingNotDisclinationUnbinding =>
      exact dislocation_unbinding_does_not_supply_disclination_unbinding
  | controlledDislocationsNotExcludingFirstOrder =>
      exact perturbative_dislocation_control_does_not_exclude_first_order_melting
  | integerBurgersVectorsNotChargeNeutrality =>
      exact integer_triangular_burgers_vectors_do_not_supply_charge_neutrality
  | positiveCoreEnergyNotChargeNeutrality =>
      exact positive_dislocation_core_energy_does_not_supply_charge_neutrality
  | globalChargeNeutralityNotBoundDislocationPairs =>
      exact global_burgers_neutrality_does_not_require_bound_dislocation_pairs
  | zeroFugacityFixedPointNotPositiveShearCorrection =>
      exact zero_fugacity_fixed_point_does_not_supply_a_nonzero_shear_correction
  | positiveFugacityNotPerturbativeControl =>
      exact positive_dislocation_fugacity_does_not_supply_perturbative_control
  | shearFlowNotIndependentBulkFlow =>
      exact the_printed_shear_flow_does_not_supply_the_independent_bulk_flow
  | elasticFlowsNotIndependentFugacityFlow =>
      exact the_two_elastic_flows_do_not_supply_the_independent_fugacity_flow
  | exponentialTranslationNotExponentialHexaticOrder =>
      exact
        exponential_translational_decay_does_not_impose_exponential_hexatic_decay
  | algebraicHexaticOrderNotTrueLongRangeOrder =>
      exact algebraic_sixfold_order_does_not_supply_true_long_range_order
  | sixfoldOrderInvarianceNotFreeDisclinations =>
      exact sixfold_rotational_invariance_does_not_unbind_disclinations
  | freeHexaticDislocationsNotFreeDisclinations =>
      exact free_hexatic_dislocations_do_not_supply_free_disclinations
  | sourceStiffnessRelationNotUpperQuarterExponent =>
      exact
        printed_hexatic_stiffness_does_not_imply_the_upper_transition_exponent
  | sourceMeltingExponentNotKTHalfExponent =>
      exact the_source_melting_exponent_is_not_the_kt_half_exponent
  | boundedApproximationNotExactTruncatedDecimal =>
      exact
        the_printed_approximation_does_not_fix_its_truncated_decimal_exactly
  | substrateIrrelevanceNotDislocationStability =>
      exact substrate_irrelevance_does_not_supply_dislocation_stability
  | dislocationStabilityNotSubstrateIrrelevance =>
      exact
        dislocation_stability_does_not_make_a_commensurate_substrate_irrelevant
  | stableSignsNotPrintedSubstrateEigenvalue =>
      exact
        stable_inequality_signs_do_not_supply_the_printed_substrate_eigenvalue
  | shortCommensurateVectorNotFloatingStability =>
      exact
        a_short_commensurate_reciprocal_vector_does_not_preserve_floating_stability
  | stableSignsNotNonzeroSubstratePerturbation =>
      exact
        stable_substrate_and_dislocation_signs_do_not_supply_nonzero_pinning

theorem fidelity_certificate
    {T : MeltingTypes}
    (context : SemanticContext T)
    (smoothSolid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smoothSolid)
    (dislocationUnbinding : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dislocationUnbinding)
    (criticalBehavior : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criticalBehavior)
    (orientationalPhase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orientationalPhase)
    (periodicSubstrate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicSubstrate)
    (scopeAndAlternatives : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndAlternatives)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | smoothSolid => exact smoothSolid
  | dislocationUnbinding => exact dislocationUnbinding
  | criticalBehavior => exact criticalBehavior
  | orientationalPhase => exact orientationalPhase
  | periodicSubstrate => exact periodicSubstrate
  | scopeAndAlternatives => exact scopeAndAlternatives

end Fidelity

end PhysicsLogic.Papers.HalperinNelson1978
