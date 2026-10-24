import PhysicsLogic.Papers.ReggeWheeler1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ReggeWheeler1957

All original source claims preserve the first-order Schwarzschild vacuum problem, tensor harmonics and gauge/parity split, printed odd master equations, independent odd/even boundary exclusions, static deformations, and explicitly linear stability scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ReggeWheeler1957

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def linearResultDependencySteps : List StepId :=
  [.establishLinearProblem, .stateLinearSetup, .deriveLinearProblem]

def parityResultDependencySteps : List StepId :=
  [.establishParityDecomposition, .establishLinearProblem, .stateLinearSetup,
   .deriveLinearProblem, .stateParitySetup, .calculateParityDecomposition]

def oddMasterFormulaDependencySteps : List StepId :=
  [.retainPrintedOddMasterEquations, .establishParityDecomposition, .establishLinearProblem,
   .stateLinearSetup, .deriveLinearProblem, .stateParitySetup, .calculateParityDecomposition,
   .stateOddMasterSetup, .calculateOddMasterEquation]

def oddMasterResultDependencySteps : List StepId :=
  [.establishOddMasterReduction, .establishParityDecomposition, .establishLinearProblem,
   .stateLinearSetup, .deriveLinearProblem, .stateParitySetup, .calculateParityDecomposition,
   .stateOddMasterSetup, .calculateOddMasterEquation, .retainPrintedOddMasterEquations]

def oddStabilityResultDependencySteps : List StepId :=
  [.establishOddStability, .establishOddMasterReduction, .establishParityDecomposition,
   .establishLinearProblem, .stateLinearSetup, .deriveLinearProblem, .stateParitySetup,
   .calculateParityDecomposition, .stateOddMasterSetup, .calculateOddMasterEquation,
   .retainPrintedOddMasterEquations, .stateOddStabilitySetup, .calculateOddBoundaryExclusion]

def evenStabilityResultDependencySteps : List StepId :=
  [.establishEvenStability, .establishParityDecomposition, .establishLinearProblem,
   .stateLinearSetup, .deriveLinearProblem, .stateParitySetup, .calculateParityDecomposition,
   .establishOddStability, .establishOddMasterReduction, .stateOddMasterSetup,
   .calculateOddMasterEquation, .retainPrintedOddMasterEquations, .stateOddStabilitySetup,
   .calculateOddBoundaryExclusion, .stateEvenStabilitySetup, .calculateEvenBoundaryExclusion]

def staticResultDependencySteps : List StepId :=
  [.establishStaticInterpretation, .establishParityDecomposition, .establishLinearProblem,
   .stateLinearSetup, .deriveLinearProblem, .stateParitySetup, .calculateParityDecomposition,
   .stateStaticSetup, .interpretStaticSector]

def scopeResultDependencySteps : List StepId :=
  [.establishScope, .establishOddStability, .establishOddMasterReduction,
   .establishParityDecomposition, .establishLinearProblem, .stateLinearSetup,
   .deriveLinearProblem, .stateParitySetup, .calculateParityDecomposition,
   .stateOddMasterSetup, .calculateOddMasterEquation, .retainPrintedOddMasterEquations,
   .stateOddStabilitySetup, .calculateOddBoundaryExclusion, .establishEvenStability,
   .stateEvenStabilitySetup, .calculateEvenBoundaryExclusion, .establishStaticInterpretation,
   .stateStaticSetup, .interpretStaticSector, .stateScopeSetup, .assessFirstOrderScope]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .establishLinearProblem, .stateLinearSetup, .deriveLinearProblem,
   .establishParityDecomposition, .stateParitySetup, .calculateParityDecomposition,
   .establishOddMasterReduction, .stateOddMasterSetup, .calculateOddMasterEquation,
   .retainPrintedOddMasterEquations, .establishOddStability, .stateOddStabilitySetup,
   .calculateOddBoundaryExclusion, .establishEvenStability, .stateEvenStabilitySetup,
   .calculateEvenBoundaryExclusion, .establishStaticInterpretation, .stateStaticSetup,
   .interpretStaticSector, .establishScope, .stateScopeSetup, .assessFirstOrderScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .linearSetup, expectedSteps := [.stateLinearSetup] },
   { claim := .linearCalculation, expectedSteps := [.deriveLinearProblem] },
   { claim := .linearResult, expectedSteps := linearResultDependencySteps },
   { claim := .paritySetup, expectedSteps := [.stateParitySetup] },
   { claim := .parityCalculation, expectedSteps := [.calculateParityDecomposition] },
   { claim := .parityResult, expectedSteps := parityResultDependencySteps },
   { claim := .oddMasterSetup, expectedSteps := [.stateOddMasterSetup] },
   { claim := .oddMasterCalculation, expectedSteps := [.calculateOddMasterEquation] },
   { claim := .oddMasterFormula, expectedSteps := oddMasterFormulaDependencySteps },
   { claim := .oddMasterResult, expectedSteps := oddMasterResultDependencySteps },
   { claim := .oddStabilitySetup, expectedSteps := [.stateOddStabilitySetup] },
   { claim := .oddStabilityCalculation, expectedSteps := [.calculateOddBoundaryExclusion] },
   { claim := .oddStabilityResult, expectedSteps := oddStabilityResultDependencySteps },
   { claim := .evenStabilitySetup, expectedSteps := [.stateEvenStabilitySetup] },
   { claim := .evenStabilityCalculation, expectedSteps := [.calculateEvenBoundaryExclusion] },
   { claim := .evenStabilityResult, expectedSteps := evenStabilityResultDependencySteps },
   { claim := .staticSetup, expectedSteps := [.stateStaticSetup] },
   { claim := .staticCalculation, expectedSteps := [.interpretStaticSector] },
   { claim := .staticResult, expectedSteps := staticResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := [.stateScopeSetup] },
   { claim := .scopeCalculation, expectedSteps := [.assessFirstOrderScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .linearSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .linearCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .linearResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .paritySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .parityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .parityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .oddMasterSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .oddMasterCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .oddMasterFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule] },
   { claim := .oddMasterResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule] },
   { claim := .oddStabilitySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .oddStabilityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .oddStabilityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule] },
   { claim := .evenStabilitySetup,
     expectedStatuses := [.logicalRule] },
   { claim := .evenStabilityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .evenStabilityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule] },
   { claim := .staticSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .staticCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .staticResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule] },
   { claim := .scopeSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .scopeCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .scopeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .logicalRule, .interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .linearProblem, expectedRoutes := [] },
   { route := .parityDecomposition, expectedRoutes := [.linearProblem] },
   { route := .oddMasterReduction, expectedRoutes := [.parityDecomposition] },
   { route := .oddModeStability, expectedRoutes := [.oddMasterReduction] },
   { route := .evenModeStability, expectedRoutes := [.parityDecomposition, .oddModeStability] },
   { route := .staticInterpretation, expectedRoutes := [.parityDecomposition] },
   { route := .scopedConclusion, expectedRoutes := [.oddModeStability, .evenModeStability, .staticInterpretation] },
   { route := .completeAssessment, expectedRoutes := [.linearProblem, .parityDecomposition, .oddMasterReduction, .oddModeStability, .evenModeStability, .staticInterpretation, .scopedConclusion] }]

inductive BoundaryId where
  | smallPerturbationNotLinearizedFieldEquation
  | printedMasterEquationNotGrowingModeExclusion
  | homogeneousMasterEquationNotBoundaryStability
  | oddSectorStabilityNotEvenSectorStability
  | linearModeStabilityNotNonlinearStability
  | linearPacketScopeNotNonlinearControl
  | schwarzschildLapseNotTortoiseDerivative
  | tortoiseCoordinateNotOddMasterVariable
  | angularBarrierNotGravitationalPotential
  | positivePotentialNotFrequencyEquation
  | independentWavesNotTwoEndedWormhole
  | twoEndedWormholeNotEqualWaveAmplitudes
  | wormholeExclusionNotUnequalWaveAmplitudes
  | doubleEndedDecayNotThroatMismatch
  | imaginaryGrowthNotThroatMismatch
  | throatMismatchNotInnerDivergence
  | throatMismatchNotImaginaryFrequency
  | threeEvenEquationsNotIndependentConstraint
  | firstIntegralTransportNotZeroConstraint
  | oddBoundaryExclusionNotEvenConstraint
  | evenConstraintNotLaterZerilliPotential
  | absentEvenPotentialNotAbsentEvenSector
  | dynamicEvenConstraintNotStaticFrequency
  | oneSidedSourcesNotTwoEndedStaticAnalysis
  | staticEvenSourcesNotStaticOddSolutions
  | linearParityScopeNotVanishingNonlinearResidual
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .smallPerturbationNotLinearizedFieldEquation =>
      PaperFidelity.Separates
        (HasSelectedSmallPerturbationAt smallPerturbationWithoutLinearizedEquation)
        (SatisfiesLinearizedFieldEquationAt smallPerturbationWithoutLinearizedEquation)
  | .printedMasterEquationNotGrowingModeExclusion =>
      PaperFidelity.Separates
        (realizesPrintedOddMasterEquations masterEquationWithoutBoundaryAnalysis.masterEquation)
        (oddBoundaryMismatchCalculatedAt masterEquationWithoutBoundaryAnalysis)
  | .homogeneousMasterEquationNotBoundaryStability =>
      PaperFidelity.Separates
        (reggeWheelerMasterWithoutBoundaryExclusionReadout.HasHomogeneousMasterEquationAt)
        (reggeWheelerMasterWithoutBoundaryExclusionReadout.HasGrowingModeBoundaryExclusionAt)
  | .oddSectorStabilityNotEvenSectorStability =>
      PaperFidelity.Separates
        (HasNoOddGrowingModesAt oddStableWithEvenGrowingMode)
        (HasNoEvenGrowingModesAt oddStableWithEvenGrowingMode)
  | .linearModeStabilityNotNonlinearStability =>
      PaperFidelity.Separates
        (HasNoGrowingLinearModesAt linearModeStableWithNonlinearDeparture)
        (IsNonlinearlyStableAt linearModeStableWithNonlinearDeparture)
  | .linearPacketScopeNotNonlinearControl =>
      PaperFidelity.Separates
        (reggeWheelerLinearWithoutNonlinearControlReadout.HasRegularLinearPacketsAt)
        (reggeWheelerLinearWithoutNonlinearControlReadout.HasNonlinearStabilityAt)
  | .schwarzschildLapseNotTortoiseDerivative =>
      PaperFidelity.Separates
        schwarzschildExteriorWithFlatTortoise.HasSchwarzschildExteriorMetric
        schwarzschildExteriorWithFlatTortoise.HasPrintedTortoiseCoordinate
  | .tortoiseCoordinateNotOddMasterVariable =>
      PaperFidelity.Separates
        correctTortoiseWithoutMasterAmplitude.HasPrintedTortoiseCoordinate
        correctTortoiseWithoutMasterAmplitude.HasPrintedOddMasterVariable
  | .angularBarrierNotGravitationalPotential =>
      PaperFidelity.Separates
        (HasAngularBarrierWithoutCurvatureCorrection
          angularBarrierWithoutGravitationalCurvatureTerm)
        angularBarrierWithoutGravitationalCurvatureTerm.HasPrintedOddEffectivePotential
  | .positivePotentialNotFrequencyEquation =>
      PaperFidelity.Separates
        positivePotentialWithoutCorrectWaveNumber.HasPrintedOddEffectivePotential
        positivePotentialWithoutCorrectWaveNumber.HasPrintedOddWaveEquation
  | .independentWavesNotTwoEndedWormhole =>
      PaperFidelity.Separates
        singleEndedWormholeWithIndependentWaves.HasUnequalIngoingAndOutgoingWaves
        singleEndedWormholeWithIndependentWaves.HasTwoEndedWormhole
  | .twoEndedWormholeNotEqualWaveAmplitudes =>
      PaperFidelity.Separates
        OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.HasTwoEndedWormhole
        (OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.ingoingAmplitudeValue =
          OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.outgoingAmplitudeValue)
  | .wormholeExclusionNotUnequalWaveAmplitudes =>
      PaperFidelity.Separates
        equalAmplitudeTwoEndedWormhole.HasSourceOddGrowingModeExclusion
        equalAmplitudeTwoEndedWormhole.HasUnequalIngoingAndOutgoingWaves
  | .doubleEndedDecayNotThroatMismatch =>
      PaperFidelity.Separates
        doubleDecayWithoutThroatMismatch.HasDoubleEndedDecay
        doubleDecayWithoutThroatMismatch.HasFailedSmoothThroatContinuation
  | .imaginaryGrowthNotThroatMismatch =>
      PaperFidelity.Separates
        doubleDecayWithoutThroatMismatch.HasImaginaryGrowingFrequency
        doubleDecayWithoutThroatMismatch.HasFailedSmoothThroatContinuation
  | .throatMismatchNotInnerDivergence =>
      PaperFidelity.Separates
        OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.HasFailedSmoothThroatContinuation
        (OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.innerDecayRateValue ≤ 0)
  | .throatMismatchNotImaginaryFrequency =>
      PaperFidelity.Separates
        throatMismatchWithoutImaginaryFrequency.HasFailedSmoothThroatContinuation
        throatMismatchWithoutImaginaryFrequency.HasImaginaryGrowingFrequency
  | .threeEvenEquationsNotIndependentConstraint =>
      PaperFidelity.Separates
        (HasThreeFirstOrderEvenEquations
          threeEvenEquationsWithoutIndependentConstraint)
        threeEvenEquationsWithoutIndependentConstraint.HasIndependentEvenConstraint
  | .firstIntegralTransportNotZeroConstraint =>
      PaperFidelity.Separates
        firstIntegralWithoutZeroConstraintBoundary.HasEquationTwentyNineFirstIntegralTransport
        (firstIntegralWithoutZeroConstraintBoundary.evenConstraintResidualValue = 0)
  | .oddBoundaryExclusionNotEvenConstraint =>
      PaperFidelity.Separates
        OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.HasSourceOddGrowingModeExclusion
        threeEvenEquationsWithoutIndependentConstraint.HasIndependentEvenConstraint
  | .evenConstraintNotLaterZerilliPotential =>
      PaperFidelity.Separates
        OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasIndependentEvenConstraint
        (0 < OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.laterZerilliPotentialCount)
  | .absentEvenPotentialNotAbsentEvenSector =>
      PaperFidelity.Separates
        OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasNoOriginalEvenPotential
        (OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.analyzedEvenModeCount = 0)
  | .dynamicEvenConstraintNotStaticFrequency =>
      PaperFidelity.Separates
        OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasIndependentEvenConstraint
        (OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.staticFrequencyValue =
          OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.dynamicFrequencyValue)
  | .oneSidedSourcesNotTwoEndedStaticAnalysis =>
      PaperFidelity.Separates
        (0 < oneSidedStaticSources.presentRegionSourceCount)
        oneSidedStaticSources.HasSeparateTwoEndedStaticAnalysis
  | .staticEvenSourcesNotStaticOddSolutions =>
      PaperFidelity.Separates
        (0 < staticEvenSourcesWithoutOddSector.staticEvenSolutionCount)
        staticEvenSourcesWithoutOddSector.HasSeparateTwoEndedStaticAnalysis
  | .linearParityScopeNotVanishingNonlinearResidual =>
      PaperFidelity.Separates
        OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasOnlyFirstOrderModeStability
        (OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.nonlinearResidualValue = 0)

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
  | smallPerturbationNotLinearizedFieldEquation =>
      exact selecting_a_small_perturbation_does_not_derive_its_field_equation
  | printedMasterEquationNotGrowingModeExclusion =>
      have witness := a_master_equation_does_not_by_itself_exclude_growing_modes
      exact ⟨witness.1, witness.2.2⟩
  | homogeneousMasterEquationNotBoundaryStability =>
      have witness := regge_wheeler_realizes_shared_master_stability_boundary
      exact ⟨witness.1, witness.2.2.1⟩
  | oddSectorStabilityNotEvenSectorStability =>
      exact odd_sector_stability_does_not_supply_even_sector_stability
  | linearModeStabilityNotNonlinearStability =>
      exact absence_of_growing_linear_modes_does_not_prove_nonlinear_stability
  | linearPacketScopeNotNonlinearControl =>
      have witness := regge_wheeler_realizes_shared_linear_stability_scope_boundary
      exact ⟨witness.2.1, witness.2.2.2.1⟩
  | schwarzschildLapseNotTortoiseDerivative =>
      exact schwarzschild_lapse_does_not_supply_the_printed_tortoise_derivative
  | tortoiseCoordinateNotOddMasterVariable =>
      exact the_correct_tortoise_coordinate_does_not_define_the_odd_master_variable
  | angularBarrierNotGravitationalPotential =>
      exact the_angular_barrier_does_not_include_the_gravitational_curvature_term
  | positivePotentialNotFrequencyEquation =>
      exact a_positive_schwarzschild_potential_does_not_fix_the_frequency_equation
  | independentWavesNotTwoEndedWormhole =>
      exact independent_wave_amplitudes_do_not_supply_two_asymptotic_regions
  | twoEndedWormholeNotEqualWaveAmplitudes =>
      exact a_two_ended_wormhole_does_not_require_equal_ingoing_and_outgoing_waves
  | wormholeExclusionNotUnequalWaveAmplitudes =>
      exact the_wormhole_boundary_argument_does_not_require_unequal_wave_amplitudes
  | doubleEndedDecayNotThroatMismatch =>
      exact decay_at_both_ends_does_not_supply_a_failed_wormhole_continuation
  | imaginaryGrowthNotThroatMismatch =>
      exact imaginary_frequency_growth_does_not_supply_the_throat_matching_argument
  | throatMismatchNotInnerDivergence =>
      exact the_original_failed_continuation_retains_decay_at_the_inner_boundary
  | throatMismatchNotImaginaryFrequency =>
      exact a_throat_mismatch_does_not_identify_an_imaginary_growing_frequency
  | threeEvenEquationsNotIndependentConstraint =>
      exact three_first_order_even_equations_do_not_supply_constraint_twenty_eight
  | firstIntegralTransportNotZeroConstraint =>
      exact constraint_first_integral_transport_does_not_set_the_constraint_to_zero
  | oddBoundaryExclusionNotEvenConstraint =>
      exact odd_wormhole_mode_exclusion_does_not_supply_the_even_constraint
  | evenConstraintNotLaterZerilliPotential =>
      exact the_original_even_constraint_does_not_construct_a_later_zerilli_potential
  | absentEvenPotentialNotAbsentEvenSector =>
      exact absence_of_an_even_potential_does_not_remove_the_even_mode_sector
  | dynamicEvenConstraintNotStaticFrequency =>
      exact a_nonzero_frequency_even_constraint_does_not_apply_to_the_static_frequency
  | oneSidedSourcesNotTwoEndedStaticAnalysis =>
      exact a_static_source_on_one_side_does_not_supply_sources_on_both_wormhole_sides
  | staticEvenSourcesNotStaticOddSolutions =>
      exact static_even_sources_do_not_supply_the_separate_static_odd_solution
  | linearParityScopeNotVanishingNonlinearResidual =>
      exact first_order_two_parity_stability_does_not_cancel_the_nonlinear_residual

theorem fidelity_certificate
    {T : ReggeWheelerTypes}
    (context : SemanticContext T)
    (linearProblem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearProblem)
    (parityDecomposition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityDecomposition)
    (oddMasterReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oddMasterReduction)
    (oddModeStability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oddModeStability)
    (evenModeStability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evenModeStability)
    (staticInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticInterpretation)
    (scopedConclusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedConclusion)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | linearProblem => exact linearProblem
  | parityDecomposition => exact parityDecomposition
  | oddMasterReduction => exact oddMasterReduction
  | oddModeStability => exact oddModeStability
  | evenModeStability => exact evenModeStability
  | staticInterpretation => exact staticInterpretation
  | scopedConclusion => exact scopedConclusion
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.ReggeWheeler1957
