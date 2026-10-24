import PhysicsLogic.Papers.BognerFurnstahlPerry2007.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for BognerFurnstahlPerry2007

Continuous unitary nuclear SRG flow, off-diagonal suppression, selected two-body observable preservation, numerical convergence evidence, and omitted induced many-body physics remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BognerFurnstahlPerry2007

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels
open PaperFramework.DependencyCountermodels
open FiniteNuclearSrgOperatorReadout
open FiniteWeinbergBornReadout

def problemResultDependencySteps : List StepId :=
  [.deriveProblemResult, .stateProblemSetup, .assessNuclearProblem]

def flowResultDependencySteps : List StepId :=
  [.deriveFlowResult, .deriveProblemResult, .stateProblemSetup, .assessNuclearProblem,
   .stateFlowSetup, .calculateUnitaryFlow]

def suppressionResultDependencySteps : List StepId :=
  [.deriveSuppressionResult, .deriveFlowResult, .deriveProblemResult,
   .stateProblemSetup, .assessNuclearProblem, .stateFlowSetup, .calculateUnitaryFlow,
   .stateSuppressionSetup, .calculateMomentumSuppression]

def suppressionFormulaDependencySteps : List StepId :=
  [.retainMomentumSuppressionFormula, .deriveSuppressionResult, .deriveFlowResult,
   .deriveProblemResult, .stateProblemSetup, .assessNuclearProblem, .stateFlowSetup,
   .calculateUnitaryFlow, .stateSuppressionSetup, .calculateMomentumSuppression]

def observableResultDependencySteps : List StepId :=
  [.deriveObservableResult, .deriveFlowResult, .deriveProblemResult, .stateProblemSetup,
   .assessNuclearProblem, .stateFlowSetup, .calculateUnitaryFlow, .stateObservableSetup,
   .calculateObservablePreservation]

def convergenceResultDependencySteps : List StepId :=
  [.deriveConvergenceResult, .deriveFlowResult, .deriveProblemResult,
   .stateProblemSetup, .assessNuclearProblem, .stateFlowSetup, .calculateUnitaryFlow,
   .stateConvergenceSetup, .calculateConvergenceEvidence]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .deriveFlowResult, .deriveProblemResult, .stateProblemSetup,
   .assessNuclearProblem, .stateFlowSetup, .calculateUnitaryFlow, .stateScopeSetup,
   .assessThreeBodyScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveProblemResult, .stateProblemSetup,
   .assessNuclearProblem, .deriveFlowResult, .stateFlowSetup, .calculateUnitaryFlow,
   .deriveSuppressionResult, .stateSuppressionSetup, .calculateMomentumSuppression,
   .deriveObservableResult, .stateObservableSetup, .calculateObservablePreservation,
   .deriveConvergenceResult, .stateConvergenceSetup, .calculateConvergenceEvidence,
   .deriveScopeResult, .stateScopeSetup, .assessThreeBodyScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .problemSetup, expectedSteps := [.stateProblemSetup] },
   { claim := .problemAssessment, expectedSteps := [.assessNuclearProblem] },
   { claim := .problemResult, expectedSteps := problemResultDependencySteps },
   { claim := .flowSetup, expectedSteps := [.stateFlowSetup] },
   { claim := .flowCalculation, expectedSteps := [.calculateUnitaryFlow] },
   { claim := .flowResult, expectedSteps := flowResultDependencySteps },
   { claim := .suppressionSetup, expectedSteps := [.stateSuppressionSetup] },
   { claim := .suppressionCalculation, expectedSteps := [.calculateMomentumSuppression] },
   { claim := .suppressionResult, expectedSteps := suppressionResultDependencySteps },
   { claim := .suppressionFormula, expectedSteps := suppressionFormulaDependencySteps },
   { claim := .observableSetup, expectedSteps := [.stateObservableSetup] },
   { claim := .observableCalculation, expectedSteps := [.calculateObservablePreservation] },
   { claim := .observableResult, expectedSteps := observableResultDependencySteps },
   { claim := .convergenceSetup, expectedSteps := [.stateConvergenceSetup] },
   { claim := .convergenceCalculation, expectedSteps := [.calculateConvergenceEvidence] },
   { claim := .convergenceResult, expectedSteps := convergenceResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := [.stateScopeSetup] },
   { claim := .scopeAssessment, expectedSteps := [.assessThreeBodyScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .problemSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .problemAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .problemResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .flowSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .flowCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .flowResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .suppressionSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .suppressionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .suppressionResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .suppressionFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .observableSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .observableCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .observableResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule, .controlledApproximation] },
   { claim := .convergenceSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .convergenceCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .convergenceResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .logicalRule, .controlledApproximation] },
   { claim := .scopeSetup,
     expectedStatuses := [.logicalRule] },
   { claim := .scopeAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .scopeResult,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .logicalRule] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .nuclearProblem, expectedRoutes := [] },
   { route := .continuousUnitaryFlow, expectedRoutes := [.nuclearProblem] },
   { route := .momentumSuppression, expectedRoutes := [.continuousUnitaryFlow] },
   { route := .observablePreservation, expectedRoutes := [.continuousUnitaryFlow] },
   { route := .convergenceEvidence, expectedRoutes := [.continuousUnitaryFlow] },
   { route := .threeBodyScope, expectedRoutes := [.continuousUnitaryFlow] },
   { route := .completeAssessment, expectedRoutes := [.nuclearProblem, .continuousUnitaryFlow, .momentumSuppression, .observablePreservation, .convergenceEvidence, .threeBodyScope] }]

inductive BoundaryId where
  | namedMomentumSuppressionNotEquationSix
  | selectedUnitaryParameterNotContinuity
  | antiHermitianGeneratorNotSelectedKineticCommutator
  | kineticGeneratorNotDoubleCommutatorEvolution
  | inverseSquareScaleNotFourthRootResolution
  | nonunitaryCongruenceNotSpectrumPreserving
  | negativeWeinbergEigenvalueNotBornConvergence
  | reducedWeinbergEigenvalueNotPerturbativeThreshold
  | unitMagnitudeWeinbergModeNotConvergent
  | finiteBornTruncationNotInfiniteConvergence
  | positiveEnergyNotSourceWeinbergDomain
  | freeResolventPotentialOrderNotInterchangeable
  | zeroVectorEquationNotWeinbergEigenmode
  | twoBodyPreservationNotMomentumSuppression
  | convergenceEvidenceNotMomentumSuppression
  | tritonScopeNotConvergenceEvidence
  | twoBodyPreservationNotThreeBodyControl
  | suppressionNotExactDiagonalization
  | finiteBasisConvergenceNotCompleteManyBody
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedMomentumSuppressionNotEquationSix =>
      PaperFidelity.Separates
        (namedMomentumSuppressionRelationsDeclared dependencyBoundaryReadout)
        (equationSixSourceFormulasRetained dependencyBoundaryReadout)
  | .selectedUnitaryParameterNotContinuity =>
      PaperFidelity.Separates
        (unitaryFlowWithSelectedParameterDeclared dependencyBoundaryReadout)
        (continuousParameterDependenceDeclared dependencyBoundaryReadout)
  | .antiHermitianGeneratorNotSelectedKineticCommutator =>
      PaperFidelity.Separates
        (antiHermitianButWrongGeneratorReadout.SourceUnitarySimilarityAt /\
          antiHermitianButWrongGeneratorReadout.SourceAntiHermitianGeneratorAt)
        antiHermitianButWrongGeneratorReadout.SourceKineticEnergyGeneratorAt
  | .kineticGeneratorNotDoubleCommutatorEvolution =>
      PaperFidelity.Separates
        correctGeneratorWithoutDoubleCommutatorReadout.SourceKineticEnergyGeneratorAt
        correctGeneratorWithoutDoubleCommutatorReadout.SourceDoubleCommutatorFlowAt
  | .inverseSquareScaleNotFourthRootResolution =>
      PaperFidelity.Separates
        (0 < incorrectlySquaredResolutionReadout.flowParameter /\
          0 < incorrectlySquaredResolutionReadout.resolutionLambda /\
            incorrectlySquaredResolutionReadout.resolutionLambda ^ 2 *
                incorrectlySquaredResolutionReadout.flowParameter = 1)
        incorrectlySquaredResolutionReadout.SourceFourthRootResolutionAt
  | .nonunitaryCongruenceNotSpectrumPreserving =>
      PaperFidelity.Separates
        (nonunitaryHamiltonianCongruenceReadout.flowingHamiltonian =
          nonunitaryHamiltonianCongruenceReadout.unitaryTransformation *
            nonunitaryHamiltonianCongruenceReadout.initialHamiltonian *
              nonunitaryHamiltonianCongruenceReadout.unitaryTransformation.transpose)
        (finiteNuclearDeterminant
            nonunitaryHamiltonianCongruenceReadout.initialHamiltonian =
          finiteNuclearDeterminant
            nonunitaryHamiltonianCongruenceReadout.flowingHamiltonian)
  | .negativeWeinbergEigenvalueNotBornConvergence =>
      PaperFidelity.Separates
        ((repulsiveSourceEigenmode 2).SourceWeinbergEigenmodeAt /\
          (repulsiveSourceEigenmode 2).selectedEigenvalue < 0)
        (repulsiveSourceEigenmode 2).BornSeriesConvergesAt
  | .reducedWeinbergEigenvalueNotPerturbativeThreshold =>
      PaperFidelity.Separates
        ((repulsiveSourceEigenmode (3 / 2)).SourceWeinbergEigenmodeAt /\
          |(repulsiveSourceEigenmode (3 / 2)).selectedEigenvalue| <
            |(repulsiveSourceEigenmode 2).selectedEigenvalue|)
        (repulsiveSourceEigenmode (3 / 2)).BornSeriesConvergesAt
  | .unitMagnitudeWeinbergModeNotConvergent =>
      PaperFidelity.Separates
        ((repulsiveSourceEigenmode 1).SourceWeinbergEigenmodeAt /\
          |(repulsiveSourceEigenmode 1).selectedEigenvalue| = 1)
        (repulsiveSourceEigenmode 1).BornSeriesConvergesAt
  | .finiteBornTruncationNotInfiniteConvergence =>
      PaperFidelity.Separates
        ((repulsiveSourceEigenmode 2).bornPartialSum 3 = -5)
        (repulsiveSourceEigenmode 2).BornSeriesConvergesAt
  | .positiveEnergyNotSourceWeinbergDomain =>
      PaperFidelity.Separates
        positiveEnergyOutsideSourceDomain.BornSeriesConvergesAt
        positiveEnergyOutsideSourceDomain.SourceWeinbergEigenmodeAt
  | .freeResolventPotentialOrderNotInterchangeable =>
      PaperFidelity.Separates
        (noncommutingWeinbergOperatorReadout.sourceWeinbergKernel =
          noncommutingWeinbergOperatorReadout.freeResolvent *
            noncommutingWeinbergOperatorReadout.potential)
        (noncommutingWeinbergOperatorReadout.sourceWeinbergKernel =
          noncommutingWeinbergOperatorReadout.potential *
            noncommutingWeinbergOperatorReadout.freeResolvent)
  | .zeroVectorEquationNotWeinbergEigenmode =>
      PaperFidelity.Separates
        (zeroWeinbergEigenvectorReadout.sourceWeinbergKernel.mulVec
            zeroWeinbergEigenvectorReadout.selectedEigenvector =
          fun component =>
            zeroWeinbergEigenvectorReadout.selectedEigenvalue *
              zeroWeinbergEigenvectorReadout.selectedEigenvector component)
        zeroWeinbergEigenvectorReadout.SourceWeinbergEigenmodeAt
  | .twoBodyPreservationNotMomentumSuppression =>
      PaperFidelity.Separates
        (twoBodyContentPreservedUnder dependencyBoundaryReadout)
        (farOffDiagonalSuppressedUnder dependencyBoundaryReadout)
  | .convergenceEvidenceNotMomentumSuppression =>
      PaperFidelity.Separates
        (fixedBasisConvergenceEstablished dependencyBoundaryReadout)
        (farOffDiagonalSuppressedUnder dependencyBoundaryReadout)
  | .tritonScopeNotConvergenceEvidence =>
      PaperFidelity.Separates
        (twoBodyOnlyTritonEnergyRunsUnder tritonRunningWithoutConvergence)
        (fixedBasisConvergenceEstablished tritonRunningWithoutConvergence)
  | .twoBodyPreservationNotThreeBodyControl =>
      PaperFidelity.Separates
        (twoBodyPreservationWithoutInducedThreeBodyControl.HasUnitaryTwoBodyPreservation)
        (twoBodyPreservationWithoutInducedThreeBodyControl.HasInducedThreeBodyPreservation)
  | .suppressionNotExactDiagonalization =>
      PaperFidelity.Separates
        (suppressedOffDiagonalWithoutExactDecoupling.HasOffDiagonalSuppression)
        (suppressedOffDiagonalWithoutExactDecoupling.HasExactBandDiagonalization)
  | .finiteBasisConvergenceNotCompleteManyBody =>
      PaperFidelity.Separates
        (finiteBasisConvergenceWithOmittedContribution.HasTestedBasisConvergence)
        (finiteBasisConvergenceWithOmittedContribution.HasCompleteManyBodyConvergence)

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
  | namedMomentumSuppressionNotEquationSix =>
      exact named_momentum_suppression_does_not_supply_equation_six_formulas
  | selectedUnitaryParameterNotContinuity =>
      exact unitary_flow_with_selected_parameter_does_not_supply_parameter_continuity
  | antiHermitianGeneratorNotSelectedKineticCommutator =>
      obtain ⟨unitary, antiHermitian, wrongGenerator⟩ :=
        antihermitian_generator_does_not_supply_selected_kinetic_commutator
      exact ⟨⟨unitary, antiHermitian⟩, wrongGenerator⟩
  | kineticGeneratorNotDoubleCommutatorEvolution =>
      exact kinetic_generator_does_not_supply_double_commutator_evolution
  | inverseSquareScaleNotFourthRootResolution =>
      refine ⟨?_, ?_⟩
      · norm_num [incorrectlySquaredResolutionReadout,
          physicalSourceOperatorReadout]
      · exact source_resolution_uses_inverse_fourth_not_inverse_square_root.2.2.2
  | nonunitaryCongruenceNotSpectrumPreserving =>
      obtain ⟨congruence, initial, evolved, _⟩ :=
        nonunitary_hamiltonian_congruence_does_not_preserve_spectrum
      refine ⟨congruence, ?_⟩
      intro preserved
      rw [initial, evolved] at preserved
      norm_num at preserved
  | negativeWeinbergEigenvalueNotBornConvergence =>
      obtain ⟨eigenmode, negative, divergent⟩ :=
        negative_repulsive_eigenvalue_alone_does_not_imply_perturbativeness
      exact ⟨⟨eigenmode, negative⟩, divergent⟩
  | reducedWeinbergEigenvalueNotPerturbativeThreshold =>
      obtain ⟨eigenmode, reduced, divergent⟩ :=
        reduced_repulsive_eigenvalue_need_not_cross_perturbative_threshold
      exact ⟨⟨eigenmode, reduced⟩, divergent⟩
  | unitMagnitudeWeinbergModeNotConvergent =>
      obtain ⟨eigenmode, magnitude, _, divergent⟩ :=
        source_weinberg_threshold_is_strict_at_unit_magnitude
      exact ⟨⟨eigenmode, magnitude⟩, divergent⟩
  | finiteBornTruncationNotInfiniteConvergence =>
      exact finite_born_partial_sum_does_not_establish_infinite_convergence
  | positiveEnergyNotSourceWeinbergDomain =>
      exact convergent_eigenvalue_does_not_supply_nonpositive_source_energy
  | freeResolventPotentialOrderNotInterchangeable =>
      refine ⟨rfl, ?_⟩
      intro reversed
      exact free_resolvent_and_nuclear_potential_do_not_commute reversed
  | zeroVectorEquationNotWeinbergEigenmode =>
      exact zero_eigenvector_satisfies_equation_without_defining_eigenmode
  | twoBodyPreservationNotMomentumSuppression =>
      exact unitary_two_body_preservation_does_not_require_momentum_suppression
  | convergenceEvidenceNotMomentumSuppression =>
      exact convergence_evidence_does_not_require_momentum_suppression
  | tritonScopeNotConvergenceEvidence =>
      exact omitted_three_body_scope_does_not_require_convergence_evidence
  | twoBodyPreservationNotThreeBodyControl =>
      exact two_body_unitarity_does_not_control_omitted_induced_three_body_content
  | suppressionNotExactDiagonalization =>
      exact off_diagonal_suppression_does_not_imply_exact_band_diagonalization
  | finiteBasisConvergenceNotCompleteManyBody =>
      exact tested_basis_convergence_does_not_control_the_full_many_body_space

theorem fidelity_certificate
    {T : BognerFurnstahlPerryTypes}
    (context : SemanticContext T)
    (nuclearProblem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearProblem)
    (continuousUnitaryFlow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuousUnitaryFlow)
    (momentumSuppression : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumSuppression)
    (observablePreservation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observablePreservation)
    (convergenceEvidence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .convergenceEvidence)
    (threeBodyScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeBodyScope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | nuclearProblem => exact nuclearProblem
  | continuousUnitaryFlow => exact continuousUnitaryFlow
  | momentumSuppression => exact momentumSuppression
  | observablePreservation => exact observablePreservation
  | convergenceEvidence => exact convergenceEvidence
  | threeBodyScope => exact threeBodyScope
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.BognerFurnstahlPerry2007
