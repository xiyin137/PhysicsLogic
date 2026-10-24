import PhysicsLogic.Papers.Creutz1980.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Creutz1980

Regulated SU(2) integration, heat-bath updates, perturbative scaling, finite Wilson-loop fits, numerical reliability, continuum confinement bridges, phase-transition search, and qualified coexistence evidence remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Creutz1980

open PhysicsLogic.Logic

namespace Fidelity

open MonteCarloGaugeFramework.Countermodels

def gaugeResultDependencySteps : List StepId :=
  [.deriveGaugeResult, .stateLatticeSetup, .supplyGaugeCalculation]

def equilibriumResultDependencySteps : List StepId :=
  [.deriveEquilibriumResult, .deriveGaugeResult, .stateLatticeSetup, .supplyGaugeCalculation,
   .stateHeatBathSetup, .supplyHeatBathCalculation]

def scalingPredictionDependencySteps : List StepId :=
  [.deriveScalingPrediction, .stateScalingSetup, .supplyScalingCalculation]

def confinementResultDependencySteps : List StepId :=
  [.deriveConfinementResult, .deriveReliabilityResult, .deriveEquilibriumResult,
   .deriveGaugeResult, .stateLatticeSetup, .supplyGaugeCalculation, .stateHeatBathSetup,
   .supplyHeatBathCalculation, .stateReliabilitySetup, .supplyReliabilityCalculation,
   .stateLoopSetup, .supplyLoopCalculation, .supplyPotentialBridge, .supplyConfinementBridge]

def reliabilityResultDependencySteps : List StepId :=
  [.deriveReliabilityResult, .deriveEquilibriumResult, .deriveGaugeResult, .stateLatticeSetup,
   .supplyGaugeCalculation, .stateHeatBathSetup, .supplyHeatBathCalculation,
   .stateReliabilitySetup, .supplyReliabilityCalculation]

def coexistenceResultDependencySteps : List StepId :=
  [.deriveCoexistenceResult, .deriveScalingPrediction, .stateScalingSetup,
   .supplyScalingCalculation, .deriveConfinementResult, .deriveReliabilityResult,
   .deriveEquilibriumResult, .deriveGaugeResult, .stateLatticeSetup, .supplyGaugeCalculation,
   .stateHeatBathSetup, .supplyHeatBathCalculation, .stateReliabilitySetup,
   .supplyReliabilityCalculation, .stateLoopSetup, .supplyLoopCalculation,
   .supplyPotentialBridge, .supplyConfinementBridge, .stateComparisonSetup,
   .supplyComparisonCalculation, .supplyEvidenceBridge]

def qualifiedConclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .stateScopeAssessment, .deriveCoexistenceResult,
   .deriveScalingPrediction, .stateScalingSetup, .supplyScalingCalculation,
   .deriveConfinementResult, .deriveReliabilityResult, .deriveEquilibriumResult,
   .deriveGaugeResult, .stateLatticeSetup, .supplyGaugeCalculation, .stateHeatBathSetup,
   .supplyHeatBathCalculation, .stateReliabilitySetup, .supplyReliabilityCalculation,
   .stateLoopSetup, .supplyLoopCalculation, .supplyPotentialBridge, .supplyConfinementBridge,
   .stateComparisonSetup, .supplyComparisonCalculation, .supplyEvidenceBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .latticeSetup, expectedSteps := [.stateLatticeSetup] },
   { claim := .gaugeCalculation, expectedSteps := [.supplyGaugeCalculation] },
   { claim := .gaugeResult, expectedSteps := gaugeResultDependencySteps },
   { claim := .heatBathSetup, expectedSteps := [.stateHeatBathSetup] },
   { claim := .heatBathCalculation, expectedSteps := [.supplyHeatBathCalculation] },
   { claim := .equilibriumResult, expectedSteps := equilibriumResultDependencySteps },
   { claim := .scalingSetup, expectedSteps := [.stateScalingSetup] },
   { claim := .scalingCalculation, expectedSteps := [.supplyScalingCalculation] },
   { claim := .scalingPrediction, expectedSteps := scalingPredictionDependencySteps },
   { claim := .loopSetup, expectedSteps := [.stateLoopSetup] },
   { claim := .loopCalculation, expectedSteps := [.supplyLoopCalculation] },
   { claim := .potentialBridge, expectedSteps := [.supplyPotentialBridge] },
   { claim := .confinementBridge, expectedSteps := [.supplyConfinementBridge] },
   { claim := .confinementResult, expectedSteps := confinementResultDependencySteps },
   { claim := .reliabilitySetup, expectedSteps := [.stateReliabilitySetup] },
   { claim := .reliabilityCalculation, expectedSteps := [.supplyReliabilityCalculation] },
   { claim := .reliabilityResult, expectedSteps := reliabilityResultDependencySteps },
   { claim := .comparisonSetup, expectedSteps := [.stateComparisonSetup] },
   { claim := .comparisonCalculation, expectedSteps := [.supplyComparisonCalculation] },
   { claim := .evidenceBridge, expectedSteps := [.supplyEvidenceBridge] },
   { claim := .coexistenceResult, expectedSteps := coexistenceResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .qualifiedConclusion, expectedSteps := qualifiedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .latticeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .gaugeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .gaugeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .heatBathSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .heatBathCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .equilibriumResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .scalingSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .scalingCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .scalingPrediction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .loopSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .loopCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .potentialBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .confinementBridge,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .confinementResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .importedResult, .interpretiveInference] },
   { claim := .reliabilitySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .reliabilityCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .reliabilityResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .comparisonSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .comparisonCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .evidenceBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .coexistenceResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation, .importedResult] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .qualifiedConclusion,
     expectedStatuses := [.openObligation, .interpretiveInference, .paperDerivation, .physicalPrinciple, .deferredCalculation, .controlledApproximation, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .regulatedGaugeConstruction, expectedRoutes := [] },
   { route := .heatBathEquilibrium, expectedRoutes := [.regulatedGaugeConstruction] },
   { route := .perturbativeScaling, expectedRoutes := [] },
   { route := .numericalReliability, expectedRoutes := [.heatBathEquilibrium] },
   { route := .loopAreaConfinement, expectedRoutes := [.numericalReliability] },
   { route := .coexistenceEvidence, expectedRoutes := [.perturbativeScaling, .loopAreaConfinement] },
   { route := .scope, expectedRoutes := [.coexistenceEvidence] }]

inductive BoundaryId where
  | namedLoopAreaLawNotEquationsThreeTwenty
  | namedLoopFitNotEquationsFourThree
  | heatBathUpdateNotFiniteRunConvergence
  | localBalanceNotOrderedSweepBalance
  | gibbsSamplingNotUpdateIndexCorrelations
  | heatBathSamplingNotDeterministicRetainedStates
  | oneStepRealizationNotFullGibbsHistory
  | heatBathConvergenceNotEquilibriumInterpretation
  | finiteLoopFitNotAsymptoticAreaLaw
  | scalingAgreementNotContinuumConfinement
  | unobservedTransitionNotAbsentTransition
  | coexistenceEvidenceNotCoexistenceProof
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedLoopAreaLawNotEquationsThreeTwenty =>
      PaperFidelity.Separates
        (candidateHasNamedAreaLaw namedAreaLawWithoutPrintedEquations)
        (candidateRetainsEquationsThreeTwentyAndTwentyOne namedAreaLawWithoutPrintedEquations)
  | .namedLoopFitNotEquationsFourThree =>
      PaperFidelity.Separates
        (candidateHasNamedLoopFit namedLoopFitWithoutPrintedEquations)
        (candidateRetainsEquationsFourThreeAndFourFour namedLoopFitWithoutPrintedEquations)
  | .heatBathUpdateNotFiniteRunConvergence =>
      PaperFidelity.Separates
        (equilibriumUpdateRule heatBathWithoutFiniteConvergence)
        (finiteRunConvergence heatBathWithoutFiniteConvergence)
  | .localBalanceNotOrderedSweepBalance =>
      PaperFidelity.Separates
        ((FiniteConditionalRun.firstUpdate (1 / 4)).DetailedBalanceAt (FiniteConditionalRun.target (1 / 4)) ∧
          (FiniteConditionalRun.secondUpdate (1 / 4)).DetailedBalanceAt (FiniteConditionalRun.target (1 / 4)) ∧
          (FiniteConditionalRun.sweep (1 / 4)).NonvacuousFiniteStationaryUpdateAt
            (FiniteConditionalRun.target (1 / 4)))
        ((FiniteConditionalRun.sweep (1 / 4)).DetailedBalanceAt (FiniteConditionalRun.target (1 / 4)))
  | .gibbsSamplingNotUpdateIndexCorrelations =>
      PaperFidelity.Separates
        (FiniteConditionalRun.EquilibratingGibbsComparison (1 / 4))
        ((FiniteConditionalRun.sweep (1 / 4)).laggedProductMean (FiniteConditionalRun.target (1 / 4))
            FiniteConditionalRun.lastSpin FiniteConditionalRun.lastSpin =
          (FiniteConditionalRun.independentReplacement (1 / 4)).laggedProductMean
            (FiniteConditionalRun.target (1 / 4)) FiniteConditionalRun.lastSpin FiniteConditionalRun.lastSpin)
  | .heatBathSamplingNotDeterministicRetainedStates =>
      PaperFidelity.Separates
        (FiniteConditionalRun.EquilibratingGibbsComparison (1 / 4) ∧
          (FiniteConditionalRun.sweep (1 / 4)).NonvacuousDistributionEvolutionWithRetainedBranchingAt
            (FiniteConditionalRun.target (1 / 4)) (true, true) ∧
          (FiniteConditionalRun.sweep (1 / 4)).DeterministicOneStepRealizationAt (FiniteConditionalRun.target (1 / 4)))
        ((FiniteConditionalRun.sweep (1 / 4)).retainedStepDynamics.ForwardDeterministic)
  | .oneStepRealizationNotFullGibbsHistory =>
      PaperFidelity.Separates
        (FiniteConditionalRun.EquilibratingGibbsComparison (1 / 4) ∧
          (FiniteConditionalRun.sweep (1 / 4)).DeterministicOneStepRealizationAt (FiniteConditionalRun.target (1 / 4)))
        ((FiniteConditionalRun.sweep (1 / 4)).twoCoordinateObservedJoint (FiniteConditionalRun.target (1 / 4)) 2 =
          ((FiniteConditionalRun.sweep (1 / 4)).followedBy (FiniteConditionalRun.sweep (1 / 4))).stepJointLaw
            (FiniteConditionalRun.target (1 / 4)))
  | .heatBathConvergenceNotEquilibriumInterpretation =>
      PaperFidelity.Separates
        (equilibriumUpdateRule heatBathWithoutFiniteConvergence ∧
          asymptoticHeatBathConvergence heatBathWithoutFiniteConvergence ∧
          PhysicsLogic.Framework.FiniteTransitionKernel.NormalizedWeightsAt
            heatBathWithoutFiniteConvergence.representedEquilibriumWeight)
        (simulatesPhysicalEquilibrium heatBathWithoutFiniteConvergence)
  | .finiteLoopFitNotAsymptoticAreaLaw =>
      PaperFidelity.Separates
        (fittedSelectedLoop fittedLoopWithoutAsymptoticAreaLaw)
        (asymptoticAreaLawEstablished fittedLoopWithoutAsymptoticAreaLaw)
  | .scalingAgreementNotContinuumConfinement =>
      PaperFidelity.Separates
        (perturbativeScalingAgreement scalingAgreementWithoutContinuumConfinement)
        (continuumConfinement scalingAgreementWithoutContinuumConfinement)
  | .unobservedTransitionNotAbsentTransition =>
      PaperFidelity.Separates
        (noTransitionObserved unresolvedTransitionSearch)
        (¬transitionExists unresolvedTransitionSearch)
  | .coexistenceEvidenceNotCoexistenceProof =>
      PaperFidelity.Separates
        (evidenceSupportsCoexistence finiteCutoffEvidenceWithoutCoexistenceProof)
        (confinementAndAsymptoticFreedomCoexist finiteCutoffEvidenceWithoutCoexistenceProof)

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
  | namedLoopAreaLawNotEquationsThreeTwenty =>
      exact named_loop_area_law_does_not_supply_equations_three_twenty_and_three_twenty_one
  | namedLoopFitNotEquationsFourThree =>
      exact named_loop_fit_does_not_supply_equations_four_three_and_four_four
  | heatBathUpdateNotFiniteRunConvergence =>
      exact equilibrium_update_rule_does_not_establish_finite_run_convergence
  | localBalanceNotOrderedSweepBalance =>
      exact FiniteConditionalRun.detailed_balance_of_each_local_update_does_not_make_the_ordered_sweep_reversible
  | gibbsSamplingNotUpdateIndexCorrelations =>
      exact FiniteConditionalRun.identical_gibbs_marginals_do_not_determine_update_index_correlations
  | heatBathSamplingNotDeterministicRetainedStates =>
      exact FiniteConditionalRun.heat_bath_branching_has_a_deterministic_larger_state_realization _ (by norm_num)
  | oneStepRealizationNotFullGibbsHistory =>
      exact FiniteConditionalRun.one_step_realization_does_not_supply_the_next_gibbs_joint_law
  | heatBathConvergenceNotEquilibriumInterpretation =>
      have witness :=
        heat_bath_setup_and_convergence_do_not_supply_equilibrium_interpretation
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | finiteLoopFitNotAsymptoticAreaLaw =>
      exact loop_fit_does_not_by_itself_establish_asymptotic_area_law
  | scalingAgreementNotContinuumConfinement =>
      exact perturbative_scaling_agreement_does_not_prove_continuum_confinement
  | unobservedTransitionNotAbsentTransition =>
      have witness := absence_of_observed_transition_does_not_prove_no_transition
      exact ⟨witness.1, fun impossible => impossible witness.2⟩
  | coexistenceEvidenceNotCoexistenceProof =>
      exact evidence_for_coexistence_is_not_a_proof_of_coexistence

theorem fidelity_certificate
    {T : CreutzTypes}
    (context : SemanticContext T)
    (regulatedGaugeConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regulatedGaugeConstruction)
    (heatBathEquilibrium : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heatBathEquilibrium)
    (perturbativeScaling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeScaling)
    (numericalReliability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalReliability)
    (loopAreaConfinement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .loopAreaConfinement)
    (coexistenceEvidence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coexistenceEvidence)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | regulatedGaugeConstruction => exact regulatedGaugeConstruction
  | heatBathEquilibrium => exact heatBathEquilibrium
  | perturbativeScaling => exact perturbativeScaling
  | numericalReliability => exact numericalReliability
  | loopAreaConfinement => exact loopAreaConfinement
  | coexistenceEvidence => exact coexistenceEvidence
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Creutz1980
