import PhysicsLogic.Papers.EvansCohenMorriss1993.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for EvansCohenMorriss1993

All original source claims preserve natural-measure conjecture and printed equation (1), fixed-shear reversal rather than ordinary reversal, stress-window equation (8), thermostatted entropy interpretation, indirect simulation support, and finite-time versus asymptotic second-law scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansCohenMorriss1993

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def measureResultDependencySteps : List StepId :=
  [.establishSegmentMeasure, .stateMeasureSetup, .proposeSegmentMeasure]

def reversalResultDependencySteps : List StepId :=
  [.establishReversalPair, .establishSegmentMeasure, .stateMeasureSetup,
   .proposeSegmentMeasure, .stateReversalSetup, .calculateReversalPair]

def ratioResultDependencySteps : List StepId :=
  [.establishProbabilityRatio, .establishReversalPair, .establishSegmentMeasure,
   .stateMeasureSetup, .proposeSegmentMeasure, .stateReversalSetup, .calculateReversalPair,
   .stateRatioSetup, .calculateProbabilityRatio]

def simulationResultDependencySteps : List StepId :=
  [.establishNumericalAssessment, .establishProbabilityRatio, .establishReversalPair,
   .establishSegmentMeasure, .stateMeasureSetup, .proposeSegmentMeasure, .stateReversalSetup,
   .calculateReversalPair, .stateRatioSetup, .calculateProbabilityRatio,
   .stateSimulationSetup, .calculateSimulationSlope, .stateIndirectSupportBridge]

def secondLawResultDependencySteps : List StepId :=
  [.establishSecondLawAssessment, .establishProbabilityRatio, .establishReversalPair,
   .establishSegmentMeasure, .stateMeasureSetup, .proposeSegmentMeasure, .stateReversalSetup,
   .calculateReversalPair, .stateRatioSetup, .calculateProbabilityRatio,
   .establishNumericalAssessment, .stateSimulationSetup, .calculateSimulationSlope,
   .stateIndirectSupportBridge, .stateSecondLawSetup, .interpretEntropyProduction,
   .stateSecondLawBridge]

def scopeSetupDependencySteps : List StepId :=
  [.stateScopeSetup, .establishSegmentMeasure, .stateMeasureSetup, .proposeSegmentMeasure,
   .establishNumericalAssessment, .establishProbabilityRatio, .establishReversalPair,
   .stateReversalSetup, .calculateReversalPair, .stateRatioSetup, .calculateProbabilityRatio,
   .stateSimulationSetup, .calculateSimulationSlope, .stateIndirectSupportBridge,
   .establishSecondLawAssessment, .stateSecondLawSetup, .interpretEntropyProduction,
   .stateSecondLawBridge]

def scopeResultDependencySteps : List StepId :=
  [.establishScopeAssessment, .stateScopeSetup, .establishSegmentMeasure, .stateMeasureSetup,
   .proposeSegmentMeasure, .establishNumericalAssessment, .establishProbabilityRatio,
   .establishReversalPair, .stateReversalSetup, .calculateReversalPair, .stateRatioSetup,
   .calculateProbabilityRatio, .stateSimulationSetup, .calculateSimulationSlope,
   .stateIndirectSupportBridge, .establishSecondLawAssessment, .stateSecondLawSetup,
   .interpretEntropyProduction, .stateSecondLawBridge, .calculateScope]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .establishSegmentMeasure, .stateMeasureSetup,
   .proposeSegmentMeasure, .establishReversalPair, .stateReversalSetup,
   .calculateReversalPair, .establishProbabilityRatio, .stateRatioSetup,
   .calculateProbabilityRatio, .establishNumericalAssessment, .stateSimulationSetup,
   .calculateSimulationSlope, .stateIndirectSupportBridge, .establishSecondLawAssessment,
   .stateSecondLawSetup, .interpretEntropyProduction, .stateSecondLawBridge,
   .establishScopeAssessment, .stateScopeSetup, .calculateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .measureSetup, expectedSteps := [.stateMeasureSetup] },
   { claim := .measureProposal, expectedSteps := [.proposeSegmentMeasure] },
   { claim := .measureResult, expectedSteps := measureResultDependencySteps },
   { claim := .reversalSetup, expectedSteps := [.stateReversalSetup] },
   { claim := .reversalCalculation, expectedSteps := [.calculateReversalPair] },
   { claim := .reversalResult, expectedSteps := reversalResultDependencySteps },
   { claim := .ratioSetup, expectedSteps := [.stateRatioSetup] },
   { claim := .ratioCalculation, expectedSteps := [.calculateProbabilityRatio] },
   { claim := .ratioResult, expectedSteps := ratioResultDependencySteps },
   { claim := .simulationSetup, expectedSteps := [.stateSimulationSetup] },
   { claim := .simulationCalculation, expectedSteps := [.calculateSimulationSlope] },
   { claim := .simulationBridge, expectedSteps := [.stateIndirectSupportBridge] },
   { claim := .simulationResult, expectedSteps := simulationResultDependencySteps },
   { claim := .secondLawSetup, expectedSteps := [.stateSecondLawSetup] },
   { claim := .entropyInterpretation, expectedSteps := [.interpretEntropyProduction] },
   { claim := .secondLawBridge, expectedSteps := [.stateSecondLawBridge] },
   { claim := .secondLawResult, expectedSteps := secondLawResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := scopeSetupDependencySteps },
   { claim := .scopeCalculation, expectedSteps := [.calculateScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .measureSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .measureProposal,
     expectedStatuses := [.conjecture] },
   { claim := .measureResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture] },
   { claim := .reversalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .reversalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .reversalResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .conjecture] },
   { claim := .ratioSetup,
     expectedStatuses := [.conjecture] },
   { claim := .ratioCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .ratioResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .conjecture] },
   { claim := .simulationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .simulationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .simulationBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .simulationResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .logicalRule, .physicalPrinciple, .conjecture, .deferredCalculation] },
   { claim := .secondLawSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .entropyInterpretation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .secondLawBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .secondLawResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .logicalRule, .physicalPrinciple, .conjecture, .deferredCalculation, .controlledApproximation] },
   { claim := .scopeSetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture, .interpretiveInference, .paperDerivation, .deferredCalculation, .controlledApproximation] },
   { claim := .scopeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .scopeResult,
     expectedStatuses := [.authorExpectation, .logicalRule, .physicalPrinciple, .conjecture, .interpretiveInference, .paperDerivation, .deferredCalculation, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .conjecture, .paperDerivation, .interpretiveInference, .deferredCalculation, .controlledApproximation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .segmentMeasure, expectedRoutes := [] },
   { route := .reversalPair, expectedRoutes := [.segmentMeasure] },
   { route := .probabilityRatio, expectedRoutes := [.reversalPair] },
   { route := .numericalAssessment, expectedRoutes := [.probabilityRatio] },
   { route := .secondLawAssessment, expectedRoutes := [.probabilityRatio, .numericalAssessment] },
   { route := .scopeAssessment, expectedRoutes := [.segmentMeasure, .numericalAssessment, .secondLawAssessment] },
   { route := .completeAssessment, expectedRoutes := [.segmentMeasure, .reversalPair, .probabilityRatio, .numericalAssessment, .secondLawAssessment, .scopeAssessment] }]

inductive BoundaryId where
  | namedSegmentMeasureNotPrintedEquationOne
  | namedProbabilityRatioNotPrintedEquationEight
  | pairedWeightsNotPrintedStarredAverage
  | controlledSpreadNotExactCentralExponential
  | proposedSegmentMeasureNotFixedShearReversalPair
  | ordinaryTimeReverseNotFixedShearStressReverse
  | oppositeStressNotThermostatEntropyRelation
  | negativeFiniteFluctuationNotPathwiseSecondLaw
  | ensembleSecondLawNotPathwiseSecondLaw
  | fittedSlopeNotDirectNaturalMeasureEvidence
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSegmentMeasureNotPrintedEquationOne =>
      PaperFidelity.Separates
        (FiniteSegmentMeasureFormulaReadout.Countermodels.NamedNaturalSegmentMeasureAt FiniteSegmentMeasureFormulaReadout.Countermodels.wrongNamedNaturalSegmentMeasure)
        (FiniteSegmentMeasureFormulaReadout.Countermodels.wrongNamedNaturalSegmentMeasure.SourceFormulaAt)
  | .namedProbabilityRatioNotPrintedEquationEight =>
      PaperFidelity.Separates
        (StressWindowRatioFormulaReadout.Countermodels.NamedFiniteTimeProbabilityRatioAt StressWindowRatioFormulaReadout.Countermodels.wrongNamedFiniteTimeProbabilityRatio)
        (StressWindowRatioFormulaReadout.Countermodels.wrongNamedFiniteTimeProbabilityRatio.SourceFormulaAt)
  | .pairedWeightsNotPrintedStarredAverage =>
      PaperFidelity.Separates
        StressWindowWeights.Countermodels.unequalContractionWeights.NonvacuousStressWindowAggregationAt
        StressWindowWeights.Countermodels.unequalContractionWeights.PrintedStarredAggregationClaimAt
  | .controlledSpreadNotExactCentralExponential =>
      PaperFidelity.Separates
        (StressWindowWeights.Countermodels.unequalContractionWeights.model.NonvacuousLogarithmicEstimateAt
            StressWindowWeights.Countermodels.unequalContractionWeights.selectedEvent (Real.log 4) (Real.log 2) ∧
          (StressWindowWeights.Countermodels.unequalContractionWeights.model.logRatioApproximationContext
            (Real.log 4)).ControlledApproximation false true ()
              (fun event => event = StressWindowWeights.Countermodels.unequalContractionWeights.selectedEvent) (Real.log 2))
        (StressWindowWeights.Countermodels.unequalContractionWeights.model.ratio
          StressWindowWeights.Countermodels.unequalContractionWeights.selectedEvent = Real.exp (Real.log 4))
  | .proposedSegmentMeasureNotFixedShearReversalPair =>
      PaperFidelity.Separates
        (normalizedOneSegmentMeasure.SourceFormulaAt)
        FixedShearOppositeStressCandidateExists
  | .ordinaryTimeReverseNotFixedShearStressReverse =>
      PaperFidelity.Separates
        (realizesOrdinaryTimeReverse finiteFixedShearReversalModel)
        (realizesFixedShearOppositeStressPartner finiteFixedShearReversalModel finiteFixedShearReversalModel.ordinaryReversedShearRate finiteFixedShearReversalModel.ordinaryReversedStress)
  | .oppositeStressNotThermostatEntropyRelation =>
      PaperFidelity.Separates
        (realizesOppositeStressPair oppositeStressWithoutEntropyRelation)
        (realizesThermostatEntropyRelation oppositeStressWithoutEntropyRelation)
  | .negativeFiniteFluctuationNotPathwiseSecondLaw =>
      PaperFidelity.Separates
        (finiteProductionFluctuationModel.ContainsNegativeFluctuation ())
        (finiteProductionFluctuationModel.PathwiseSecondLaw ())
  | .ensembleSecondLawNotPathwiseSecondLaw =>
      PaperFidelity.Separates
        (finiteProductionFluctuationModel.EnsembleSecondLaw ())
        (finiteProductionFluctuationModel.PathwiseSecondLaw ())
  | .fittedSlopeNotDirectNaturalMeasureEvidence =>
      PaperFidelity.Separates
        (realizesFittedSlopeAgreement indirectSlopeAgreementModel)
        (directlyEstablishesProposedMeasure indirectSlopeAgreementModel)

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
  | namedSegmentMeasureNotPrintedEquationOne =>
      exact FiniteSegmentMeasureFormulaReadout.Countermodels.named_natural_segment_measure_does_not_supply_equation_one
  | namedProbabilityRatioNotPrintedEquationEight =>
      have witness := StressWindowRatioFormulaReadout.Countermodels.named_probability_ratio_does_not_supply_equation_eight
      exact ⟨witness.1, witness.2.2⟩
  | pairedWeightsNotPrintedStarredAverage =>
      exact StressWindowWeights.Countermodels.paired_segment_weights_do_not_supply_the_printed_starred_average
  | controlledSpreadNotExactCentralExponential =>
      exact StressWindowWeights.Countermodels.actual_spread_gives_controlled_approximation_without_exact_aggregation
  | proposedSegmentMeasureNotFixedShearReversalPair =>
      exact proposed_measure_does_not_supply_reversal_pair
  | ordinaryTimeReverseNotFixedShearStressReverse =>
      have witness := ordinary_time_reverse_does_not_supply_fixed_shear_opposite_stress_pair
      exact ⟨witness.1, witness.2.2⟩
  | oppositeStressNotThermostatEntropyRelation =>
      exact opposite_stress_pair_does_not_supply_entropy_interpretation
  | negativeFiniteFluctuationNotPathwiseSecondLaw =>
      have witness := finite_negative_production_does_not_refute_asymptotic_second_law
      exact ⟨witness.2.1, witness.2.2.2⟩
  | ensembleSecondLawNotPathwiseSecondLaw =>
      have witness := finite_negative_production_does_not_refute_asymptotic_second_law
      exact ⟨witness.2.2.1, witness.2.2.2⟩
  | fittedSlopeNotDirectNaturalMeasureEvidence =>
      have witness := fitted_slope_agreement_does_not_prove_proposed_measure
      exact ⟨witness.1, witness.2.2.2⟩

theorem fidelity_certificate
    {T : EvansCohenMorrissTypes}
    (context : SemanticContext T)
    (segmentMeasure : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .segmentMeasure)
    (reversalPair : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversalPair)
    (probabilityRatio : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilityRatio)
    (numericalAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalAssessment)
    (secondLawAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .secondLawAssessment)
    (scopeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | segmentMeasure => exact segmentMeasure
  | reversalPair => exact reversalPair
  | probabilityRatio => exact probabilityRatio
  | numericalAssessment => exact numericalAssessment
  | secondLawAssessment => exact secondLawAssessment
  | scopeAssessment => exact scopeAssessment
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.EvansCohenMorriss1993
