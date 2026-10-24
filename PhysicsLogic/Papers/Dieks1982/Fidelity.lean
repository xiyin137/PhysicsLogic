import PhysicsLogic.Papers.Dieks1982.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Dieks1982

Repeated EPR commutativity, Herbert's multiplier proposal, x-basis replication, linear-output statistics, no-cloning obstruction, causal assessment, and absence of single-run signalling remain logically separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dieks1982

open PhysicsLogic.Logic

namespace Fidelity

open DieksFramework.Countermodels
open LinearMultiplierOccupationReadout.Countermodels

def repeatedNoSignalDependencySteps : List StepId :=
  [.deriveRepeatedNoSignal, .stateRepeatedSetup, .supplyCommutativityCalculation,
   .supplyRepeatedNoReadoutBridge, .supplyRepeatedSignalReadoutBridge]

def multiplierSetupDependencySteps : List StepId :=
  [.deriveMultiplierSetup, .stateRepeatedSetup, .stateMultiplierLocalSetup]

def conditionalProposalDependencySteps : List StepId :=
  [.assembleConditionalProposal, .deriveMultiplierSetup, .stateRepeatedSetup,
   .stateMultiplierLocalSetup, .supplyNaiveXPrediction, .supplyNaiveZPrediction,
   .supplyPatternDistinguishability, .supplyConditionalSignal]

def noArbitraryMultiplierDependencySteps : List StepId :=
  [.deriveNoArbitraryMultiplier, .stateXBasisSetup, .supplyOutputUniqueness,
   .supplyZLinearityCalculation, .supplyRequiredZCalculation, .supplyBurstMismatch]

def sharedObstructionDependencySteps : List StepId :=
  [.realizeSharedObstruction, .stateXBasisSetup, .supplyOutputUniqueness,
   .supplyZLinearityCalculation, .supplyRequiredZCalculation, .supplyBurstMismatch]

def bornOutcomeProbabilitiesDependencySteps : List StepId :=
  [.deriveBornOutcomeProbabilities, .deriveMultiplierSetup,
   .stateRepeatedSetup, .stateMultiplierLocalSetup,
   .supplyZLinearityCalculation, .supplyActualStatistics]

def occupationSourceFormulaDependencySteps : List StepId :=
  [.deriveOccupationSourceFormula, .deriveMultiplierSetup, .stateRepeatedSetup,
   .stateMultiplierLocalSetup, .supplyZLinearityCalculation,
   .supplyActualStatistics, .deriveBornOutcomeProbabilities]

def sameDistributionDependencySteps : List StepId :=
  [.deriveSameDistribution, .deriveMultiplierSetup, .stateRepeatedSetup,
   .stateMultiplierLocalSetup, .supplyActualStatistics,
   .deriveOccupationSourceFormula, .deriveBornOutcomeProbabilities,
   .supplyZLinearityCalculation,
   .supplySameDistributionCalculation]

def singleRunNoSignalDependencySteps : List StepId :=
  [.deriveSingleRunNoSignal, .deriveMultiplierSetup, .stateRepeatedSetup,
   .stateMultiplierLocalSetup, .supplyZLinearityCalculation, .supplyActualStatistics,
   .deriveOccupationSourceFormula, .deriveBornOutcomeProbabilities,
   .deriveSameDistribution,
   .supplySameDistributionCalculation, .supplySingleRunNoReadoutBridge,
   .supplySingleRunSignalReadoutBridge]

def causalAssessmentDependencySteps : List StepId :=
  [.interpretCausalRole, .deriveRepeatedNoSignal, .stateRepeatedSetup,
   .supplyCommutativityCalculation, .supplyRepeatedNoReadoutBridge,
   .supplyRepeatedSignalReadoutBridge, .deriveSingleRunNoSignal, .deriveMultiplierSetup,
   .stateMultiplierLocalSetup, .supplyZLinearityCalculation, .supplyActualStatistics,
   .deriveOccupationSourceFormula, .deriveBornOutcomeProbabilities,
   .deriveSameDistribution,
   .supplySameDistributionCalculation, .supplySingleRunNoReadoutBridge,
   .supplySingleRunSignalReadoutBridge, .supplyCausalAssessmentCalculation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveRepeatedNoSignal, .stateRepeatedSetup,
   .supplyCommutativityCalculation, .supplyRepeatedNoReadoutBridge,
   .supplyRepeatedSignalReadoutBridge, .assembleConditionalProposal, .deriveMultiplierSetup,
   .stateMultiplierLocalSetup, .supplyNaiveXPrediction, .supplyNaiveZPrediction,
   .supplyPatternDistinguishability, .supplyConditionalSignal, .realizeSharedObstruction,
   .stateXBasisSetup, .supplyOutputUniqueness, .supplyZLinearityCalculation,
   .supplyRequiredZCalculation, .supplyBurstMismatch, .deriveSingleRunNoSignal,
   .supplyActualStatistics, .deriveOccupationSourceFormula,
   .deriveBornOutcomeProbabilities,
   .deriveSameDistribution, .supplySameDistributionCalculation,
   .supplySingleRunNoReadoutBridge, .supplySingleRunSignalReadoutBridge, .interpretCausalRole,
   .supplyCausalAssessmentCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .repeatedSetup, expectedSteps := [.stateRepeatedSetup] },
   { claim := .commutativityCalculation, expectedSteps := [.supplyCommutativityCalculation] },
   { claim := .repeatedNoReadoutBridge, expectedSteps := [.supplyRepeatedNoReadoutBridge] },
   { claim := .repeatedSignalReadoutBridge, expectedSteps := [.supplyRepeatedSignalReadoutBridge] },
   { claim := .repeatedNoSignal, expectedSteps := repeatedNoSignalDependencySteps },
   { claim := .multiplierLocalSetup, expectedSteps := [.stateMultiplierLocalSetup] },
   { claim := .multiplierSetup, expectedSteps := multiplierSetupDependencySteps },
   { claim := .naiveXPrediction, expectedSteps := [.supplyNaiveXPrediction] },
   { claim := .naiveZPrediction, expectedSteps := [.supplyNaiveZPrediction] },
   { claim := .patternsDistinguishable, expectedSteps := [.supplyPatternDistinguishability] },
   { claim := .conditionalSignal, expectedSteps := [.supplyConditionalSignal] },
   { claim := .conditionalProposal, expectedSteps := conditionalProposalDependencySteps },
   { claim := .xBasisSetup, expectedSteps := [.stateXBasisSetup] },
   { claim := .outputUniqueness, expectedSteps := [.supplyOutputUniqueness] },
   { claim := .zLinearityCalculation, expectedSteps := [.supplyZLinearityCalculation] },
   { claim := .requiredZCalculation, expectedSteps := [.supplyRequiredZCalculation] },
   { claim := .burstMismatch, expectedSteps := [.supplyBurstMismatch] },
   { claim := .noArbitraryMultiplier, expectedSteps := noArbitraryMultiplierDependencySteps },
   { claim := .sharedObstruction, expectedSteps := sharedObstructionDependencySteps },
   { claim := .actualStatistics, expectedSteps := [.supplyActualStatistics] },
   { claim := .bornOutcomeProbabilities,
     expectedSteps := bornOutcomeProbabilitiesDependencySteps },
   { claim := .occupationSourceFormula,
     expectedSteps := occupationSourceFormulaDependencySteps },
   { claim := .sameDistributionCalculation, expectedSteps := [.supplySameDistributionCalculation] },
   { claim := .sameDistribution, expectedSteps := sameDistributionDependencySteps },
   { claim := .singleRunNoReadoutBridge, expectedSteps := [.supplySingleRunNoReadoutBridge] },
   { claim := .singleRunSignalReadoutBridge, expectedSteps := [.supplySingleRunSignalReadoutBridge] },
   { claim := .singleRunNoSignal, expectedSteps := singleRunNoSignalDependencySteps },
   { claim := .causalAssessmentCalculation, expectedSteps := [.supplyCausalAssessmentCalculation] },
   { claim := .causalAssessment, expectedSteps := causalAssessmentDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .repeatedSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .commutativityCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .repeatedNoReadoutBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .repeatedSignalReadoutBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .repeatedNoSignal,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .multiplierLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .multiplierSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .naiveXPrediction,
     expectedStatuses := [.paperDerivation] },
   { claim := .naiveZPrediction,
     expectedStatuses := [.paperDerivation] },
   { claim := .patternsDistinguishable,
     expectedStatuses := [.paperDerivation] },
   { claim := .conditionalSignal,
     expectedStatuses := [.paperDerivation] },
   { claim := .conditionalProposal,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .xBasisSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .outputUniqueness,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .zLinearityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .requiredZCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .burstMismatch,
     expectedStatuses := [.paperDerivation] },
   { claim := .noArbitraryMultiplier,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedObstruction,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .actualStatistics,
     expectedStatuses := [.paperDerivation] },
   { claim := .bornOutcomeProbabilities,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .occupationSourceFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sameDistributionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .sameDistribution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .singleRunNoReadoutBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .singleRunSignalReadoutBridge,
     expectedStatuses := [.paperDerivation] },
   { claim := .singleRunNoSignal,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .causalAssessmentCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .causalAssessment,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .importedResult, .logicalRule] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .repeatedExperimentCommutativity, expectedRoutes := [] },
   { route := .conditionalHerbertProposal, expectedRoutes := [.repeatedExperimentCommutativity] },
   { route := .linearityReplicationObstruction, expectedRoutes := [] },
   { route := .actualMultiplierStatistics, expectedRoutes := [.conditionalHerbertProposal, .linearityReplicationObstruction] },
   { route := .causalInterpretation, expectedRoutes := [.repeatedExperimentCommutativity, .actualMultiplierStatistics] },
   { route := .completePaper, expectedRoutes := [.repeatedExperimentCommutativity, .conditionalHerbertProposal, .linearityReplicationObstruction, .actualMultiplierStatistics, .causalInterpretation] }]

inductive BoundaryId where
  | normalizedLinearBurstNotNaiveHalfSplit
  | basisReplicationNotArbitrarySuperpositionReplication
  | coherentOrthogonalBranchesNotBornProbabilities
  | namedBranchNotPrintedOccupationFormula
  | normalizedOutcomeProbabilitiesNotCoherentBranch
  | distinctMachineRecordsNotIncoherentJointState
  | equalMachineRecordsNotOverlappingOccupationSectors
  | identicalOccupationProbabilitiesNotIdenticalJointPhase
  | normalizedStatisticsNotOrthogonalOccupationSectors
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .normalizedLinearBurstNotNaiveHalfSplit =>
      PaperFidelity.Separates
        (linearBurstWithoutHalfSplit.HasNormalizedLinearBurstStatistics)
        (linearBurstWithoutHalfSplit.HasNonzeroHalfSplitProbability)
  | .basisReplicationNotArbitrarySuperpositionReplication =>
      PaperFidelity.Separates
        (basisReplicationWithoutSuperpositionCrossTerm.ReplicatesSelectedBasisStates)
        (basisReplicationWithoutSuperpositionCrossTerm.ReplicatesArbitrarySuperposition)
  | .coherentOrthogonalBranchesNotBornProbabilities =>
      PaperFidelity.Separates
        (coherentBranchesWithoutBornProbabilities.OccupationDomainAt ∧
          LinearMultiplierOccupationReadout.InputZStateSuperpositionFormulaAt
              coherentBranchesWithoutBornProbabilities ∧
            LinearMultiplierOccupationReadout.MultiplierBranchLinearityFormulaAt
                coherentBranchesWithoutBornProbabilities ∧
              LinearMultiplierOccupationReadout.HalfSplitOccupationOrthogonalityAt
                  coherentBranchesWithoutBornProbabilities ∧
                LinearMultiplierOccupationReadout.NormalizedOccupationProbabilityAssignmentAt
                  coherentBranchesWithoutBornProbabilities)
        (LinearMultiplierOccupationReadout.BornProbabilityFromBranchAmplitudesAt
          coherentBranchesWithoutBornProbabilities)
  | .namedBranchNotPrintedOccupationFormula =>
      PaperFidelity.Separates
        (NamedCoherentLinearBurstAt namedBranchWithoutPrintedAmplitudes)
        (namedBranchWithoutPrintedAmplitudes.SourceFormulaAt)
  | .normalizedOutcomeProbabilitiesNotCoherentBranch =>
      PaperFidelity.Separates
        (probabilitiesWithoutCoherentBranch.OutcomeProbabilitiesAt)
        (probabilitiesWithoutCoherentBranch.MultiplierBranchLinearityFormulaAt)
  | .distinctMachineRecordsNotIncoherentJointState =>
      PaperFidelity.Separates
        (physicalCoherentMultiplierReadout.SourceFormulaAt ∧
          physicalCoherentMultiplierReadout.allPlusMachineRecordValue ≠
            physicalCoherentMultiplierReadout.allMinusMachineRecordValue)
        (physicalCoherentMultiplierReadout.jointBranchCoherenceValue = 0)
  | .equalMachineRecordsNotOverlappingOccupationSectors =>
      PaperFidelity.Separates
        (coherentMultiplierWithEqualMachineRecords.SourceFormulaAt ∧
          coherentMultiplierWithEqualMachineRecords.allPlusMachineRecordValue =
            coherentMultiplierWithEqualMachineRecords.allMinusMachineRecordValue)
        (¬coherentMultiplierWithEqualMachineRecords.OccupationSectorOrthogonalityAt)
  | .identicalOccupationProbabilitiesNotIdenticalJointPhase =>
      PaperFidelity.Separates
        (physicalCoherentMultiplierReadout.OutcomeProbabilitiesAt ∧
          coherentMultiplierWithNegativeRelativePhase.OutcomeProbabilitiesAt)
        (physicalCoherentMultiplierReadout.jointBranchCoherenceValue =
          coherentMultiplierWithNegativeRelativePhase.jointBranchCoherenceValue)
  | .normalizedStatisticsNotOrthogonalOccupationSectors =>
      PaperFidelity.Separates
        (halfSplitAliasedWithAllPlusOccupation.OutcomeProbabilitiesAt ∧
          halfSplitAliasedWithAllPlusOccupation.CoherentBranchSuperpositionAt)
        (halfSplitAliasedWithAllPlusOccupation.OccupationSectorOrthogonalityAt)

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
  | normalizedLinearBurstNotNaiveHalfSplit =>
      exact naive_half_split_is_excluded_by_the_actual_linear_statistics
  | basisReplicationNotArbitrarySuperpositionReplication =>
      exact x_basis_copying_is_retained_while_arbitrary_copying_is_excluded
  | coherentOrthogonalBranchesNotBornProbabilities =>
      obtain ⟨occupation, input, linearity, orthogonality,
        normalized, notBorn, _notOutcomes⟩ :=
        coherent_orthogonal_branches_do_not_determine_probabilities_without_born_rule
      exact ⟨⟨occupation, input, linearity, orthogonality,
        normalized⟩, notBorn⟩
  | namedBranchNotPrintedOccupationFormula =>
      exact named_linear_burst_does_not_supply_printed_amplitudes
  | normalizedOutcomeProbabilitiesNotCoherentBranch =>
      exact outcome_probabilities_do_not_reconstruct_coherent_multiplier_branch
  | distinctMachineRecordsNotIncoherentJointState =>
      obtain ⟨source, distinctRecords, _orthogonal, coherence⟩ :=
        physical_coherent_multiplier_has_nonzero_joint_branch_interference
      exact ⟨⟨source, distinctRecords⟩, by rw [coherence]; norm_num⟩
  | equalMachineRecordsNotOverlappingOccupationSectors =>
      obtain ⟨source, equalRecords, orthogonal⟩ :=
        occupation_orthogonality_does_not_require_distinguishable_machine_records
      exact ⟨⟨source, equalRecords⟩, fun notOrthogonal =>
        notOrthogonal orthogonal⟩
  | identicalOccupationProbabilitiesNotIdenticalJointPhase =>
      obtain ⟨_positiveSource, _negativeSource, positiveOutcomes,
        negativeOutcomes, _positivePhase, _negativePhase, phasesDistinct⟩ :=
        opposite_signed_bursts_share_probabilities_but_not_joint_phase
      exact ⟨⟨positiveOutcomes, negativeOutcomes⟩, phasesDistinct⟩
  | normalizedStatisticsNotOrthogonalOccupationSectors =>
      obtain ⟨outcomes, coherent, notOrthogonal⟩ :=
        normalized_statistics_do_not_supply_distinct_occupation_sectors
      exact ⟨⟨outcomes, coherent⟩, notOrthogonal⟩

theorem fidelity_certificate
    {T : DieksTypes}
    (context : SemanticContext T)
    (repeatedExperimentCommutativity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .repeatedExperimentCommutativity)
    (conditionalHerbertProposal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conditionalHerbertProposal)
    (linearityReplicationObstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearityReplicationObstruction)
    (actualMultiplierStatistics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .actualMultiplierStatistics)
    (causalInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalInterpretation)
    (completePaper : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | repeatedExperimentCommutativity => exact repeatedExperimentCommutativity
  | conditionalHerbertProposal => exact conditionalHerbertProposal
  | linearityReplicationObstruction => exact linearityReplicationObstruction
  | actualMultiplierStatistics => exact actualMultiplierStatistics
  | causalInterpretation => exact causalInterpretation
  | completePaper => exact completePaper

end Fidelity

end PhysicsLogic.Papers.Dieks1982
