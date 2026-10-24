import PhysicsLogic.Papers.WoottersZurek1982.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Wootters-Zurek No Cloning

The reviewed ledgers separate a conditional EPR signalling threat, the
linear superposition and output-uniqueness obstruction, selected-state
copying versus arbitrary replication, stimulated-emission noise, the
predicted random companion, and explicitly uncompleted experimental status.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WoottersZurek1982

open PhysicsLogic.Logic

namespace Fidelity

def polarizationReadoutDependencySteps : List StepId :=
  [.deriveReadoutConsequence, .supplyStokesCalculation]

def conditionalEprSignallingThreatDependencySteps : List StepId :=
  [.deriveConditionalEprThreat, .stateEprSetup, .supplyConditionalReadout,
    .supplyConditionalSignal]

def noArbitraryAmplifierDependencySteps : List StepId :=
  [.deriveNoArbitraryAmplifier, .stateAmplifierSetup,
    .stateUnitaryOutputUniqueness, .supplyLinearCalculation,
    .supplyApparatusCases, .supplyRequiredCloneCalculation,
    .supplyMismatchCalculation]

def sharedLinearReplicationObstructionDependencySteps : List StepId :=
  [.realizeSharedObstruction, .stateAmplifierSetup,
    .stateUnitaryOutputUniqueness, .supplyLinearCalculation,
    .supplyApparatusCases, .supplyRequiredCloneCalculation,
    .supplyMismatchCalculation]

def eprCloningProtocolFailureDependencySteps : List StepId :=
  [.deriveEprFailure, .deriveConditionalEprThreat, .stateEprSetup,
    .supplyConditionalReadout, .supplyConditionalSignal,
    .deriveNoArbitraryAmplifier, .stateAmplifierSetup,
    .stateUnitaryOutputUniqueness, .supplyLinearCalculation,
    .supplyApparatusCases, .supplyRequiredCloneCalculation,
    .supplyMismatchCalculation, .stateReadoutRequirement,
    .stateSignallingRequirement]

def replicationScopeDependencySteps : List StepId :=
  [.deriveScopeResult, .deriveNoArbitraryAmplifier,
    .stateAmplifierSetup, .stateUnitaryOutputUniqueness,
    .supplyLinearCalculation, .supplyApparatusCases,
    .supplyRequiredCloneCalculation, .supplyMismatchCalculation,
    .stateSpecialScope, .supplyAllSystemsGeneralization]

def stimulatedEmissionObstructionDependencySteps : List StepId :=
  [.deriveEmissionNotAmplifier, .stateEmissionSetup,
    .supplyEmissionNoise, .stateEmissionPreclusion]

def spontaneousCompanionPredictionDependencySteps : List StepId :=
  [.deriveCompanionPrediction, .stateEmissionSetup,
    .supplyEmissionNoise, .stateCompanionCalculation]

def qualifiedStimulatedEmissionAssessmentDependencySteps : List StepId :=
  [.deriveEmissionResult, .stateEmissionSetup, .supplyEmissionNoise,
    .deriveEmissionNotAmplifier, .stateEmissionPreclusion,
    .deriveCompanionPrediction, .stateCompanionCalculation,
    .recordExperimentStatus]

def completeScopedNoCloningPaperDependencySteps : List StepId :=
  [.deriveCompleteResult, .realizeSharedObstruction,
    .stateAmplifierSetup, .stateUnitaryOutputUniqueness,
    .supplyLinearCalculation, .supplyApparatusCases,
    .supplyRequiredCloneCalculation, .supplyMismatchCalculation,
    .deriveEprFailure, .deriveConditionalEprThreat, .stateEprSetup,
    .supplyConditionalReadout, .supplyConditionalSignal,
    .deriveNoArbitraryAmplifier, .stateReadoutRequirement,
    .stateSignallingRequirement, .deriveScopeResult,
    .stateSpecialScope, .supplyAllSystemsGeneralization,
    .deriveEmissionResult, .stateEmissionSetup, .supplyEmissionNoise,
    .deriveEmissionNotAmplifier, .stateEmissionPreclusion,
    .deriveCompanionPrediction, .stateCompanionCalculation,
    .recordExperimentStatus]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .readoutConsequence,
     expectedSteps := polarizationReadoutDependencySteps },
   { claim := .eprThreat,
     expectedSteps := conditionalEprSignallingThreatDependencySteps },
   { claim := .noArbitraryAmplifier,
     expectedSteps := noArbitraryAmplifierDependencySteps },
   { claim := .sharedObstruction,
     expectedSteps := sharedLinearReplicationObstructionDependencySteps },
   { claim := .eprFailure,
     expectedSteps := eprCloningProtocolFailureDependencySteps },
   { claim := .scopeResult,
     expectedSteps := replicationScopeDependencySteps },
   { claim := .emissionNotAmplifier,
     expectedSteps := stimulatedEmissionObstructionDependencySteps },
   { claim := .companionPrediction,
     expectedSteps := spontaneousCompanionPredictionDependencySteps },
   { claim := .emissionResult,
     expectedSteps := qualifiedStimulatedEmissionAssessmentDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedNoCloningPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .readoutConsequence,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .eprThreat,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .noArbitraryAmplifier,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .sharedObstruction,
     expectedStatuses :=
       [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .eprFailure,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .scopeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .emissionNotAmplifier,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .interpretiveInference] },
   { claim := .companionPrediction,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .emissionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .interpretiveInference, .deferredCalculation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple,
         .importedResult, .interpretiveInference,
         .deferredCalculation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .amplificationReadout, expectedRoutes := [] },
   { route := .conditionalEprSignallingThreat, expectedRoutes := [] },
   { route := .linearityReplicationObstruction, expectedRoutes := [] },
   { route := .eprSchemeFailure,
     expectedRoutes := [.conditionalEprSignallingThreat,
       .linearityReplicationObstruction] },
   { route := .replicationScope,
     expectedRoutes := [.linearityReplicationObstruction] },
   { route := .stimulatedEmissionAssessment, expectedRoutes := [] },
   { route := .completePaper,
     expectedRoutes := [.linearityReplicationObstruction,
       .eprSchemeFailure, .replicationScope,
       .stimulatedEmissionAssessment] }]

inductive BoundaryId where
  | namedDistinctPredicatesNotDistinctQuantumStates
  | namedDistinctPredicatesNotSelectedReplicationSetup
  | copiedBasisStatesNotSuperpositionLinearity
  | linearityAndUniquenessNotSuperpositionMismatch
  | linearityWithoutMismatchNotReplicationObstruction
  | superpositionMismatchNotOutputUniqueness
  | superpositionMismatchNotReplicationObstructionWithoutUniqueness
  | normalizedRecordsNotActualRecordInnerProduct
  | recordInnerProductNotReducedPhotonDensityMatrix
  | reducedPhotonDensityNotReportedPurity
  | unequalPhaseEquivalentRecordsNotPhysicalDecoherence
  | physicallyDistinctRecordsNotOrthogonalRecords
  | nonorthogonalDistinctRecordsNotZeroPhotonCoherence
  | identicalPhotonPopulationsNotIdenticalPurity
  | purePhotonPairNotPureSinglePhoton
  | purePhotonPairNotPerfectClone
  | singlePhotonDiagonalityNotPairDecoherence
  | normalizedRecordsNotExhaustiveEqualOrDistinctRayCases
  | phaseEquivalentPurePairNotPerfectClone
  | equalEmissionProbabilitiesNotOnePhotonScope
  | onePhotonEqualProbabilitiesNotProbabilityOneHalf
  | equalEmissionProbabilitiesNotInputIndependentRandomness
  | equalRandomEmissionNotOneForOnePhotonCounts
  | matchingZeroCountsNotActualRandomCompanions
  | completedObstructionNotTheoryWorldGrounding
  | theoryWorldGroundingNotNoCloningRoute
deriving DecidableEq, Repr

open PhysicsLogic.Framework.LinearStateReplicationContext.Countermodels
open WoottersZurekFramework.Countermodels
open PhysicsLogic.Framework.FiniteQuantumState

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .normalizedRecordsNotExhaustiveEqualOrDistinctRayCases =>
      PaperFidelity.Separates
        phaseEquivalentUnequalRecordReadout.SourceDomainAt
        ((phaseEquivalentUnequalRecordReadout.verticalRecordComponent =
            phaseEquivalentUnequalRecordReadout.horizontalRecordComponent) ∨
          phaseEquivalentUnequalRecordReadout.PhysicallyDistinctRecordRaysAt)
  | .phaseEquivalentPurePairNotPerfectClone =>
      PaperFidelity.Separates
        (phaseEquivalentUnequalRecordReadout.SourceDomainAt ∧
          IsPure phaseEquivalentUnequalRecordReadout.actualPhotonPairDensity)
        (phaseEquivalentUnequalRecordReadout.actualPhotonPairDensity =
          perfectCloneDensity phaseEquivalentUnequalRecordReadout.verticalAmplitude
            phaseEquivalentUnequalRecordReadout.horizontalAmplitude)
  | .purePhotonPairNotPureSinglePhoton =>
      PaperFidelity.Separates
        (IsPure coherentIdenticalRecordReadout.actualPhotonPairDensity ∧
          IsDensity (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity))
        (IsPure (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity))
  | .purePhotonPairNotPerfectClone =>
      PaperFidelity.Separates
        (IsPure coherentIdenticalRecordReadout.actualPhotonPairDensity)
        (coherentIdenticalRecordReadout.actualPhotonPairDensity = perfectCloneDensity (3 / 5) (4 / 5))
  | .singlePhotonDiagonalityNotPairDecoherence =>
      PaperFidelity.Separates
        ((partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) 0 1 = 0)
        (coherentIdenticalRecordReadout.actualPhotonPairDensity (0, 0) (1, 1) = 0)
  | .namedDistinctPredicatesNotDistinctQuantumStates =>
      PaperFidelity.Separates
        (nominallyDistinctCollapsedStateModel.statesDistinctAt () () () ∧
          nominallyDistinctCollapsedStateModel.nontrivialSuperpositionAt
            () () () ())
        nominallyDistinctCollapsedStateModel.PairwiseDistinctSelectedStates
  | .namedDistinctPredicatesNotSelectedReplicationSetup =>
      PaperFidelity.Separates
        (nominallyDistinctCollapsedStateModel.statesDistinctAt () () () ∧
          nominallyDistinctCollapsedStateModel.nontrivialSuperpositionAt
            () () () ())
        nominallyDistinctCollapsedStateModel.SelectedReplicationSetup
  | .copiedBasisStatesNotSuperpositionLinearity =>
      PaperFidelity.Separates
        (basisOnlyContext.SelectedReplicationSetupAt basisOnlyModel)
        (basisOnlyContext.SuperpositionLinearityCalculationAt basisOnlyModel)
  | .linearityAndUniquenessNotSuperpositionMismatch =>
      PaperFidelity.Separates
        (linearityWithoutMismatchContext.SelectedReplicationSetupAt
            linearityWithoutMismatchModel ∧
          linearityWithoutMismatchContext.SelectedEvolutionOutputUniqueAt
              linearityWithoutMismatchModel ∧
            linearityWithoutMismatchContext.SuperpositionLinearityCalculationAt
              linearityWithoutMismatchModel)
        (linearityWithoutMismatchContext.SuperpositionOutputMismatchCalculationAt
          linearityWithoutMismatchModel)
  | .linearityWithoutMismatchNotReplicationObstruction =>
      PaperFidelity.Separates
        (linearityWithoutMismatchContext.SelectedReplicationSetupAt
            linearityWithoutMismatchModel ∧
          linearityWithoutMismatchContext.SelectedEvolutionOutputUniqueAt
              linearityWithoutMismatchModel ∧
            linearityWithoutMismatchContext.SuperpositionLinearityCalculationAt
              linearityWithoutMismatchModel)
        (linearityWithoutMismatchContext.EstablishedLinearStateReplicationObstructionAt
          linearityWithoutMismatchModel)
  | .superpositionMismatchNotOutputUniqueness =>
      PaperFidelity.Separates
        (nondeterministicContext.SelectedReplicationSetupAt
            nondeterministicModel ∧
          nondeterministicContext.SuperpositionLinearityCalculationAt
              nondeterministicModel ∧
            nondeterministicContext.SuperpositionOutputMismatchCalculationAt
              nondeterministicModel)
        (nondeterministicContext.SelectedEvolutionOutputUniqueAt
          nondeterministicModel)
  | .superpositionMismatchNotReplicationObstructionWithoutUniqueness =>
      PaperFidelity.Separates
        (nondeterministicContext.SelectedReplicationSetupAt
            nondeterministicModel ∧
          nondeterministicContext.SuperpositionLinearityCalculationAt
              nondeterministicModel ∧
            nondeterministicContext.SuperpositionOutputMismatchCalculationAt
              nondeterministicModel)
        (nondeterministicContext.EstablishedLinearStateReplicationObstructionAt
          nondeterministicModel)
  | .normalizedRecordsNotActualRecordInnerProduct =>
      PaperFidelity.Separates
        (incorrectRecordOverlapReadout.SourceDomainAt ∧
          incorrectRecordOverlapReadout.SourceReducedPhotonDensityAt)
        incorrectRecordOverlapReadout.SourceRecordOverlapAt
  | .recordInnerProductNotReducedPhotonDensityMatrix =>
      PaperFidelity.Separates
        (incorrectReducedDensityReadout.SourceDomainAt ∧
          incorrectReducedDensityReadout.SourceRecordOverlapAt)
        incorrectReducedDensityReadout.SourceReducedPhotonDensityAt
  | .reducedPhotonDensityNotReportedPurity =>
      PaperFidelity.Separates
        (incorrectReducedPurityReadout.SourceDomainAt ∧
          incorrectReducedPurityReadout.SourceRecordOverlapAt ∧
            incorrectReducedPurityReadout.SourceReducedPhotonDensityAt)
        incorrectReducedPurityReadout.SourceReducedPhotonPurityAt
  | .unequalPhaseEquivalentRecordsNotPhysicalDecoherence =>
      PaperFidelity.Separates
        (phaseEquivalentUnequalRecordReadout.SourceDomainAt ∧
          phaseEquivalentUnequalRecordReadout.SourceRecordOverlapAt ∧
            phaseEquivalentUnequalRecordReadout.SourceReducedPhotonDensityAt ∧
              phaseEquivalentUnequalRecordReadout.SourceReducedPhotonPurityAt ∧
                phaseEquivalentUnequalRecordReadout.RawRecordVectorsUnequalAt ∧
                  phaseEquivalentUnequalRecordReadout.RecordVectorsPhaseEquivalentAt ∧
                    phaseEquivalentUnequalRecordReadout.reducedPhotonPurity = 1)
        phaseEquivalentUnequalRecordReadout.PhysicallyDistinctRecordRaysAt
  | .physicallyDistinctRecordsNotOrthogonalRecords =>
      PaperFidelity.Separates
        (partiallyCoherentRecordReadout.SourceDomainAt ∧
          partiallyCoherentRecordReadout.SourceRecordOverlapAt ∧
            partiallyCoherentRecordReadout.SourceReducedPhotonDensityAt ∧
              partiallyCoherentRecordReadout.PhysicallyDistinctRecordRaysAt)
        partiallyCoherentRecordReadout.OrthogonalRecordRaysAt
  | .nonorthogonalDistinctRecordsNotZeroPhotonCoherence =>
      PaperFidelity.Separates
        (partiallyCoherentRecordReadout.SourceDomainAt ∧
          partiallyCoherentRecordReadout.SourceRecordOverlapAt ∧
            partiallyCoherentRecordReadout.SourceReducedPhotonDensityAt ∧
              partiallyCoherentRecordReadout.SourceReducedPhotonPurityAt ∧
                partiallyCoherentRecordReadout.PhysicallyDistinctRecordRaysAt)
        (partiallyCoherentRecordReadout.reducedPhotonDensity 0 1 = 0)
  | .identicalPhotonPopulationsNotIdenticalPurity =>
      PaperFidelity.Separates
        (coherentIdenticalRecordReadout.SourceReducedPhotonDensityAt ∧
          orthogonalRecordReadout.SourceReducedPhotonDensityAt ∧
            coherentIdenticalRecordReadout.reducedPhotonDensity 0 0 =
              orthogonalRecordReadout.reducedPhotonDensity 0 0 ∧
            coherentIdenticalRecordReadout.reducedPhotonDensity 1 1 =
              orthogonalRecordReadout.reducedPhotonDensity 1 1)
        (coherentIdenticalRecordReadout.reducedPhotonPurity =
          orthogonalRecordReadout.reducedPhotonPurity)
  | .equalEmissionProbabilitiesNotOnePhotonScope =>
      PaperFidelity.Separates
        equalEmissionWithTwoIncomingPhotons.EqualNonzeroEmissionProbabilities
        equalEmissionWithTwoIncomingPhotons.OnePhotonEqualEmissionProbabilities
  | .onePhotonEqualProbabilitiesNotProbabilityOneHalf =>
      PaperFidelity.Separates
        equalQuarterEmissionWithMissingCompanion.OnePhotonEqualEmissionProbabilities
        (equalQuarterEmissionWithMissingCompanion.stimulatedProbability =
          (1 / 2 : Real))
  | .equalEmissionProbabilitiesNotInputIndependentRandomness =>
      PaperFidelity.Separates
        inputDependentEqualEmission.OnePhotonEqualEmissionProbabilities
        inputDependentEqualEmission.InputIndependentRandomPolarization
  | .equalRandomEmissionNotOneForOnePhotonCounts =>
      PaperFidelity.Separates
        (equalQuarterEmissionWithMissingCompanion.OnePhotonEqualEmissionProbabilities ∧
          equalQuarterEmissionWithMissingCompanion.InputIndependentRandomPolarization)
        equalQuarterEmissionWithMissingCompanion.OneRandomCompanionPerActualClone
  | .matchingZeroCountsNotActualRandomCompanions =>
      PaperFidelity.Separates
        (equalRandomEmissionWithoutActualClones.OnePhotonEqualEmissionProbabilities ∧
          equalRandomEmissionWithoutActualClones.InputIndependentRandomPolarization ∧
            equalRandomEmissionWithoutActualClones.randomSpontaneousPhotonCount =
              equalRandomEmissionWithoutActualClones.stimulatedCloneCount)
        equalRandomEmissionWithoutActualClones.OneRandomCompanionPerActualClone
  | .completedObstructionNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (deterministicContext.EstablishedLinearStateReplicationObstructionAt
          deterministicModel)
        (deterministicContext.TheoryModelGroundingAt
          rejectedReplicationInterpretation () () deterministicModel)
  | .theoryWorldGroundingNotNoCloningRoute =>
      PaperFidelity.Separates
        (basisOnlyContext.TheoryModelGroundingAt
          allReplicationClaimsDeclaredTrue () () basisOnlyModel)
        (basisOnlyContext.LinearReplicationObstructionRouteApplicableAt
          basisOnlyModel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | normalizedRecordsNotExhaustiveEqualOrDistinctRayCases =>
      exact the_two_record_cases_are_not_exhaustive
  | phaseEquivalentPurePairNotPerfectClone =>
      exact phase_equivalent_unequal_records_give_an_actual_pure_nonclone_pair
  | purePhotonPairNotPureSinglePhoton =>
      have actual := the_coherent_pair_is_pure_but_its_photon_marginal_is_mixed
      exact ⟨⟨actual.1, actual.2.1⟩, actual.2.2.2⟩
  | purePhotonPairNotPerfectClone =>
      exact a_pure_symmetric_photon_pair_need_not_be_a_perfect_clone
  | singlePhotonDiagonalityNotPairDecoherence =>
      exact one_photon_diagonality_does_not_erase_pair_coherence
  | namedDistinctPredicatesNotDistinctQuantumStates =>
      obtain ⟨distinct, superposition, notDistinct, _notSetup, _notRoute⟩ :=
        nominal_state_predicates_do_not_supply_three_distinct_states
      exact ⟨⟨distinct, superposition⟩, notDistinct⟩
  | namedDistinctPredicatesNotSelectedReplicationSetup =>
      obtain ⟨distinct, superposition, _notDistinct, notSetup, _notRoute⟩ :=
        nominal_state_predicates_do_not_supply_three_distinct_states
      exact ⟨⟨distinct, superposition⟩, notSetup⟩
  | copiedBasisStatesNotSuperpositionLinearity =>
      exact copying_two_basis_states_does_not_supply_superposition_calculation
  | linearityAndUniquenessNotSuperpositionMismatch =>
      obtain ⟨setup, unique, linearity, notMismatch, _copies, _notRoute,
        _notEstablished⟩ :=
        linearity_and_uniqueness_do_not_supply_output_mismatch
      exact ⟨⟨setup, unique, linearity⟩, notMismatch⟩
  | linearityWithoutMismatchNotReplicationObstruction =>
      obtain ⟨setup, unique, linearity, _notMismatch, _copies, _notRoute,
        notEstablished⟩ :=
        linearity_and_uniqueness_do_not_supply_output_mismatch
      exact ⟨⟨setup, unique, linearity⟩, notEstablished⟩
  | superpositionMismatchNotOutputUniqueness =>
      obtain ⟨setup, linearity, mismatch, _copies, notUnique, _notRoute,
        _notEstablished⟩ :=
        basis_linearity_and_mismatch_without_output_uniqueness_allow_replication
      exact ⟨⟨setup, linearity, mismatch⟩, notUnique⟩
  | superpositionMismatchNotReplicationObstructionWithoutUniqueness =>
      obtain ⟨setup, linearity, mismatch, _copies, _notUnique, _notRoute,
        notEstablished⟩ :=
        basis_linearity_and_mismatch_without_output_uniqueness_allow_replication
      exact ⟨⟨setup, linearity, mismatch⟩, notEstablished⟩
  | normalizedRecordsNotActualRecordInnerProduct =>
      exact normalized_records_do_not_supply_their_actual_inner_product
  | recordInnerProductNotReducedPhotonDensityMatrix =>
      exact record_inner_product_does_not_supply_reduced_photon_density_matrix
  | reducedPhotonDensityNotReportedPurity =>
      exact reduced_density_matrix_does_not_supply_its_reported_purity
  | unequalPhaseEquivalentRecordsNotPhysicalDecoherence =>
      exact unequal_phase_equivalent_records_do_not_imply_physical_decoherence
  | physicallyDistinctRecordsNotOrthogonalRecords =>
      exact physically_distinct_record_rays_need_not_be_orthogonal
  | nonorthogonalDistinctRecordsNotZeroPhotonCoherence =>
      exact nonorthogonal_distinct_records_retain_off_diagonal_photon_coherence
  | identicalPhotonPopulationsNotIdenticalPurity =>
      exact identical_photon_populations_do_not_determine_apparatus_coherence
  | equalEmissionProbabilitiesNotOnePhotonScope =>
      exact equal_probabilities_do_not_supply_one_incoming_photon
  | onePhotonEqualProbabilitiesNotProbabilityOneHalf =>
      exact equal_one_photon_probabilities_need_not_be_one_half
  | equalEmissionProbabilitiesNotInputIndependentRandomness =>
      exact equal_probabilities_do_not_make_spontaneous_polarization_random
  | equalRandomEmissionNotOneForOnePhotonCounts =>
      obtain ⟨probabilities, random, noCompanion⟩ :=
        equal_random_emission_does_not_supply_one_for_one_companions
      exact ⟨⟨probabilities, random⟩, noCompanion⟩
  | matchingZeroCountsNotActualRandomCompanions =>
      obtain ⟨probabilities, random, equalCounts, noCompanion⟩ :=
        matching_zero_counts_do_not_realize_random_companions
      exact ⟨⟨probabilities, random, equalCounts⟩, noCompanion⟩
  | completedObstructionNotTheoryWorldGrounding =>
      exact completed_obstruction_does_not_supply_theory_model_grounding
  | theoryWorldGroundingNotNoCloningRoute =>
      exact theory_model_grounding_does_not_supply_replication_route

theorem fidelity_certificate
    {T : WoottersZurekTypes}
    (context : SemanticContext T)
    (readout : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .amplificationReadout)
    (eprThreat : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conditionalEprSignallingThreat)
    (linearity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearityReplicationObstruction)
    (eprFailure : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprSchemeFailure)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .replicationScope)
    (emission : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stimulatedEmissionAssessment)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | amplificationReadout => exact readout
  | conditionalEprSignallingThreat => exact eprThreat
  | linearityReplicationObstruction => exact linearity
  | eprSchemeFailure => exact eprFailure
  | replicationScope => exact scope
  | stimulatedEmissionAssessment => exact emission
  | completePaper => exact complete

end Fidelity

end PhysicsLogic.Papers.WoottersZurek1982
