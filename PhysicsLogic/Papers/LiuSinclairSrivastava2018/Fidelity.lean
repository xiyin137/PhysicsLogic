import PhysicsLogic.Papers.LiuSinclairSrivastava2018.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for LiuSinclairSrivastava2018

Real Ising uniqueness and decay, complex invariant domains, pinned cancellation, self-avoiding-walk induction, Fisher-zero exclusion, converse correlation decay, and approximation bridges remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiuSinclairSrivastava2018

open PhysicsLogic.Logic

namespace Fidelity

open FisherZeroFramework.Countermodels

def uniquenessSetupDependencySteps : List StepId :=
  [.deriveUniquenessSetup, .importTreeUniqueness, .supplyUniquenessSelection]

def decayResultDependencySteps : List StepId :=
  [.deriveDecayResult, .deriveUniquenessSetup, .importTreeUniqueness,
   .supplyUniquenessSelection, .supplyDecayCalculation]

def domainResultDependencySteps : List StepId :=
  [.deriveDomainResult, .deriveDecayResult, .deriveUniquenessSetup,
   .importTreeUniqueness, .supplyUniquenessSelection, .supplyDecayCalculation,
   .supplyComplexExtension, .supplyDomainConstruction]

def sawResultDependencySteps : List StepId :=
  [.deriveSawResult, .importSawCalculation]

def zeroFreeResultDependencySteps : List StepId :=
  [.deriveZeroFreeResult, .deriveSawResult, .importSawCalculation,
   .deriveDomainResult, .deriveDecayResult, .deriveUniquenessSetup,
   .importTreeUniqueness, .supplyUniquenessSelection, .supplyDecayCalculation,
   .supplyComplexExtension, .supplyDomainConstruction, .supplyRecurrenceControl,
   .supplyCancellationCalculation, .supplyPinnedBase, .supplyInductionStep]

def algorithmResultDependencySteps : List StepId :=
  [.deriveAlgorithmResult, .deriveZeroFreeResult, .deriveSawResult,
   .importSawCalculation, .deriveDomainResult, .deriveDecayResult,
   .deriveUniquenessSetup, .importTreeUniqueness, .supplyUniquenessSelection,
   .supplyDecayCalculation, .supplyComplexExtension, .supplyDomainConstruction,
   .supplyRecurrenceControl, .supplyCancellationCalculation, .supplyPinnedBase,
   .supplyInductionStep, .stateFerromagneticSetup, .importAlgorithmicBridge]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .modelSetup, expectedSteps := [.stateModelSetup] },
   { claim := .uniquenessInput, expectedSteps := [.importTreeUniqueness] },
   { claim := .uniquenessSelection, expectedSteps := [.supplyUniquenessSelection] },
   { claim := .uniquenessSetup, expectedSteps := uniquenessSetupDependencySteps },
   { claim := .decayCalculation, expectedSteps := [.supplyDecayCalculation] },
   { claim := .decayResult, expectedSteps := decayResultDependencySteps },
   { claim := .extensionCalculation, expectedSteps := [.supplyComplexExtension] },
   { claim := .domainCalculation, expectedSteps := [.supplyDomainConstruction] },
   { claim := .domainResult, expectedSteps := domainResultDependencySteps },
   { claim := .sawCalculation, expectedSteps := [.importSawCalculation] },
   { claim := .sawResult, expectedSteps := sawResultDependencySteps },
   { claim := .baseCalculation, expectedSteps := [.supplyPinnedBase] },
   { claim := .recurrenceControl, expectedSteps := [.supplyRecurrenceControl] },
   { claim := .cancellationCalculation, expectedSteps := [.supplyCancellationCalculation] },
   { claim := .inductionStep, expectedSteps := [.supplyInductionStep] },
   { claim := .zeroFreeResult, expectedSteps := zeroFreeResultDependencySteps },
   { claim := .ferromagneticSetup, expectedSteps := [.stateFerromagneticSetup] },
   { claim := .algorithmBridge, expectedSteps := [.importAlgorithmicBridge] },
   { claim := .algorithmResult, expectedSteps := algorithmResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .modelSetup, expectedStatuses := [.definition] },
   { claim := .uniquenessInput, expectedStatuses := [.importedResult] },
   { claim := .uniquenessSelection, expectedStatuses := [.paperDerivation] },
   { claim := .uniquenessSetup, expectedStatuses := [.physicalPrinciple, .importedResult, .paperDerivation] },
   { claim := .decayCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .decayResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .extensionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .domainCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .domainResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .sawCalculation, expectedStatuses := [.importedResult] },
   { claim := .sawResult, expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .baseCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .recurrenceControl, expectedStatuses := [.paperDerivation] },
   { claim := .cancellationCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .inductionStep, expectedStatuses := [.paperDerivation] },
   { claim := .zeroFreeResult, expectedStatuses := [.paperDerivation, .importedResult, .physicalPrinciple] },
   { claim := .ferromagneticSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .algorithmBridge, expectedStatuses := [.importedResult] },
   { claim := .algorithmResult, expectedStatuses := [.paperDerivation, .importedResult, .physicalPrinciple] },
   { claim := .scopeAssessment, expectedStatuses := [.physicalPrinciple] },
   { claim := .scopeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .modelAndUniqueness, expectedRoutes := [] },
   { route := .realCorrelationDecay, expectedRoutes := [.modelAndUniqueness] },
   { route := .complexInvariantDomain, expectedRoutes := [.realCorrelationDecay] },
   { route := .sawTreeRecurrence, expectedRoutes := [] },
   { route := .pinnedZeroFreeInduction, expectedRoutes := [.complexInvariantDomain, .sawTreeRecurrence] },
   { route := .algorithmicConsequence, expectedRoutes := [.pinnedZeroFreeInduction] },
   { route := .scope, expectedRoutes := [] }]

inductive BoundaryId where
  | disagreementWeightedSpinSumNotUnweightedCount
  | pinnedConfigurationSumNotUnpinnedSum
  | unpinnedNonvanishingNotArbitraryPinnedNonvanishing
  | pinnedNonvanishingNotUnpinnedNonvanishing
  | realUniquenessNotComplexExtension
  | nonzeroPinnedContributionsNotParentNoncancellation
  | internalDomainClosureNotFinalRootExclusion
  | fisherZeroFreedomNotCorrelationDecayConverse
  | fisherZeroFreedomNotApproximationAlgorithm
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .disagreementWeightedSpinSumNotUnweightedCount =>
      PaperFidelity.Separates
        SourceDisagreementWeightedSpinSumAvailable
        SourceDisagreementWeightsErased
  | .pinnedConfigurationSumNotUnpinnedSum =>
      PaperFidelity.Separates
        SourcePinnedSpinConfigurationSumAvailable
        SourcePinnedSpinRestrictionErased
  | .unpinnedNonvanishingNotArbitraryPinnedNonvanishing =>
      PaperFidelity.Separates
        SourceUnpinnedZeroInteractionNonvanishing
        SourceOppositelyPinnedZeroInteractionNonvanishing
  | .pinnedNonvanishingNotUnpinnedNonvanishing =>
      PaperFidelity.Separates
        SourceOppositelyPinnedNegativeInteractionNonvanishing
        SourceUnpinnedNegativeInteractionNonvanishing
  | .realUniquenessNotComplexExtension =>
      PaperFidelity.Separates
        (uniquenessWithoutComplexExtension.HasTreeUniquenessAndRealDecay)
        (uniquenessWithoutComplexExtension.HasComplexContractionExtension)
  | .nonzeroPinnedContributionsNotParentNoncancellation =>
      PaperFidelity.Separates
        (cancellationModel.HasNonzeroPinnedSplit)
        (cancellationModel.AvoidsParentCancellation)
  | .internalDomainClosureNotFinalRootExclusion =>
      PaperFidelity.Separates
        (internalClosureWithoutFinalExclusion.HasInternalDomainClosure)
        (internalClosureWithoutFinalExclusion.HasFinalCancellationExclusion)
  | .fisherZeroFreedomNotCorrelationDecayConverse =>
      PaperFidelity.Separates
        (zeroFreeWithoutConverse.HasFiniteFisherZeroFreeNeighborhood)
        (zeroFreeWithoutConverse.HasZeroFreeToCorrelationDecayConverse)
  | .fisherZeroFreedomNotApproximationAlgorithm =>
      PaperFidelity.Separates
        (zeroFreeWithoutConverse.HasFiniteFisherZeroFreeNeighborhood)
        (zeroFreeWithoutConverse.HasDeterministicApproximation)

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
  | disagreementWeightedSpinSumNotUnweightedCount =>
      exact ising_configuration_sum_is_not_unweighted_spin_count
  | pinnedConfigurationSumNotUnpinnedSum =>
      exact pinned_ising_configuration_sum_is_not_unpinned_sum
  | unpinnedNonvanishingNotArbitraryPinnedNonvanishing =>
      exact
        unpinned_configuration_sum_does_not_imply_arbitrary_pinned_nonvanishing
  | pinnedNonvanishingNotUnpinnedNonvanishing =>
      exact nonzero_pinned_configuration_does_not_prevent_unpinned_cancellation
  | realUniquenessNotComplexExtension =>
      exact real_uniqueness_and_decay_do_not_supply_complex_extension
  | nonzeroPinnedContributionsNotParentNoncancellation =>
      exact nonzero_pinned_contributions_do_not_exclude_parent_cancellation
  | internalDomainClosureNotFinalRootExclusion =>
      exact internal_domain_closure_does_not_supply_final_exclusion
  | fisherZeroFreedomNotCorrelationDecayConverse =>
      exact by have w := zero_free_result_does_not_establish_correlation_decay_converse; exact ⟨w.1, w.2.2.2⟩
  | fisherZeroFreedomNotApproximationAlgorithm =>
      exact zero_free_result_alone_does_not_supply_an_approximation_algorithm

theorem fidelity_certificate
    {T : FisherZeroTypes}
    (context : SemanticContext T)
    (modelAndUniqueness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelAndUniqueness)
    (realCorrelationDecay : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .realCorrelationDecay)
    (complexInvariantDomain : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexInvariantDomain)
    (sawTreeRecurrence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sawTreeRecurrence)
    (pinnedZeroFreeInduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pinnedZeroFreeInduction)
    (algorithmicConsequence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .algorithmicConsequence)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | modelAndUniqueness => exact modelAndUniqueness
  | realCorrelationDecay => exact realCorrelationDecay
  | complexInvariantDomain => exact complexInvariantDomain
  | sawTreeRecurrence => exact sawTreeRecurrence
  | pinnedZeroFreeInduction => exact pinnedZeroFreeInduction
  | algorithmicConsequence => exact algorithmicConsequence
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.LiuSinclairSrivastava2018
