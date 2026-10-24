import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.FinitePartitionNonvanishing

/-!
# Formal Logic of Liu, Sinclair, and Srivastava 2018

This module parses the argument that correlation decay for the zero-field
bounded-degree Ising model yields a complex neighborhood free of Fisher zeros.

The analytic contraction estimates, Weitz self-avoiding-walk recurrence,
complex invariant-domain construction, and external approximation-algorithm
technology remain explicit proposition-valued hypotheses. Lean checks the
pinned-spin induction and the composition of those exact outputs.

This paper does not prove a thermodynamic phase transition, a converse from
zero-freeness to correlation decay, or a Lee-Yang circle theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiuSinclairSrivastava2018

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe u

structure FisherZeroTypes where
  Description : Type u
  Regime : Type u
  Graph : Type u
  Vertex : Type u
  Interaction : Type u
  Radius : Type u
  Domain : Type u
  Recurrence : Type u
  Algorithm : Type u

structure FisherZeroNonvanishingTheory (T : FisherZeroTypes) where
  description : T.Description

structure FisherZeroFiniteWorld (T : FisherZeroTypes) where
  description : T.Description

/--
Paper-local semantic vocabulary. The fields contain physical data and
Prop-valued relations only; no unresolved result is stored as a proof field.
-/
structure FisherZeroFramework (T : FisherZeroTypes) where
  zeroFieldIsingDescription : T.Description
  infiniteRegularTreeDescription : T.Description
  uniquenessRegime : T.Regime
  selectedDegree : Nat
  selectedRealInteraction : T.Interaction
  selectedRadius : T.Radius
  selectedDomainAt : T.Interaction → T.Domain
  selectedRecurrence : T.Recurrence
  selectedAlgorithm : T.Algorithm

  descriptionValidAt : T.Description → T.Regime → Prop
  zeroFieldIsingOn : T.Graph → Prop
  admissiblePinnedGraph : T.Graph → Prop
  vertexCount : T.Graph → Nat
  finiteConfigurationGraphAt :
    (graph : T.Graph) → FiniteBinaryConfigurationGraph (vertexCount graph)
  pinnedSpinAt :
    (graph : T.Graph) → Fin (vertexCount graph) → Option Bool
  complexInteractionValue : T.Interaction → ℂ
  nonisolatedUnpinnedVertex : T.Graph → T.Vertex → Prop
  pinPlusAt : T.Graph → T.Vertex → T.Graph
  pinMinusAt : T.Graph → T.Vertex → T.Graph

  realInteraction : T.Interaction → Prop
  positiveInteraction : T.Interaction → Prop
  ferromagneticInteraction : T.Interaction → Prop
  inTreeUniquenessInterval : Nat → T.Interaction → Prop
  withinComplexRadius :
    T.Interaction → T.Interaction → T.Radius → Prop
  positiveRadius : T.Radius → Prop

  treeHasUniqueGibbsMeasureAt :
    T.Description → Nat → T.Interaction → Prop
  correlationDecayAt :
    T.Description → Nat → T.Interaction → Prop
  realLogRatioRecurrenceContractsAt :
    T.Recurrence → Nat → T.Interaction → Prop
  complexRecurrenceLocallyContractsAt :
    T.Recurrence → Nat → T.Interaction → T.Radius → Prop

  containsInitialRatio : T.Domain → Prop
  excludesCancellationRatio : T.Domain → Prop
  internallyInvariantUnder :
    T.Domain → T.Recurrence → Nat → T.Interaction → Prop
  finalRecurrenceAvoidsCancellation :
    T.Domain → T.Recurrence → Nat → T.Interaction → Prop
  convexReductionValidFor :
    T.Domain → T.Recurrence → T.Interaction → Prop
  approximationChainControlsDomain :
    T.Domain → T.Recurrence → T.Interaction → Prop

  sawTreeRepresentsPinnedRatioAt :
    T.Recurrence → T.Graph → T.Vertex → T.Interaction → Prop
  recurrenceStartsAtUnit : T.Recurrence → Prop
  internalRecurrenceArityAtMost : T.Recurrence → Nat → Prop
  finalRecurrenceArityAtMost : T.Recurrence → Nat → Prop

  pinnedContributionsNonzeroAt :
    T.Graph → T.Vertex → T.Interaction → Prop
  pinnedRatioAvoidsCancellationAt :
    T.Graph → T.Vertex → T.Interaction → Prop
  partitionSplitAt :
    T.Graph → T.Vertex → T.Interaction → Prop

  deterministicPolynomialTimeApproximationAt :
    T.Algorithm → T.Description → T.Interaction → Prop

  concernsFisherInteractionZeros : T.Description → Prop
  concernsLeeYangFieldZeros : T.Description → Prop
  establishesThermodynamicAnalyticity : T.Description → Prop
  establishesPhaseTransition : T.Description → Prop
  establishesZeroFreeImpliesCorrelationDecay : T.Description → Prop

namespace FisherZeroFramework

variable {T : FisherZeroTypes}

/-- The paper's actual pinned zero-field Ising interaction polynomial. -/
def partitionValueAt
    (framework : FisherZeroFramework T)
    (graph : T.Graph) (interaction : T.Interaction) : ℂ :=
  (framework.finiteConfigurationGraphAt graph).pinnedIsingPartitionValue
    (framework.pinnedSpinAt graph)
    (framework.complexInteractionValue interaction)

/-- Fisher nonvanishing refers to the source pinned spin-configuration sum. -/
def partitionNonzeroAt
    (framework : FisherZeroFramework T)
    (graph : T.Graph) (interaction : T.Interaction) : Prop :=
  framework.partitionValueAt graph interaction ≠ 0

theorem partition_nonvanishing_is_exactly_pinned_ising_sum_nonvanishing
    (framework : FisherZeroFramework T)
    (graph : T.Graph) (interaction : T.Interaction) :
    framework.partitionNonzeroAt graph interaction ↔
      (framework.finiteConfigurationGraphAt graph).pinnedIsingPartitionValue
          (framework.pinnedSpinAt graph)
          (framework.complexInteractionValue interaction) ≠ 0 :=
  Iff.rfl

/-- The bounded-degree hypothesis counts the source graph's actual edges. -/
def maximumDegreeAtMost
    (framework : FisherZeroFramework T)
    (graph : T.Graph) (degree : Nat) : Prop :=
  (framework.finiteConfigurationGraphAt graph).maximumDegreeAtMost degree

/-- The induction complexity counts exactly the unprescribed source spins. -/
def unpinnedVertexCount
    (framework : FisherZeroFramework T) (graph : T.Graph) : Nat :=
  FiniteBinaryConfigurationGraph.unpinnedVertexCount
    (framework.pinnedSpinAt graph)

theorem pinned_induction_complexity_counts_actual_unpinned_vertices
    (framework : FisherZeroFramework T) (graph : T.Graph) :
    framework.unpinnedVertexCount graph =
      FiniteBinaryConfigurationGraph.unpinnedVertexCount
        (framework.pinnedSpinAt graph) :=
  rfl

def toValidityContext
    (framework : FisherZeroFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.descriptionValidAt

def IsingGraphSetupAt
    (framework : FisherZeroFramework T) (graph : T.Graph) : Prop :=
  framework.zeroFieldIsingOn graph ∧
    framework.maximumDegreeAtMost graph framework.selectedDegree ∧
    framework.admissiblePinnedGraph graph

def UniquenessIntervalSetup
    (framework : FisherZeroFramework T) : Prop :=
  framework.selectedDegree > 0 ∧
    framework.realInteraction framework.selectedRealInteraction ∧
    framework.positiveInteraction framework.selectedRealInteraction ∧
    framework.inTreeUniquenessInterval
      framework.selectedDegree framework.selectedRealInteraction ∧
    framework.treeHasUniqueGibbsMeasureAt
      framework.infiniteRegularTreeDescription
      framework.selectedDegree framework.selectedRealInteraction ∧
    framework.toValidityContext.validAt
      framework.zeroFieldIsingDescription framework.uniquenessRegime

def UniquenessRegimeSelectionCalculation
    (framework : FisherZeroFramework T) : Prop :=
  framework.treeHasUniqueGibbsMeasureAt
      framework.infiniteRegularTreeDescription
      framework.selectedDegree framework.selectedRealInteraction →
    framework.UniquenessIntervalSetup

theorem tree_uniqueness_and_regime_selection_establish_setup
    (framework : FisherZeroFramework T)
    (treeUniqueness :
      framework.treeHasUniqueGibbsMeasureAt
        framework.infiniteRegularTreeDescription
        framework.selectedDegree framework.selectedRealInteraction)
    (selection : framework.UniquenessRegimeSelectionCalculation) :
    framework.UniquenessIntervalSetup :=
  selection treeUniqueness

def CorrelationDecayCalculation
    (framework : FisherZeroFramework T) : Prop :=
  framework.UniquenessIntervalSetup →
    framework.correlationDecayAt
      framework.infiniteRegularTreeDescription
      framework.selectedDegree framework.selectedRealInteraction ∧
    framework.realLogRatioRecurrenceContractsAt
      framework.selectedRecurrence framework.selectedDegree
        framework.selectedRealInteraction

def CorrelationDecayResult
    (framework : FisherZeroFramework T) : Prop :=
  framework.correlationDecayAt
      framework.infiniteRegularTreeDescription
      framework.selectedDegree framework.selectedRealInteraction ∧
    framework.realLogRatioRecurrenceContractsAt
      framework.selectedRecurrence framework.selectedDegree
        framework.selectedRealInteraction

theorem uniqueness_setup_realizes_regime_validity
    (framework : FisherZeroFramework T)
    (setup : framework.UniquenessIntervalSetup) :
    framework.toValidityContext.validAt
      framework.zeroFieldIsingDescription framework.uniquenessRegime :=
  setup.2.2.2.2.2

theorem uniqueness_interval_calculation_establishes_real_correlation_decay
    (framework : FisherZeroFramework T)
    (setup : framework.UniquenessIntervalSetup)
    (calculation : framework.CorrelationDecayCalculation) :
    framework.CorrelationDecayResult :=
  by
    have _regimeValidity :=
      framework.uniqueness_setup_realizes_regime_validity setup
    exact calculation setup

def ComplexContractionExtensionCalculation
    (framework : FisherZeroFramework T) : Prop :=
  framework.CorrelationDecayResult →
    framework.positiveRadius framework.selectedRadius ∧
    ∀ interaction,
      framework.withinComplexRadius
          interaction framework.selectedRealInteraction
            framework.selectedRadius →
        framework.complexRecurrenceLocallyContractsAt
          framework.selectedRecurrence framework.selectedDegree
            interaction framework.selectedRadius

def InvariantDomainConstructionCalculation
    (framework : FisherZeroFramework T) : Prop :=
  (framework.positiveRadius framework.selectedRadius ∧
    ∀ interaction,
      framework.withinComplexRadius
          interaction framework.selectedRealInteraction
            framework.selectedRadius →
        framework.complexRecurrenceLocallyContractsAt
          framework.selectedRecurrence framework.selectedDegree
            interaction framework.selectedRadius) →
    ∀ interaction,
      framework.withinComplexRadius
          interaction framework.selectedRealInteraction
            framework.selectedRadius →
        let domain := framework.selectedDomainAt interaction
        framework.convexReductionValidFor
            domain framework.selectedRecurrence interaction ∧
          framework.approximationChainControlsDomain
            domain framework.selectedRecurrence interaction ∧
          framework.containsInitialRatio domain ∧
          framework.excludesCancellationRatio domain ∧
          framework.internallyInvariantUnder
            domain framework.selectedRecurrence
              (framework.selectedDegree - 1) interaction ∧
          framework.finalRecurrenceAvoidsCancellation
            domain framework.selectedRecurrence
              framework.selectedDegree interaction

def ComplexInvariantDomainResult
    (framework : FisherZeroFramework T) : Prop :=
  framework.positiveRadius framework.selectedRadius ∧
    ∀ interaction,
      framework.withinComplexRadius
          interaction framework.selectedRealInteraction
            framework.selectedRadius →
        let domain := framework.selectedDomainAt interaction
        framework.containsInitialRatio domain ∧
          framework.excludesCancellationRatio domain ∧
          framework.internallyInvariantUnder
            domain framework.selectedRecurrence
              (framework.selectedDegree - 1) interaction ∧
          framework.finalRecurrenceAvoidsCancellation
            domain framework.selectedRecurrence
              framework.selectedDegree interaction

theorem real_contraction_and_complex_approximation_build_invariant_domain
    (framework : FisherZeroFramework T)
    (decay : framework.CorrelationDecayResult)
    (extension : framework.ComplexContractionExtensionCalculation)
    (construction : framework.InvariantDomainConstructionCalculation) :
    framework.ComplexInvariantDomainResult := by
  have extensionResult := extension decay
  refine ⟨extensionResult.1, ?_⟩
  intro interaction nearby
  have built := construction extensionResult interaction nearby
  exact ⟨built.2.2.1, built.2.2.2.1, built.2.2.2.2.1, built.2.2.2.2.2⟩

def SAWTreeRecurrenceCalculation
    (framework : FisherZeroFramework T) : Prop :=
  framework.recurrenceStartsAtUnit framework.selectedRecurrence ∧
    framework.internalRecurrenceArityAtMost
      framework.selectedRecurrence (framework.selectedDegree - 1) ∧
    framework.finalRecurrenceArityAtMost
      framework.selectedRecurrence framework.selectedDegree ∧
    ∀ graph vertex interaction,
      framework.IsingGraphSetupAt graph →
        framework.nonisolatedUnpinnedVertex graph vertex →
          framework.sawTreeRepresentsPinnedRatioAt
            framework.selectedRecurrence graph vertex interaction

def SAWTreeRecurrenceResult
    (framework : FisherZeroFramework T) : Prop :=
  framework.recurrenceStartsAtUnit framework.selectedRecurrence ∧
    framework.internalRecurrenceArityAtMost
      framework.selectedRecurrence (framework.selectedDegree - 1) ∧
    framework.finalRecurrenceArityAtMost
      framework.selectedRecurrence framework.selectedDegree ∧
    ∀ graph vertex interaction,
      framework.IsingGraphSetupAt graph →
        framework.nonisolatedUnpinnedVertex graph vertex →
          framework.sawTreeRepresentsPinnedRatioAt
            framework.selectedRecurrence graph vertex interaction

theorem weitz_calculation_supplies_the_pinned_ratio_recurrence
    (framework : FisherZeroFramework T)
    (calculation : framework.SAWTreeRecurrenceCalculation) :
    framework.SAWTreeRecurrenceResult :=
  calculation

def PinnedCancellationCalculation
    (framework : FisherZeroFramework T) : Prop :=
  ∀ graph vertex interaction,
    framework.IsingGraphSetupAt graph →
      framework.nonisolatedUnpinnedVertex graph vertex →
        framework.partitionSplitAt graph vertex interaction →
          framework.pinnedContributionsNonzeroAt graph vertex interaction →
            framework.pinnedRatioAvoidsCancellationAt
                graph vertex interaction →
              framework.partitionNonzeroAt graph interaction

def RecurrenceDomainControlsPinnedRatio
    (framework : FisherZeroFramework T) : Prop :=
  ∀ graph vertex interaction,
    framework.IsingGraphSetupAt graph →
      framework.nonisolatedUnpinnedVertex graph vertex →
        framework.sawTreeRepresentsPinnedRatioAt
            framework.selectedRecurrence graph vertex interaction →
          framework.containsInitialRatio
              (framework.selectedDomainAt interaction) →
            framework.internallyInvariantUnder
              (framework.selectedDomainAt interaction)
              framework.selectedRecurrence
              (framework.selectedDegree - 1) interaction →
            framework.finalRecurrenceAvoidsCancellation
              (framework.selectedDomainAt interaction)
              framework.selectedRecurrence framework.selectedDegree
                interaction →
              framework.pinnedRatioAvoidsCancellationAt
                graph vertex interaction

def NonzeroForGraphsUpTo
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) (bound : Nat) : Prop :=
  ∀ graph,
    framework.IsingGraphSetupAt graph →
      framework.unpinnedVertexCount graph ≤ bound →
        framework.partitionNonzeroAt graph interaction

def PinnedBaseCaseCalculation
    (framework : FisherZeroFramework T) : Prop :=
  ∀ interaction,
    framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius →
      framework.NonzeroForGraphsUpTo interaction 0

def PinnedInductionStepCalculation
    (framework : FisherZeroFramework T) : Prop :=
  framework.SAWTreeRecurrenceResult →
    framework.ComplexInvariantDomainResult →
      framework.RecurrenceDomainControlsPinnedRatio →
        framework.PinnedCancellationCalculation →
          ∀ interaction,
            framework.withinComplexRadius
                interaction framework.selectedRealInteraction
                  framework.selectedRadius →
              ∀ bound,
                framework.NonzeroForGraphsUpTo interaction bound →
                  framework.NonzeroForGraphsUpTo interaction (bound + 1)

def UniformPinnedPartitionNonzeroAt
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) : Prop :=
  ∀ graph,
    framework.IsingGraphSetupAt graph →
      framework.partitionNonzeroAt graph interaction

def FisherZeroFreeNeighborhood
    (framework : FisherZeroFramework T) : Prop :=
  framework.positiveRadius framework.selectedRadius ∧
    ∀ interaction,
      framework.withinComplexRadius
          interaction framework.selectedRealInteraction
            framework.selectedRadius →
        framework.UniformPinnedPartitionNonzeroAt interaction

/--
Typed provenance for the proof of Theorem 1.2: real-tree correlation decay is
extended to a complex invariant domain, the SAW-tree recurrence computes the
pinned ratio, and induction on unpinned vertices excludes parent
cancellation.
-/
inductive LiuSinclairSrivastavaFinitePartitionDerivation where
  | correlationDecaySawTreePinnedSpinInduction
deriving DecidableEq, Repr

/--
The raw source contract behind the Liu-Sinclair-Srivastava realization of
finite partition nonvanishing. It contains the paper-local regime,
calculations, recurrence output, nearby interaction, and an inhabited
zero-unpinned graph scope, but no shared route, established endpoint, or
structural explanation.
-/
def LiuSinclairSrivastavaFinitePartitionDerivationObtains
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) :
    LiuSinclairSrivastavaFinitePartitionDerivation → Prop
  | .correlationDecaySawTreePinnedSpinInduction =>
      framework.UniquenessIntervalSetup ∧
        framework.CorrelationDecayCalculation ∧
          framework.ComplexContractionExtensionCalculation ∧
            framework.InvariantDomainConstructionCalculation ∧
              framework.SAWTreeRecurrenceCalculation ∧
                framework.RecurrenceDomainControlsPinnedRatio ∧
                  framework.PinnedCancellationCalculation ∧
                    framework.PinnedBaseCaseCalculation ∧
                      framework.PinnedInductionStepCalculation ∧
                        framework.withinComplexRadius
                            interaction framework.selectedRealInteraction
                              framework.selectedRadius ∧
                          ∃ graph,
                            framework.IsingGraphSetupAt graph ∧
                              framework.unpinnedVertexCount graph = 0

def toFinitePartitionNonvanishingContext
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) :
    FinitePartitionNonvanishingContext T.Graph T.Interaction where
  selectedParameter := interaction
  admissibleSystem := framework.IsingGraphSetupAt
  parameterAdmissibleAt :=
    fun _ interaction =>
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius
  complexity := framework.unpinnedVertexCount
  partitionNonzeroAt := framework.partitionNonzeroAt

def finitePartitionNonvanishingModelAt
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) :
    FinitePartitionNonvanishingCalculationModel T.Graph T.Interaction :=
  framework.toFinitePartitionNonvanishingContext interaction
    |>.selectedModel

theorem finite_partition_model_retains_paper_selected_data
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.SelectedFinitePartitionDataAt
        (framework.finitePartitionNonvanishingModelAt interaction) :=
  rfl

def toFinitePartitionNonvanishingInterpretation
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction) :
    FinitePartitionNonvanishingInterpretation
      (FisherZeroNonvanishingTheory T)
      (FisherZeroFiniteWorld T)
      T.Graph
      T.Interaction where
  theoryUsesFinitePartitionModel := fun theory calculation =>
    theory.description = framework.zeroFieldIsingDescription ∧
      framework.withinComplexRadius
        calculation.parameter framework.selectedRealInteraction
          framework.selectedRadius
  finitePartitionModelRepresentsWorld := fun calculation world =>
    world.description = framework.zeroFieldIsingDescription ∧
      framework.withinComplexRadius
        calculation.parameter framework.selectedRealInteraction
          framework.selectedRadius
  theoryClaim := fun _ calculation claim =>
    framework.toFinitePartitionNonvanishingContext interaction
      |>.FinitePartitionNonvanishingClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toFinitePartitionNonvanishingContext interaction
      |>.FinitePartitionNonvanishingClaimHoldsAt calculation claim

theorem pinned_base_realizes_shared_nonvanishing_base
    (framework : FisherZeroFramework T)
    (base : framework.PinnedBaseCaseCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.BaseNonvanishingAt
      (framework.finitePartitionNonvanishingModelAt interaction) := by
  intro graph setup parameterAdmissible count
  exact base interaction nearby graph setup count

theorem pinned_step_realizes_shared_nonvanishing_step
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (step : framework.PinnedInductionStepCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.InductionStepAt
      (framework.finitePartitionNonvanishingModelAt interaction) := by
  intro bound sharedHypothesis
  have localHypothesis :
      framework.NonzeroForGraphsUpTo interaction bound := by
    intro graph setup count
    exact sharedHypothesis graph setup nearby count
  have localStep :=
    step saw domain controls cancellation interaction nearby
      bound localHypothesis
  intro graph setup parameterAdmissible count
  exact localStep graph setup count

theorem pinned_base_and_step_make_shared_nonvanishing_route_applicable
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (base : framework.PinnedBaseCaseCalculation)
    (step : framework.PinnedInductionStepCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.FinitePartitionNonvanishingRouteApplicableAt
        (framework.finitePartitionNonvanishingModelAt interaction) :=
  framework.toFinitePartitionNonvanishingContext interaction
    |>.base_and_step_make_nonvanishing_route_applicable
      (framework.finitePartitionNonvanishingModelAt interaction)
      (framework.finite_partition_model_retains_paper_selected_data
        interaction)
      (framework.pinned_base_realizes_shared_nonvanishing_base
        base interaction nearby)
      (framework.pinned_step_realizes_shared_nonvanishing_step
        saw domain controls cancellation step interaction nearby)

/--
The original correlation-decay/SAW-tree source contract reconstructs the
shared finite induction route instead of storing that route as provenance.
-/
theorem
    liu_sinclair_srivastava_source_derivation_makes_shared_route_applicable
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction)
    (source :
      framework.LiuSinclairSrivastavaFinitePartitionDerivationObtains
        interaction .correlationDecaySawTreePinnedSpinInduction) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.FinitePartitionNonvanishingRouteApplicableAt
        (framework.finitePartitionNonvanishingModelAt interaction) := by
  rcases source with
    ⟨uniquenessSetup, decayCalculation, extensionCalculation,
      domainConstruction, sawCalculation, controls, cancellation, base, step,
      nearby, _baseSystem⟩
  have decay :=
    framework.uniqueness_interval_calculation_establishes_real_correlation_decay
      uniquenessSetup decayCalculation
  have domain :=
    framework.real_contraction_and_complex_approximation_build_invariant_domain
      decay extensionCalculation domainConstruction
  have saw :=
    framework.weitz_calculation_supplies_the_pinned_ratio_recurrence
      sawCalculation
  exact
    framework.pinned_base_and_step_make_shared_nonvanishing_route_applicable
      saw domain controls cancellation base step interaction nearby

/--
Liu, Sinclair, and Srivastava's pinned-spin calculation realizes the
source-sensitive structural explanation while retaining its typed
provenance.
-/
theorem
    liu_sinclair_srivastava_pinned_spin_inputs_realize_source_structural_finite_partition_nonvanishing_explanation
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction)
    (source :
      framework.LiuSinclairSrivastavaFinitePartitionDerivationObtains
        interaction .correlationDecaySawTreePinnedSpinInduction) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
        (framework.finitePartitionNonvanishingModelAt interaction)
        LiuSinclairSrivastavaFinitePartitionDerivation.correlationDecaySawTreePinnedSpinInduction
        (framework.LiuSinclairSrivastavaFinitePartitionDerivationObtains
          interaction) := by
  let shared := framework.toFinitePartitionNonvanishingContext interaction
  have route :=
    framework
      |>.liu_sinclair_srivastava_source_derivation_makes_shared_route_applicable
        interaction source
  have sourceRealized := source
  rcases source with
    ⟨_uniquenessSetup, _decayCalculation, _extensionCalculation,
      _domainConstruction, _saw, _controls, _cancellation, _base, _step,
      nearby, graph, graphSetup, zeroUnpinned⟩
  let model := framework.finitePartitionNonvanishingModelAt interaction
  have baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0 :=
    ⟨graph, graphSetup, nearby, zeroUnpinned⟩
  exact
    shared
      |>.source_derivation_route_and_base_system_realize_source_structural_finite_partition_nonvanishing_explanation
        .correlationDecaySawTreePinnedSpinInduction
        (framework.LiuSinclairSrivastavaFinitePartitionDerivationObtains
          interaction)
        sourceRealized route baseSystem

theorem pinned_induction_establishes_shared_finite_partition_nonvanishing
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (base : framework.PinnedBaseCaseCalculation)
    (step : framework.PinnedInductionStepCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.EstablishedFinitePartitionNonvanishingAt
        (framework.finitePartitionNonvanishingModelAt interaction) :=
  framework.toFinitePartitionNonvanishingContext interaction
    |>.applicable_route_establishes_finite_partition_nonvanishing
      (framework.finitePartitionNonvanishingModelAt interaction)
        (framework.pinned_base_and_step_make_shared_nonvanishing_route_applicable
          saw domain controls cancellation base step interaction nearby)

/--
A graph with zero unpinned vertices is the actual finite base system required
by the direct shared endpoint.  Its pinned-graph setup and nearby interaction
remain paper-local inputs.
-/
theorem zero_unpinned_graph_realizes_shared_base_scope
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction)
    (graph : T.Graph)
    (setup : framework.IsingGraphSetupAt graph)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (zeroUnpinned : framework.unpinnedVertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.SelectedFiniteBaseScopeAt
        (framework.finitePartitionNonvanishingModelAt interaction) :=
  ⟨framework.finite_partition_model_retains_paper_selected_data interaction,
    graph, setup, nearby, zeroUnpinned⟩

/--
The pinned-vertex induction reaches the direct shared endpoint once the paper
also supplies an actual zero-unpinned finite graph at the nearby interaction.
-/
theorem
    pinned_induction_exhibits_nonvacuous_shared_finite_partition_nonvanishing
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (base : framework.PinnedBaseCaseCalculation)
    (step : framework.PinnedInductionStepCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (graph : T.Graph)
    (setup : framework.IsingGraphSetupAt graph)
    (zeroUnpinned : framework.unpinnedVertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.NonvacuousFinitePartitionNonvanishingAt
        (framework.finitePartitionNonvanishingModelAt interaction) :=
  framework.toFinitePartitionNonvanishingContext interaction
    |>.established_nonvanishing_and_base_system_exhibit_nonvacuous_finite_partition_nonvanishing
      (framework.finitePartitionNonvanishingModelAt interaction)
      (framework
        |>.pinned_induction_establishes_shared_finite_partition_nonvanishing
          saw domain controls cancellation base step interaction nearby)
      (framework.zero_unpinned_graph_realizes_shared_base_scope
        interaction graph setup nearby zeroUnpinned).2

theorem pinned_induction_realizes_every_shared_finite_nonvanishing_claim
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (base : framework.PinnedBaseCaseCalculation)
    (step : framework.PinnedInductionStepCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (graph : T.Graph)
    (setup : framework.IsingGraphSetupAt graph)
    (zeroUnpinned : framework.unpinnedVertexCount graph = 0) :
    ∀ claim,
      framework.toFinitePartitionNonvanishingContext interaction
        |>.FinitePartitionNonvanishingClaimHoldsAt
          (framework.finitePartitionNonvanishingModelAt interaction)
          claim :=
  framework.toFinitePartitionNonvanishingContext interaction
    |>.established_nonvanishing_realizes_every_shared_claim
      (framework.finitePartitionNonvanishingModelAt interaction)
      (framework.pinned_induction_establishes_shared_finite_partition_nonvanishing
        saw domain controls cancellation base step interaction nearby)
      (framework.zero_unpinned_graph_realizes_shared_base_scope
        interaction graph setup nearby zeroUnpinned).2

/--
The proof-free pinned Ising calculation is grounded by the finite model and
nearby interaction selected in equation (1) and Theorem 1.2, including an
inhabited zero-unpinned graph scope, before the pinned nonvanishing base case
or recurrence induction is supplied.
-/
theorem finite_ising_model_inputs_establish_theory_model_grounding
    (framework : FisherZeroFramework T)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (graph : T.Graph)
    (setup : framework.IsingGraphSetupAt graph)
    (zeroUnpinned : framework.unpinnedVertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.TheoryModelGroundingAt
        (framework.toFinitePartitionNonvanishingInterpretation interaction)
        ⟨framework.zeroFieldIsingDescription⟩
        ⟨framework.zeroFieldIsingDescription⟩
        (framework.finitePartitionNonvanishingModelAt interaction) := by
  let calculation :=
    framework.finitePartitionNonvanishingModelAt interaction
  have theoryUse :
      framework.toFinitePartitionNonvanishingInterpretation interaction
        |>.theoryUsesFinitePartitionModel
          ⟨framework.zeroFieldIsingDescription⟩ calculation :=
    ⟨rfl, nearby⟩
  have represents :
      framework.toFinitePartitionNonvanishingInterpretation interaction
        |>.finitePartitionModelRepresentsWorld
          calculation ⟨framework.zeroFieldIsingDescription⟩ :=
    ⟨rfl, nearby⟩
  exact
    framework.toFinitePartitionNonvanishingContext interaction
      |>.theory_model_inputs_establish_grounding
        (framework.toFinitePartitionNonvanishingInterpretation interaction)
          ⟨framework.zeroFieldIsingDescription⟩
            ⟨framework.zeroFieldIsingDescription⟩ calculation
              (framework.zero_unpinned_graph_realizes_shared_base_scope
                interaction graph setup nearby zeroUnpinned)
              theoryUse represents
                (fun _claim modelConclusion => modelConclusion)
                (fun _claim modelConclusion => modelConclusion)

theorem pinned_induction_establishes_theory_model_grounded_nonvanishing
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (base : framework.PinnedBaseCaseCalculation)
    (step : framework.PinnedInductionStepCalculation)
    (interaction : T.Interaction)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (graph : T.Graph)
    (setup : framework.IsingGraphSetupAt graph)
    (zeroUnpinned : framework.unpinnedVertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext interaction
      |>.TheoryModelGroundedFinitePartitionNonvanishingAt
        (framework.toFinitePartitionNonvanishingInterpretation interaction)
        ⟨framework.zeroFieldIsingDescription⟩
        ⟨framework.zeroFieldIsingDescription⟩
        (framework.finitePartitionNonvanishingModelAt interaction) := by
  have established :=
    framework.pinned_induction_establishes_shared_finite_partition_nonvanishing
      saw domain controls cancellation base step interaction nearby
  exact
    framework.toFinitePartitionNonvanishingContext interaction
      |>.established_nonvanishing_and_grounding_establish_grounded_nonvanishing
        (framework.toFinitePartitionNonvanishingInterpretation interaction)
        established
        (framework
          |>.finite_ising_model_inputs_establish_theory_model_grounding
            interaction nearby graph setup zeroUnpinned)

theorem grounded_pinned_induction_transfers_every_shared_finite_nonvanishing_claim
    (framework : FisherZeroFramework T)
    {interaction : T.Interaction}
    (graph : T.Graph)
    (setup : framework.IsingGraphSetupAt graph)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (zeroUnpinned : framework.unpinnedVertexCount graph = 0)
    (grounded :
      framework.toFinitePartitionNonvanishingContext interaction
        |>.TheoryModelGroundedFinitePartitionNonvanishingAt
          (framework.toFinitePartitionNonvanishingInterpretation interaction)
          ⟨framework.zeroFieldIsingDescription⟩
          ⟨framework.zeroFieldIsingDescription⟩
          (framework.finitePartitionNonvanishingModelAt interaction)) :
    ∀ claim,
      (framework.toFinitePartitionNonvanishingContext interaction
        |>.toTheoryModelContext
          (framework.toFinitePartitionNonvanishingInterpretation interaction)
        |>.theoryEntails
          (finitePartitionNonvanishingTheoryAt
            (⟨framework.zeroFieldIsingDescription⟩ :
              FisherZeroNonvanishingTheory T)
            (framework.finitePartitionNonvanishingModelAt interaction))
          claim ()) ∧
        (framework.toFinitePartitionNonvanishingContext interaction
        |>.toTheoryModelContext
          (framework.toFinitePartitionNonvanishingInterpretation interaction)
        |>.trueIn
          (finitePartitionNonvanishingWorldAt
            (⟨framework.zeroFieldIsingDescription⟩ :
              FisherZeroFiniteWorld T)
            (framework.finitePartitionNonvanishingModelAt interaction))
          claim ()) :=
  framework.toFinitePartitionNonvanishingContext interaction
    |>.grounded_nonvanishing_transfers_all_finite_claims grounded
      (framework.zero_unpinned_graph_realizes_shared_base_scope
        interaction graph setup nearby zeroUnpinned).2

theorem pinned_induction_establishes_uniform_fisher_zero_free_neighborhood
    (framework : FisherZeroFramework T)
    (saw : framework.SAWTreeRecurrenceResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : framework.PinnedCancellationCalculation)
    (base : framework.PinnedBaseCaseCalculation)
    (step : framework.PinnedInductionStepCalculation) :
    framework.FisherZeroFreeNeighborhood := by
  refine ⟨domain.1, ?_⟩
  intro interaction nearby graph setup
  have established :=
    framework.pinned_induction_establishes_shared_finite_partition_nonvanishing
      saw domain controls cancellation base step interaction nearby
  exact
    framework.toFinitePartitionNonvanishingContext interaction
      |>.established_nonvanishing_exposes_uniform_nonvanishing
        (framework.finitePartitionNonvanishingModelAt interaction)
        established
        graph setup nearby

theorem fisher_neighborhood_establishes_actual_pinned_ising_sum_nonvanishing
    (framework : FisherZeroFramework T)
    (result : framework.FisherZeroFreeNeighborhood)
    (interaction : T.Interaction) (graph : T.Graph)
    (nearby :
      framework.withinComplexRadius
        interaction framework.selectedRealInteraction
          framework.selectedRadius)
    (setup : framework.IsingGraphSetupAt graph) :
    (framework.finiteConfigurationGraphAt graph).pinnedIsingPartitionValue
      (framework.pinnedSpinAt graph)
      (framework.complexInteractionValue interaction) ≠ 0 :=
  result.2 interaction nearby graph setup

def BarvinokPatelRegtsApproximationBridge
    (framework : FisherZeroFramework T) : Prop :=
  framework.FisherZeroFreeNeighborhood →
    framework.ferromagneticInteraction framework.selectedRealInteraction →
      framework.deterministicPolynomialTimeApproximationAt
        framework.selectedAlgorithm framework.zeroFieldIsingDescription
          framework.selectedRealInteraction

theorem zero_free_neighborhood_and_external_algorithmic_bridge_give_approximation
    (framework : FisherZeroFramework T)
    (zeroFree : framework.FisherZeroFreeNeighborhood)
    (ferromagnetic :
      framework.ferromagneticInteraction framework.selectedRealInteraction)
    (bridge : framework.BarvinokPatelRegtsApproximationBridge) :
    framework.deterministicPolynomialTimeApproximationAt
      framework.selectedAlgorithm framework.zeroFieldIsingDescription
        framework.selectedRealInteraction :=
  bridge zeroFree ferromagnetic

def ScopeAssessment
    (framework : FisherZeroFramework T) : Prop :=
  framework.concernsFisherInteractionZeros
      framework.zeroFieldIsingDescription ∧
    ¬framework.concernsLeeYangFieldZeros framework.zeroFieldIsingDescription ∧
    ¬framework.establishesThermodynamicAnalyticity
      framework.zeroFieldIsingDescription ∧
    ¬framework.establishesPhaseTransition
      framework.zeroFieldIsingDescription ∧
    ¬framework.establishesZeroFreeImpliesCorrelationDecay
      framework.zeroFieldIsingDescription

theorem paper_scope_keeps_zero_freeness_distinct_from_phase_and_converse
    (framework : FisherZeroFramework T)
    (assessment : framework.ScopeAssessment) :
    framework.concernsFisherInteractionZeros
        framework.zeroFieldIsingDescription ∧
      ¬framework.concernsLeeYangFieldZeros
        framework.zeroFieldIsingDescription ∧
      ¬framework.establishesThermodynamicAnalyticity
        framework.zeroFieldIsingDescription ∧
      ¬framework.establishesPhaseTransition
        framework.zeroFieldIsingDescription ∧
      ¬framework.establishesZeroFreeImpliesCorrelationDecay
        framework.zeroFieldIsingDescription :=
  assessment

namespace Countermodels

open PhysicsLogic.Framework.FiniteBinaryConfigurationGraph

/-- The actual Ising source sum weights the two disagreeing configurations. -/
def SourceDisagreementWeightedSpinSumAvailable : Prop :=
  sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 / 2 : ℚ) = 3

/-- Replacing the source interaction weights by a bare spin count is false. -/
def SourceDisagreementWeightsErased : Prop :=
  sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 / 2 : ℚ) = 4

theorem ising_configuration_sum_is_not_unweighted_spin_count :
    SourceDisagreementWeightedSpinSumAvailable ∧
      ¬SourceDisagreementWeightsErased := by
  have value :=
    single_edge_ising_sum_retains_disagreement_weights_and_pinning.1
  refine ⟨value, ?_⟩
  intro collapsed
  change
    sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 / 2 : ℚ) = 4
      at collapsed
  rw [value] at collapsed
  norm_num at collapsed

/-- The source pinning changes both the configuration set and its sum. -/
def SourcePinnedSpinConfigurationSumAvailable : Prop :=
  sourceSingleEdgeGraph.pinnedIsingPartitionValue
    sourceSingleEdgeFirstSpinPinned (1 / 2 : ℚ) = 3 / 2

/-- Dropping a prescribed spin does not preserve the source partition value. -/
def SourcePinnedSpinRestrictionErased : Prop :=
  sourceSingleEdgeGraph.pinnedIsingPartitionValue
      sourceSingleEdgeFirstSpinPinned (1 / 2 : ℚ) =
    sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 / 2 : ℚ)

theorem pinned_ising_configuration_sum_is_not_unpinned_sum :
    SourcePinnedSpinConfigurationSumAvailable ∧
      ¬SourcePinnedSpinRestrictionErased := by
  have values := single_edge_ising_sum_retains_disagreement_weights_and_pinning
  refine ⟨values.2.1, ?_⟩
  intro collapsed
  have impossible : (3 / 2 : ℚ) = 3 := by
    simpa [SourcePinnedSpinRestrictionErased, values.1, values.2.1]
      using collapsed
  norm_num at impossible

/-- The unpinned zero-interaction sum still contains aligned configurations. -/
def SourceUnpinnedZeroInteractionNonvanishing : Prop :=
  sourceSingleEdgeGraph.unpinnedIsingPartitionValue (0 : ℚ) ≠ 0

/-- Opposite prescribed spins instead force a zero-weight disagreeing edge. -/
def SourceOppositelyPinnedZeroInteractionNonvanishing : Prop :=
  sourceSingleEdgeGraph.pinnedIsingPartitionValue
    sourceSingleEdgeOppositeSpinsPinned (0 : ℚ) ≠ 0

theorem unpinned_configuration_sum_does_not_imply_arbitrary_pinned_nonvanishing :
    SourceUnpinnedZeroInteractionNonvanishing ∧
      ¬SourceOppositelyPinnedZeroInteractionNonvanishing := by
  have witness :=
    single_edge_unpinned_nonvanishing_does_not_imply_pinned_nonvanishing
  exact ⟨witness.1, fun nonzero => nonzero witness.2⟩

/-- One nonzero pinned term does not prevent cancellation after unpinning. -/
def SourceOppositelyPinnedNegativeInteractionNonvanishing : Prop :=
  sourceSingleEdgeGraph.pinnedIsingPartitionValue
    sourceSingleEdgeOppositeSpinsPinned (-1 : ℚ) ≠ 0

/-- The corresponding unpinned source interaction polynomial vanishes. -/
def SourceUnpinnedNegativeInteractionNonvanishing : Prop :=
  sourceSingleEdgeGraph.unpinnedIsingPartitionValue (-1 : ℚ) ≠ 0

theorem nonzero_pinned_configuration_does_not_prevent_unpinned_cancellation :
    SourceOppositelyPinnedNegativeInteractionNonvanishing ∧
      ¬SourceUnpinnedNegativeInteractionNonvanishing := by
  have witness :=
    single_edge_nonzero_pinned_term_does_not_prevent_unpinned_cancellation
  exact ⟨witness.1, fun nonzero => nonzero witness.2⟩

structure ReducedIsingContractionReadout where
  maximumDegree : Nat
  interactionNumerator : Nat
  interactionDenominator : Nat
  realContractionPercent : Nat
  realDerivativePercent : Nat
  complexRadiusUnits : Nat
  nearbyInteractionDistanceUnits : Nat
  nearbyDerivativePercent : Nat

def ReducedIsingContractionReadout.HasTreeUniquenessAndRealDecay
    (readout : ReducedIsingContractionReadout) : Prop :=
  2 < readout.maximumDegree ∧
    0 < readout.interactionDenominator ∧
      (readout.maximumDegree - 2) * readout.interactionDenominator <
        readout.maximumDegree * readout.interactionNumerator ∧
          (readout.maximumDegree - 2) * readout.interactionNumerator <
            readout.maximumDegree * readout.interactionDenominator ∧
              readout.realDerivativePercent ≤ readout.realContractionPercent ∧
                readout.realContractionPercent < 100

def ReducedIsingContractionReadout.HasComplexContractionExtension
    (readout : ReducedIsingContractionReadout) : Prop :=
  0 < readout.complexRadiusUnits ∧
    0 < readout.nearbyInteractionDistanceUnits ∧
      readout.nearbyInteractionDistanceUnits < readout.complexRadiusUnits ∧
        readout.nearbyDerivativePercent ≤ readout.realContractionPercent

def uniquenessWithoutComplexExtension : ReducedIsingContractionReadout where
  maximumDegree := 3
  interactionNumerator := 1
  interactionDenominator := 1
  realContractionPercent := 50
  realDerivativePercent := 0
  complexRadiusUnits := 2
  nearbyInteractionDistanceUnits := 1
  nearbyDerivativePercent := 100

theorem real_uniqueness_and_decay_do_not_supply_complex_extension :
    uniquenessWithoutComplexExtension.HasTreeUniquenessAndRealDecay ∧
      ¬uniquenessWithoutComplexExtension.HasComplexContractionExtension := by
  simp [ReducedIsingContractionReadout.HasTreeUniquenessAndRealDecay,
    ReducedIsingContractionReadout.HasComplexContractionExtension,
    uniquenessWithoutComplexExtension]

structure ReducedPinnedCancellationReadout where
  parentUnpinnedVertexCount : Nat
  childUnpinnedVertexCount : Nat
  plusContribution : Int
  minusContribution : Int
  pinnedRatio : Int
  parentPartitionValue : Int

def ReducedPinnedCancellationReadout.HasNonzeroPinnedSplit
    (readout : ReducedPinnedCancellationReadout) : Prop :=
  readout.parentUnpinnedVertexCount =
      readout.childUnpinnedVertexCount + 1 ∧
    readout.plusContribution ≠ 0 ∧
      readout.minusContribution ≠ 0 ∧
        readout.pinnedRatio * readout.minusContribution =
          readout.plusContribution ∧
            readout.parentPartitionValue =
              readout.plusContribution + readout.minusContribution

def ReducedPinnedCancellationReadout.AvoidsParentCancellation
    (readout : ReducedPinnedCancellationReadout) : Prop :=
  readout.pinnedRatio ≠ -1 ∧ readout.parentPartitionValue ≠ 0

def cancellationModel : ReducedPinnedCancellationReadout where
  parentUnpinnedVertexCount := 1
  childUnpinnedVertexCount := 0
  plusContribution := 1
  minusContribution := -1
  pinnedRatio := -1
  parentPartitionValue := 0

theorem nonzero_pinned_contributions_do_not_exclude_parent_cancellation :
    cancellationModel.HasNonzeroPinnedSplit ∧
      ¬cancellationModel.AvoidsParentCancellation := by
  simp [ReducedPinnedCancellationReadout.HasNonzeroPinnedSplit,
    ReducedPinnedCancellationReadout.AvoidsParentCancellation,
    cancellationModel]

structure ReducedSawRecurrenceReadout where
  maximumDegree : Nat
  internalEffectiveArity : Nat
  finalEffectiveArity : Nat
  initialRatio : Int
  domainLowerBound : Int
  domainUpperBound : Int
  internalOutput : Int
  finalOutput : Int

def ReducedSawRecurrenceReadout.HasInternalDomainClosure
    (readout : ReducedSawRecurrenceReadout) : Prop :=
  2 < readout.maximumDegree ∧
    0 < readout.internalEffectiveArity ∧
      readout.internalEffectiveArity + 1 = readout.maximumDegree ∧
        readout.initialRatio = 1 ∧
          -1 < readout.domainLowerBound ∧
            readout.domainLowerBound < readout.internalOutput ∧
              readout.internalOutput < readout.domainUpperBound

def ReducedSawRecurrenceReadout.HasFinalCancellationExclusion
    (readout : ReducedSawRecurrenceReadout) : Prop :=
  readout.finalEffectiveArity = readout.maximumDegree ∧
    readout.finalOutput ≠ -1

def internalClosureWithoutFinalExclusion : ReducedSawRecurrenceReadout where
  maximumDegree := 3
  internalEffectiveArity := 2
  finalEffectiveArity := 3
  initialRatio := 1
  domainLowerBound := 0
  domainUpperBound := 2
  internalOutput := 1
  finalOutput := -1

theorem internal_domain_closure_does_not_supply_final_exclusion :
    internalClosureWithoutFinalExclusion.HasInternalDomainClosure ∧
      ¬internalClosureWithoutFinalExclusion.HasFinalCancellationExclusion := by
  simp [ReducedSawRecurrenceReadout.HasInternalDomainClosure,
    ReducedSawRecurrenceReadout.HasFinalCancellationExclusion,
    internalClosureWithoutFinalExclusion]

structure ReducedFisherScopeReadout where
  maximumDegree : Nat
  complexRadiusUnits : Nat
  nearbyInteractionDistanceUnits : Nat
  admissiblePinnedGraphCount : Nat
  nonzeroPinnedPartitionCount : Nat
  correlationDecayConverseCount : Nat
  thermodynamicFamilyCount : Nat
  phaseTransitionWitnessCount : Nat
  interpolationBridgeCount : Nat
  approximationAlgorithmCount : Nat

def ReducedFisherScopeReadout.HasFiniteFisherZeroFreeNeighborhood
    (readout : ReducedFisherScopeReadout) : Prop :=
  2 < readout.maximumDegree ∧
    0 < readout.complexRadiusUnits ∧
      readout.nearbyInteractionDistanceUnits < readout.complexRadiusUnits ∧
        0 < readout.admissiblePinnedGraphCount ∧
          readout.nonzeroPinnedPartitionCount =
            readout.admissiblePinnedGraphCount

def ReducedFisherScopeReadout.HasZeroFreeToCorrelationDecayConverse
    (readout : ReducedFisherScopeReadout) : Prop :=
  0 < readout.correlationDecayConverseCount

def ReducedFisherScopeReadout.HasDeterministicApproximation
    (readout : ReducedFisherScopeReadout) : Prop :=
  0 < readout.interpolationBridgeCount ∧
    0 < readout.approximationAlgorithmCount

def zeroFreeWithoutConverse : ReducedFisherScopeReadout where
  maximumDegree := 3
  complexRadiusUnits := 2
  nearbyInteractionDistanceUnits := 1
  admissiblePinnedGraphCount := 1
  nonzeroPinnedPartitionCount := 1
  correlationDecayConverseCount := 0
  thermodynamicFamilyCount := 0
  phaseTransitionWitnessCount := 0
  interpolationBridgeCount := 0
  approximationAlgorithmCount := 0

theorem zero_free_result_does_not_establish_correlation_decay_converse :
    zeroFreeWithoutConverse.HasFiniteFisherZeroFreeNeighborhood ∧
      zeroFreeWithoutConverse.thermodynamicFamilyCount = 0 ∧
        zeroFreeWithoutConverse.phaseTransitionWitnessCount = 0 ∧
          ¬zeroFreeWithoutConverse.HasZeroFreeToCorrelationDecayConverse := by
  simp [ReducedFisherScopeReadout.HasFiniteFisherZeroFreeNeighborhood,
    ReducedFisherScopeReadout.HasZeroFreeToCorrelationDecayConverse,
    zeroFreeWithoutConverse]

theorem zero_free_result_alone_does_not_supply_an_approximation_algorithm :
    zeroFreeWithoutConverse.HasFiniteFisherZeroFreeNeighborhood ∧
      ¬zeroFreeWithoutConverse.HasDeterministicApproximation := by
  simp [ReducedFisherScopeReadout.HasFiniteFisherZeroFreeNeighborhood,
    ReducedFisherScopeReadout.HasDeterministicApproximation,
    zeroFreeWithoutConverse]

end Countermodels

end FisherZeroFramework

end PhysicsLogic.Papers.LiuSinclairSrivastava2018
