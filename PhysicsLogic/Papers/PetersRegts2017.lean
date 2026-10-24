import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.FinitePartitionNonvanishing

/-!
# Formal Logic of Peters and Regts 2017

This module parses the proof that the hard-core partition function is
nonvanishing on a complex domain containing the real uniqueness interval for
every graph of bounded maximum degree.

The explicit derivative estimates, complex-analytic extension, convexity
argument, occupation-ratio recurrence, and parabolic-bifurcation input remain
named proposition-valued hypotheses. Lean checks how those outputs compose,
including the induction on graph size, the separate treatment of the final
root vertex, the univariate exhaustion argument, and the paper's multivariate
limitation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PetersRegts2017

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe u

structure HardCoreZeroTypes where
  Description : Type u
  Regime : Type u
  Graph : Type u
  Vertex : Type u
  Activity : Type u
  Assignment : Type u
  Margin : Type u
  Radius : Type u
  Domain : Type u
  Coordinate : Type u
  Recurrence : Type u
  Algorithm : Type u

structure HardCoreNonvanishingTheory (T : HardCoreZeroTypes) where
  description : T.Description

structure HardCoreFiniteWorld (T : HardCoreZeroTypes) where
  description : T.Description

/--
Paper-local semantic vocabulary. It contains physical data and Prop-valued
relations only; no unresolved theorem or desired conclusion is stored as a
proof field.
-/
structure HardCoreZeroFramework (T : HardCoreZeroTypes) where
  hardCoreDescription : T.Description
  regularTreeDescription : T.Description
  belowTreeThresholdRegime : T.Regime
  selectedDegree : Nat
  selectedRealActivity : T.Activity
  selectedMargin : T.Margin
  selectedRadius : T.Radius
  selectedDomain : T.Domain
  selectedCoordinate : T.Coordinate
  selectedRecurrence : T.Recurrence
  selectedAlgorithm : T.Algorithm

  descriptionValidAt : T.Description → T.Regime → Prop
  hardCoreModelOn : T.Graph → Prop
  connectedGraph : T.Graph → Prop
  vertexCount : T.Graph → Nat
  finiteConfigurationGraphAt :
    (graph : T.Graph) → FiniteBinaryConfigurationGraph (vertexCount graph)
  complexActivityAt :
    (graph : T.Graph) → T.Assignment → Fin (vertexCount graph) → ℂ
  complexActivityValue : T.Activity → ℂ
  vertexBelongsTo : T.Vertex → T.Graph → Prop

  constantAssignment : T.Activity → T.Assignment
  multivariateAssignmentOn : T.Assignment → T.Graph → Prop
  realActivity : T.Activity → Prop
  nonnegativeActivity : T.Activity → Prop
  positiveMargin : T.Margin → Prop
  positiveRadius : T.Radius → Prop
  belowTreeThreshold : Nat → T.Margin → T.Activity → Prop
  insideComplexTube :
    Nat → T.Margin → T.Radius → T.Activity → Prop
  assignmentInsideComplexTube :
    Nat → T.Margin → T.Radius → T.Graph → T.Assignment → Prop

  regularTreeUniqueGibbsRegime :
    T.Description → Nat → T.Activity → Prop
  treeRatioIteratesBy :
    T.Recurrence → Nat → T.Activity → Prop
  treeMapHasAttractingFixedPoint :
    T.Recurrence → Nat → T.Activity → Prop
  regularTreePartitionNonzeroAt :
    Nat → T.Activity → Prop
  regularTreeZerosArbitrarilyNearThreshold :
    Nat → Prop

  fundamentalPartitionSplitAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  occupationRatioDefinedAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  occupationRatioAvoidsCancellationAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  partitionNonzeroIffRatioAvoidsCancellationAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  recursiveSubpartitionsNonzeroAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  recurrenceRepresentsOccupationRatioAt :
    T.Recurrence → T.Graph → T.Vertex → T.Assignment → Prop
  internalRecurrenceArityAtMost : T.Recurrence → Nat → Prop
  finalRootArityAtMost : T.Recurrence → Nat → Prop

  smallMagnitudeAndAngleAt :
    Nat → T.Margin → T.Graph → T.Assignment → Prop
  angularRatioMagnitudeControlledAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  angularRatioHasPositiveRealPartAt :
    T.Graph → T.Vertex → T.Assignment → Prop
  finalAngularBoundExcludesCancellationAt :
    T.Graph → T.Vertex → T.Assignment → Prop

  coordinateUsesDoubleLog : T.Coordinate → Prop
  coordinateDefinedNearNonnegativeAxis : T.Coordinate → Prop
  coordinateNormalizesParabolicEndpoint :
    T.Coordinate → T.Recurrence → Nat → Prop
  conjugatedDerivativeUniformlyContracts :
    T.Coordinate → T.Recurrence → Nat → T.Margin → Prop
  complexContractionExtendsToTube :
    T.Coordinate → T.Recurrence → Nat → T.Margin → T.Radius → Prop
  exponentialImageConvex : T.Domain → T.Coordinate → Prop
  symmetricMultivariateReductionValid :
    T.Domain → T.Coordinate → T.Recurrence → Nat → Prop
  domainContainsTransformedPositiveInterval :
    T.Domain → T.Coordinate → Nat → Prop
  domainAvoidsCancellation : T.Domain → T.Coordinate → Prop
  internalRecurrencePreservesDomain :
    T.Domain → T.Coordinate → T.Recurrence → Nat → T.Margin →
      T.Radius → Prop
  finalRootRecurrenceAvoidsCancellation :
    T.Domain → T.Coordinate → T.Recurrence → Nat → T.Margin →
      T.Radius → Prop

  openComplexDomain : T.Domain → Prop
  domainContainsStrictThresholdInterval : T.Domain → Nat → Prop
  activityBelongsToDomain : T.Activity → T.Domain → Prop
  literalMultivariateProductDomainZeroFree : T.Domain → Nat → Prop
  multivariateProductDomainCounterexample : T.Domain → Nat → Prop

  deterministicPolynomialTimeApproximationAt :
    T.Algorithm → T.Description → T.Activity → Prop

  concernsHardCorePartitionZeros : T.Description → Prop
  establishesThermodynamicAnalyticity : T.Description → Prop
  establishesThermodynamicPhaseTransition : T.Description → Prop
  establishesZeroFreeImpliesCorrelationDecay : T.Description → Prop
  establishesClosedThresholdEndpoint : T.Description → Prop

namespace HardCoreZeroFramework

variable {T : HardCoreZeroTypes}

/-- The paper's actual multivariate independent-set partition polynomial. -/
def partitionValueAt
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (assignment : T.Assignment) : ℂ :=
  (framework.finiteConfigurationGraphAt graph).hardCorePartitionValue
    (framework.complexActivityAt graph assignment)

/-- Nonvanishing refers to the source independent-set sum, not a free label. -/
def partitionNonzeroAt
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (assignment : T.Assignment) : Prop :=
  framework.partitionValueAt graph assignment ≠ 0

theorem partition_nonvanishing_is_exactly_independent_set_sum_nonvanishing
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (assignment : T.Assignment) :
    framework.partitionNonzeroAt graph assignment ↔
      (framework.finiteConfigurationGraphAt graph).hardCorePartitionValue
          (framework.complexActivityAt graph assignment) ≠ 0 :=
  Iff.rfl

/-- Graph simplicity refers to the edge encoding used in the partition sum. -/
def simpleGraph
    (framework : HardCoreZeroFramework T) (graph : T.Graph) : Prop :=
  (framework.finiteConfigurationGraphAt graph).hasSimpleEdgeEncoding

/-- Bounded degree counts the actual edges of the selected finite graph. -/
def maximumDegreeAtMost
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (degree : Nat) : Prop :=
  (framework.finiteConfigurationGraphAt graph).maximumDegreeAtMost degree

/-- A univariate assignment assigns the same complex activity at every site. -/
def ConstantAssignmentRepresentsActivityAt
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (activity : T.Activity) : Prop :=
  ∀ vertex,
    framework.complexActivityAt graph (framework.constantAssignment activity)
        vertex =
      framework.complexActivityValue activity

theorem constant_assignment_specializes_the_independence_polynomial
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (activity : T.Activity)
    (constantAssignment :
      framework.ConstantAssignmentRepresentsActivityAt graph activity) :
    framework.partitionValueAt graph (framework.constantAssignment activity) =
      (framework.finiteConfigurationGraphAt graph).hardCorePartitionValue
        (fun _ => framework.complexActivityValue activity) := by
  unfold partitionValueAt
  congr 1
  funext vertex
  exact constantAssignment vertex

def toValidityContext
    (framework : HardCoreZeroFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.descriptionValidAt

def GraphSetupAt
    (framework : HardCoreZeroFramework T) (graph : T.Graph) : Prop :=
  framework.hardCoreModelOn graph ∧
    framework.simpleGraph graph ∧
    framework.maximumDegreeAtMost graph framework.selectedDegree ∧
      ∀ activity, framework.ConstantAssignmentRepresentsActivityAt graph activity

theorem graph_setup_retains_actual_edges_degree_and_constant_activity
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (setup : framework.GraphSetupAt graph) :
    (framework.finiteConfigurationGraphAt graph).hasSimpleEdgeEncoding ∧
      (framework.finiteConfigurationGraphAt graph).maximumDegreeAtMost
          framework.selectedDegree ∧
        ∀ activity,
          framework.ConstantAssignmentRepresentsActivityAt graph activity :=
  ⟨setup.2.1, setup.2.2.1, setup.2.2.2⟩

def ThresholdSetup
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.selectedDegree ≥ 3 ∧
    framework.positiveMargin framework.selectedMargin ∧
    framework.realActivity framework.selectedRealActivity ∧
    framework.nonnegativeActivity framework.selectedRealActivity ∧
    framework.belowTreeThreshold framework.selectedDegree
      framework.selectedMargin framework.selectedRealActivity ∧
    framework.regularTreeUniqueGibbsRegime
      framework.regularTreeDescription framework.selectedDegree
        framework.selectedRealActivity ∧
    framework.toValidityContext.validAt
      framework.hardCoreDescription framework.belowTreeThresholdRegime

theorem threshold_setup_realizes_regime_validity
    (framework : HardCoreZeroFramework T)
    (setup : framework.ThresholdSetup) :
    framework.toValidityContext.validAt
      framework.hardCoreDescription framework.belowTreeThresholdRegime :=
  setup.2.2.2.2.2.2

def RatioIdentityCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ graph vertex assignment,
    framework.GraphSetupAt graph →
      framework.vertexBelongsTo vertex graph →
        framework.fundamentalPartitionSplitAt graph vertex assignment ∧
          framework.partitionNonzeroIffRatioAvoidsCancellationAt
            graph vertex assignment

def RatioIdentityResult
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (vertex : T.Vertex)
    (assignment : T.Assignment) : Prop :=
  framework.fundamentalPartitionSplitAt graph vertex assignment ∧
    framework.partitionNonzeroIffRatioAvoidsCancellationAt
      graph vertex assignment

theorem fundamental_recurrence_identifies_the_cancellation_value
    (framework : HardCoreZeroFramework T)
    (calculation : framework.RatioIdentityCalculation)
    (graph : T.Graph) (vertex : T.Vertex)
    (assignment : T.Assignment)
    (graphSetup : framework.GraphSetupAt graph)
    (vertexInGraph : framework.vertexBelongsTo vertex graph) :
    framework.RatioIdentityResult graph vertex assignment :=
  calculation graph vertex assignment graphSetup vertexInGraph

def AngularInvariantCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ graph vertex assignment,
    framework.GraphSetupAt graph →
      framework.vertexBelongsTo vertex graph →
        framework.smallMagnitudeAndAngleAt
          framework.selectedDegree framework.selectedMargin graph assignment →
          framework.angularRatioMagnitudeControlledAt
              graph vertex assignment ∧
            framework.angularRatioHasPositiveRealPartAt
              graph vertex assignment

def AngularFinalCancellationCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ graph vertex assignment,
    framework.GraphSetupAt graph →
      framework.vertexBelongsTo vertex graph →
        framework.fundamentalPartitionSplitAt graph vertex assignment →
          framework.angularRatioMagnitudeControlledAt graph vertex assignment →
            framework.angularRatioHasPositiveRealPartAt graph vertex assignment →
              framework.finalAngularBoundExcludesCancellationAt
                  graph vertex assignment →
                framework.partitionNonzeroAt graph assignment

def AngularFinalBoundCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ graph vertex assignment,
    framework.GraphSetupAt graph →
      framework.vertexBelongsTo vertex graph →
        framework.smallMagnitudeAndAngleAt
          framework.selectedDegree framework.selectedMargin graph assignment →
          framework.finalAngularBoundExcludesCancellationAt
            graph vertex assignment

def AngularZeroFreeResult
    (framework : HardCoreZeroFramework T)
    (graph : T.Graph) (assignment : T.Assignment) : Prop :=
  framework.partitionNonzeroAt graph assignment

theorem angular_ratio_induction_gives_the_warmup_zero_free_region
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (invariant : framework.AngularInvariantCalculation)
    (finalBound : framework.AngularFinalBoundCalculation)
    (cancellation : framework.AngularFinalCancellationCalculation)
    (graph : T.Graph) (vertex : T.Vertex)
    (assignment : T.Assignment)
    (graphSetup : framework.GraphSetupAt graph)
    (vertexInGraph : framework.vertexBelongsTo vertex graph)
    (angularSetup :
      framework.smallMagnitudeAndAngleAt
        framework.selectedDegree framework.selectedMargin graph assignment) :
    framework.AngularZeroFreeResult graph assignment := by
  have identity :=
    framework.fundamental_recurrence_identifies_the_cancellation_value
      ratioIdentity graph vertex assignment graphSetup vertexInGraph
  have controlled :=
    invariant graph vertex assignment graphSetup vertexInGraph angularSetup
  exact
    cancellation graph vertex assignment graphSetup vertexInGraph
      identity.1 controlled.1 controlled.2
        (finalBound graph vertex assignment graphSetup vertexInGraph
          angularSetup)

def RegularTreeDynamicsCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.ThresholdSetup →
    framework.treeRatioIteratesBy framework.selectedRecurrence
        framework.selectedDegree framework.selectedRealActivity ∧
      framework.treeMapHasAttractingFixedPoint framework.selectedRecurrence
        framework.selectedDegree framework.selectedRealActivity ∧
      framework.regularTreePartitionNonzeroAt framework.selectedDegree
        framework.selectedRealActivity

def RegularTreeDynamicsResult
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.treeRatioIteratesBy framework.selectedRecurrence
      framework.selectedDegree framework.selectedRealActivity ∧
    framework.treeMapHasAttractingFixedPoint framework.selectedRecurrence
      framework.selectedDegree framework.selectedRealActivity ∧
    framework.regularTreePartitionNonzeroAt framework.selectedDegree
      framework.selectedRealActivity

theorem attracting_tree_dynamics_gives_regular_tree_nonvanishing
    (framework : HardCoreZeroFramework T)
    (setup : framework.ThresholdSetup)
    (calculation : framework.RegularTreeDynamicsCalculation) :
    framework.RegularTreeDynamicsResult := by
  have _regimeValidity :=
    framework.threshold_setup_realizes_regime_validity setup
  exact calculation setup

def ParabolicBifurcationInput
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.treeMapHasAttractingFixedPoint framework.selectedRecurrence
    framework.selectedDegree framework.selectedRealActivity

def BoundaryZeroCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.RegularTreeDynamicsResult →
    framework.ParabolicBifurcationInput →
      framework.regularTreeZerosArbitrarilyNearThreshold
        framework.selectedDegree

theorem parabolic_bifurcation_makes_the_threshold_bound_optimal
    (framework : HardCoreZeroFramework T)
    (treeResult : framework.RegularTreeDynamicsResult)
    (bifurcationInput : framework.ParabolicBifurcationInput)
    (calculation : framework.BoundaryZeroCalculation) :
    framework.regularTreeZerosArbitrarilyNearThreshold
      framework.selectedDegree :=
  calculation treeResult bifurcationInput

def CoordinateSelectionCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.ThresholdSetup →
    framework.coordinateUsesDoubleLog framework.selectedCoordinate ∧
      framework.coordinateDefinedNearNonnegativeAxis
        framework.selectedCoordinate ∧
      framework.coordinateNormalizesParabolicEndpoint
        framework.selectedCoordinate framework.selectedRecurrence
          framework.selectedDegree

def CoordinateSelectionResult
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.coordinateUsesDoubleLog framework.selectedCoordinate ∧
    framework.coordinateDefinedNearNonnegativeAxis
      framework.selectedCoordinate ∧
    framework.coordinateNormalizesParabolicEndpoint
      framework.selectedCoordinate framework.selectedRecurrence
        framework.selectedDegree

theorem threshold_setup_and_coordinate_selection_yield_coordinate_result
    (framework : HardCoreZeroFramework T)
    (setup : framework.ThresholdSetup)
    (selection : framework.CoordinateSelectionCalculation) :
    framework.CoordinateSelectionResult :=
  selection setup

def UniformContractionCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.CoordinateSelectionResult →
    framework.conjugatedDerivativeUniformlyContracts
      framework.selectedCoordinate framework.selectedRecurrence
        framework.selectedDegree framework.selectedMargin

def UniformContractionResult
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.CoordinateSelectionResult ∧
    framework.conjugatedDerivativeUniformlyContracts
      framework.selectedCoordinate framework.selectedRecurrence
        framework.selectedDegree framework.selectedMargin

theorem coordinate_result_and_contraction_yield_uniform_contraction
    (framework : HardCoreZeroFramework T)
    (coordinate : framework.CoordinateSelectionResult)
    (contraction : framework.UniformContractionCalculation) :
    framework.UniformContractionResult :=
  ⟨coordinate, contraction coordinate⟩

theorem explicit_double_log_coordinate_yields_uniform_real_contraction
    (framework : HardCoreZeroFramework T)
    (setup : framework.ThresholdSetup)
    (selection : framework.CoordinateSelectionCalculation)
    (contraction : framework.UniformContractionCalculation) :
    framework.UniformContractionResult :=
  framework.coordinate_result_and_contraction_yield_uniform_contraction
    (framework.threshold_setup_and_coordinate_selection_yield_coordinate_result
      setup selection)
    contraction

def ComplexInvariantDomainConstruction
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.UniformContractionResult →
    framework.positiveRadius framework.selectedRadius ∧
      framework.complexContractionExtendsToTube
          framework.selectedCoordinate framework.selectedRecurrence
            framework.selectedDegree framework.selectedMargin
              framework.selectedRadius ∧
      framework.exponentialImageConvex
          framework.selectedDomain framework.selectedCoordinate ∧
      framework.symmetricMultivariateReductionValid
          framework.selectedDomain framework.selectedCoordinate
            framework.selectedRecurrence framework.selectedDegree ∧
      framework.domainContainsTransformedPositiveInterval
          framework.selectedDomain framework.selectedCoordinate
            framework.selectedDegree ∧
      framework.domainAvoidsCancellation
          framework.selectedDomain framework.selectedCoordinate ∧
      framework.internalRecurrencePreservesDomain
          framework.selectedDomain framework.selectedCoordinate
            framework.selectedRecurrence
              (framework.selectedDegree - 1) framework.selectedMargin
                framework.selectedRadius ∧
      framework.finalRootRecurrenceAvoidsCancellation
          framework.selectedDomain framework.selectedCoordinate
            framework.selectedRecurrence framework.selectedDegree
              framework.selectedMargin framework.selectedRadius

def ComplexInvariantDomainResult
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.positiveRadius framework.selectedRadius ∧
    framework.exponentialImageConvex
        framework.selectedDomain framework.selectedCoordinate ∧
    framework.symmetricMultivariateReductionValid
        framework.selectedDomain framework.selectedCoordinate
          framework.selectedRecurrence framework.selectedDegree ∧
    framework.domainContainsTransformedPositiveInterval
        framework.selectedDomain framework.selectedCoordinate
          framework.selectedDegree ∧
    framework.domainAvoidsCancellation
        framework.selectedDomain framework.selectedCoordinate ∧
    framework.internalRecurrencePreservesDomain
        framework.selectedDomain framework.selectedCoordinate
          framework.selectedRecurrence (framework.selectedDegree - 1)
            framework.selectedMargin framework.selectedRadius ∧
    framework.finalRootRecurrenceAvoidsCancellation
        framework.selectedDomain framework.selectedCoordinate
          framework.selectedRecurrence framework.selectedDegree
            framework.selectedMargin framework.selectedRadius

theorem real_contraction_extends_to_a_multivariate_invariant_domain
    (framework : HardCoreZeroFramework T)
    (contraction : framework.UniformContractionResult)
    (construction : framework.ComplexInvariantDomainConstruction) :
    framework.ComplexInvariantDomainResult := by
  have built := construction contraction
  exact
    ⟨built.1, built.2.2.1, built.2.2.2.1, built.2.2.2.2.1,
      built.2.2.2.2.2.1, built.2.2.2.2.2.2.1,
      built.2.2.2.2.2.2.2⟩

def WeitzOccupationRatioCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.internalRecurrenceArityAtMost framework.selectedRecurrence
      (framework.selectedDegree - 1) ∧
    framework.finalRootArityAtMost framework.selectedRecurrence
      framework.selectedDegree ∧
      ∀ graph vertex assignment,
        framework.GraphSetupAt graph →
          framework.vertexBelongsTo vertex graph →
            framework.recursiveSubpartitionsNonzeroAt
                graph vertex assignment →
              framework.occupationRatioDefinedAt graph vertex assignment ∧
                framework.recurrenceRepresentsOccupationRatioAt
                  framework.selectedRecurrence graph vertex assignment

def WeitzOccupationRatioResult
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.internalRecurrenceArityAtMost framework.selectedRecurrence
      (framework.selectedDegree - 1) ∧
    framework.finalRootArityAtMost framework.selectedRecurrence
      framework.selectedDegree ∧
    ∀ graph vertex assignment,
      framework.GraphSetupAt graph →
        framework.vertexBelongsTo vertex graph →
          framework.recursiveSubpartitionsNonzeroAt
              graph vertex assignment →
            framework.occupationRatioDefinedAt graph vertex assignment ∧
              framework.recurrenceRepresentsOccupationRatioAt
                framework.selectedRecurrence graph vertex assignment

theorem telescoping_subgraph_ratios_supply_the_weitz_recurrence
    (framework : HardCoreZeroFramework T)
    (calculation : framework.WeitzOccupationRatioCalculation) :
    framework.WeitzOccupationRatioResult :=
  calculation

def RecurrenceDomainControlsOccupationRatio
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ graph vertex assignment,
    framework.GraphSetupAt graph →
      framework.vertexBelongsTo vertex graph →
        framework.assignmentInsideComplexTube framework.selectedDegree
            framework.selectedMargin framework.selectedRadius graph
              assignment →
          framework.recurrenceRepresentsOccupationRatioAt
              framework.selectedRecurrence graph vertex assignment →
            framework.recursiveSubpartitionsNonzeroAt
                graph vertex assignment →
              framework.internalRecurrencePreservesDomain
                  framework.selectedDomain framework.selectedCoordinate
                    framework.selectedRecurrence
                      (framework.selectedDegree - 1)
                        framework.selectedMargin framework.selectedRadius →
                framework.finalRootRecurrenceAvoidsCancellation
                    framework.selectedDomain framework.selectedCoordinate
                      framework.selectedRecurrence framework.selectedDegree
                        framework.selectedMargin framework.selectedRadius →
                  framework.occupationRatioAvoidsCancellationAt
                    graph vertex assignment

def PartitionCancellationCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ graph vertex assignment,
    framework.GraphSetupAt graph →
      framework.vertexBelongsTo vertex graph →
        framework.fundamentalPartitionSplitAt graph vertex assignment →
          framework.recursiveSubpartitionsNonzeroAt
              graph vertex assignment →
            framework.occupationRatioAvoidsCancellationAt
                graph vertex assignment →
              framework.partitionNonzeroAt graph assignment

def NonzeroForGraphsUpTo
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment) (bound : Nat) : Prop :=
  ∀ graph,
    framework.GraphSetupAt graph →
      framework.multivariateAssignmentOn assignment graph →
        framework.assignmentInsideComplexTube framework.selectedDegree
            framework.selectedMargin framework.selectedRadius graph assignment →
          framework.vertexCount graph ≤ bound →
            framework.partitionNonzeroAt graph assignment

def EmptyGraphBaseCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  ∀ assignment,
    framework.NonzeroForGraphsUpTo assignment 0

def VertexSubsetInductionStepCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.RatioIdentityCalculation →
    framework.WeitzOccupationRatioResult →
      framework.ComplexInvariantDomainResult →
        framework.RecurrenceDomainControlsOccupationRatio →
          framework.PartitionCancellationCalculation →
            ∀ assignment bound,
              framework.NonzeroForGraphsUpTo assignment bound →
                framework.NonzeroForGraphsUpTo assignment (bound + 1)

def UniformMultivariateTubeNonzero
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.positiveRadius framework.selectedRadius ∧
    ∀ assignment graph,
      framework.GraphSetupAt graph →
        framework.multivariateAssignmentOn assignment graph →
          framework.assignmentInsideComplexTube framework.selectedDegree
              framework.selectedMargin framework.selectedRadius graph
                assignment →
            framework.partitionNonzeroAt graph assignment

/--
Typed provenance for the proof of Theorem 4.2: the double-log coordinate and
complex invariant domain feed the telescoping occupation-ratio recurrence,
followed by induction over vertex subsets and the separate final-root
cancellation argument.
-/
inductive PetersRegtsFinitePartitionDerivation where
  | doubleLogInvariantDomainVertexSubsetInduction
deriving DecidableEq, Repr

/--
The raw source contract behind the Peters-Regts realization of finite
partition nonvanishing. It contains the paper-local setup, calculations,
intermediate recurrence/domain outputs, and an inhabited empty-graph scope,
but no shared route, established endpoint, or structural explanation.
-/
def PetersRegtsFinitePartitionDerivationObtains
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment) :
    PetersRegtsFinitePartitionDerivation → Prop
  | .doubleLogInvariantDomainVertexSubsetInduction =>
      framework.ThresholdSetup ∧
        framework.CoordinateSelectionCalculation ∧
          framework.UniformContractionCalculation ∧
            framework.ComplexInvariantDomainConstruction ∧
              framework.RatioIdentityCalculation ∧
                framework.WeitzOccupationRatioCalculation ∧
                  framework.RecurrenceDomainControlsOccupationRatio ∧
                    framework.PartitionCancellationCalculation ∧
                      framework.EmptyGraphBaseCalculation ∧
                        framework.VertexSubsetInductionStepCalculation ∧
                          ∃ graph,
                            framework.GraphSetupAt graph ∧
                              framework.multivariateAssignmentOn
                                  assignment graph ∧
                                framework.assignmentInsideComplexTube
                                    framework.selectedDegree
                                      framework.selectedMargin
                                        framework.selectedRadius graph
                                          assignment ∧
                                  framework.vertexCount graph = 0

def toFinitePartitionNonvanishingContext
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment) :
    FinitePartitionNonvanishingContext T.Graph T.Assignment where
  selectedParameter := assignment
  admissibleSystem := framework.GraphSetupAt
  parameterAdmissibleAt :=
    fun graph assignment =>
      framework.multivariateAssignmentOn assignment graph ∧
        framework.assignmentInsideComplexTube framework.selectedDegree
          framework.selectedMargin framework.selectedRadius graph assignment
  complexity := framework.vertexCount
  partitionNonzeroAt := framework.partitionNonzeroAt

def finitePartitionNonvanishingModelAt
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment) :
    FinitePartitionNonvanishingCalculationModel T.Graph T.Assignment :=
  framework.toFinitePartitionNonvanishingContext assignment
    |>.selectedModel

theorem finite_partition_model_retains_paper_selected_data
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.SelectedFinitePartitionDataAt
        (framework.finitePartitionNonvanishingModelAt assignment) :=
  rfl

def toFinitePartitionNonvanishingInterpretation
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment) :
    FinitePartitionNonvanishingInterpretation
      (HardCoreNonvanishingTheory T)
      (HardCoreFiniteWorld T)
      T.Graph
      T.Assignment where
  theoryUsesFinitePartitionModel := fun theory _calculation =>
    theory.description = framework.hardCoreDescription
  finitePartitionModelRepresentsWorld := fun _calculation world =>
    world.description = framework.hardCoreDescription
  theoryClaim := fun _ calculation claim =>
    framework.toFinitePartitionNonvanishingContext assignment
      |>.FinitePartitionNonvanishingClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toFinitePartitionNonvanishingContext assignment
      |>.FinitePartitionNonvanishingClaimHoldsAt calculation claim

theorem empty_graph_base_realizes_shared_nonvanishing_base
    (framework : HardCoreZeroFramework T)
    (base : framework.EmptyGraphBaseCalculation)
    (assignment : T.Assignment) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.BaseNonvanishingAt
      (framework.finitePartitionNonvanishingModelAt assignment) := by
  intro graph graphSetup admissible complexity
  exact
    base assignment graph graphSetup admissible.1 admissible.2 complexity

theorem vertex_subset_step_realizes_shared_nonvanishing_step
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (step : framework.VertexSubsetInductionStepCalculation)
    (assignment : T.Assignment) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.InductionStepAt
      (framework.finitePartitionNonvanishingModelAt assignment) := by
  intro bound sharedHypothesis
  have localHypothesis :
      framework.NonzeroForGraphsUpTo assignment bound := by
    intro graph graphSetup multivariate tube complexity
    exact
      sharedHypothesis graph graphSetup ⟨multivariate, tube⟩ complexity
  have localStep :=
    step ratioIdentity recurrence domain controls cancellation assignment
      bound localHypothesis
  intro graph graphSetup admissible complexity
  exact localStep graph graphSetup admissible.1 admissible.2 complexity

theorem base_and_vertex_subset_step_make_shared_nonvanishing_route_applicable
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (base : framework.EmptyGraphBaseCalculation)
    (step : framework.VertexSubsetInductionStepCalculation)
    (assignment : T.Assignment) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.FinitePartitionNonvanishingRouteApplicableAt
        (framework.finitePartitionNonvanishingModelAt assignment) :=
  framework.toFinitePartitionNonvanishingContext assignment
    |>.base_and_step_make_nonvanishing_route_applicable
      (framework.finitePartitionNonvanishingModelAt assignment)
      (framework.finite_partition_model_retains_paper_selected_data
        assignment)
      (framework.empty_graph_base_realizes_shared_nonvanishing_base
        base assignment)
      (framework.vertex_subset_step_realizes_shared_nonvanishing_step
        ratioIdentity recurrence domain controls cancellation step
          assignment)

/--
The original double-log/invariant-domain source contract reconstructs the
shared finite induction route instead of storing that route as provenance.
-/
theorem peters_regts_source_derivation_makes_shared_route_applicable
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment)
    (source :
      framework.PetersRegtsFinitePartitionDerivationObtains assignment
        .doubleLogInvariantDomainVertexSubsetInduction) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.FinitePartitionNonvanishingRouteApplicableAt
        (framework.finitePartitionNonvanishingModelAt assignment) := by
  rcases source with
    ⟨thresholdSetup, coordinateSelection, contractionCalculation,
      domainConstruction, ratioIdentity, recurrenceCalculation, controls,
      cancellation, base, step, _baseSystem⟩
  have contraction :=
    framework.explicit_double_log_coordinate_yields_uniform_real_contraction
      thresholdSetup coordinateSelection contractionCalculation
  have domain :=
    framework.real_contraction_extends_to_a_multivariate_invariant_domain
      contraction domainConstruction
  have recurrence :=
    framework.telescoping_subgraph_ratios_supply_the_weitz_recurrence
      recurrenceCalculation
  exact
    framework.base_and_vertex_subset_step_make_shared_nonvanishing_route_applicable
      ratioIdentity recurrence domain controls cancellation base step
        assignment

/--
Peters and Regts' vertex-subset calculation realizes the source-sensitive
structural explanation while retaining its own typed provenance.
-/
theorem
    peters_regts_vertex_subset_inputs_realize_source_structural_finite_partition_nonvanishing_explanation
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment)
    (source :
      framework.PetersRegtsFinitePartitionDerivationObtains assignment
        .doubleLogInvariantDomainVertexSubsetInduction) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
        (framework.finitePartitionNonvanishingModelAt assignment)
        PetersRegtsFinitePartitionDerivation.doubleLogInvariantDomainVertexSubsetInduction
        (framework.PetersRegtsFinitePartitionDerivationObtains assignment) := by
  let shared := framework.toFinitePartitionNonvanishingContext assignment
  have route :=
    framework.peters_regts_source_derivation_makes_shared_route_applicable
      assignment source
  have sourceRealized := source
  rcases source with
    ⟨_thresholdSetup, _coordinateSelection, _contractionCalculation,
      _domainConstruction, _ratioIdentity, _recurrence, _controls,
      _cancellation, _base, _step, graph, graphSetup, multivariate, tube,
      zeroComplexity⟩
  let model := framework.finitePartitionNonvanishingModelAt assignment
  have baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0 :=
    ⟨graph, graphSetup, ⟨multivariate, tube⟩, zeroComplexity⟩
  exact
    shared
      |>.source_derivation_route_and_base_system_realize_source_structural_finite_partition_nonvanishing_explanation
        .doubleLogInvariantDomainVertexSubsetInduction
        (framework.PetersRegtsFinitePartitionDerivationObtains assignment)
        sourceRealized route baseSystem

theorem vertex_subset_induction_establishes_shared_finite_partition_nonvanishing
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (base : framework.EmptyGraphBaseCalculation)
    (step : framework.VertexSubsetInductionStepCalculation)
    (assignment : T.Assignment) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.EstablishedFinitePartitionNonvanishingAt
        (framework.finitePartitionNonvanishingModelAt assignment) :=
  framework.toFinitePartitionNonvanishingContext assignment
    |>.applicable_route_establishes_finite_partition_nonvanishing
      (framework.finitePartitionNonvanishingModelAt assignment)
        (framework.base_and_vertex_subset_step_make_shared_nonvanishing_route_applicable
          ratioIdentity recurrence domain controls cancellation base step
            assignment)

/--
A selected complexity-zero graph is the actual finite base system required by
the direct shared endpoint.  Its graph setup and complex-tube assignment stay
paper-local rather than being hidden in the generic induction theorem.
-/
theorem complexity_zero_graph_realizes_shared_base_scope
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment)
    (graph : T.Graph)
    (graphSetup : framework.GraphSetupAt graph)
    (multivariate : framework.multivariateAssignmentOn assignment graph)
    (tube :
      framework.assignmentInsideComplexTube framework.selectedDegree
        framework.selectedMargin framework.selectedRadius graph assignment)
    (zeroComplexity : framework.vertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.SelectedFiniteBaseScopeAt
        (framework.finitePartitionNonvanishingModelAt assignment) :=
  ⟨framework.finite_partition_model_retains_paper_selected_data assignment,
    graph, graphSetup, ⟨multivariate, tube⟩, zeroComplexity⟩

/--
The vertex-subset induction reaches the direct shared endpoint once the paper
also supplies an actual complexity-zero graph in the selected tube.
-/
theorem
    vertex_subset_induction_exhibits_nonvacuous_shared_finite_partition_nonvanishing
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (base : framework.EmptyGraphBaseCalculation)
    (step : framework.VertexSubsetInductionStepCalculation)
    (assignment : T.Assignment)
    (graph : T.Graph)
    (graphSetup : framework.GraphSetupAt graph)
    (multivariate : framework.multivariateAssignmentOn assignment graph)
    (tube :
      framework.assignmentInsideComplexTube framework.selectedDegree
        framework.selectedMargin framework.selectedRadius graph assignment)
    (zeroComplexity : framework.vertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.NonvacuousFinitePartitionNonvanishingAt
        (framework.finitePartitionNonvanishingModelAt assignment) :=
  framework.toFinitePartitionNonvanishingContext assignment
    |>.established_nonvanishing_and_base_system_exhibit_nonvacuous_finite_partition_nonvanishing
      (framework.finitePartitionNonvanishingModelAt assignment)
      (framework
        |>.vertex_subset_induction_establishes_shared_finite_partition_nonvanishing
          ratioIdentity recurrence domain controls cancellation base step
            assignment)
      (framework.complexity_zero_graph_realizes_shared_base_scope
        assignment graph graphSetup multivariate tube zeroComplexity).2

theorem vertex_subset_induction_realizes_every_shared_finite_nonvanishing_claim
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (base : framework.EmptyGraphBaseCalculation)
    (step : framework.VertexSubsetInductionStepCalculation)
    (assignment : T.Assignment)
    (graph : T.Graph)
    (graphSetup : framework.GraphSetupAt graph)
    (multivariate : framework.multivariateAssignmentOn assignment graph)
    (tube :
      framework.assignmentInsideComplexTube framework.selectedDegree
        framework.selectedMargin framework.selectedRadius graph assignment)
    (zeroComplexity : framework.vertexCount graph = 0) :
    ∀ claim,
      framework.toFinitePartitionNonvanishingContext assignment
        |>.FinitePartitionNonvanishingClaimHoldsAt
          (framework.finitePartitionNonvanishingModelAt assignment)
          claim :=
  framework.toFinitePartitionNonvanishingContext assignment
    |>.established_nonvanishing_realizes_every_shared_claim
      (framework.finitePartitionNonvanishingModelAt assignment)
      (framework
        |>.vertex_subset_induction_establishes_shared_finite_partition_nonvanishing
          ratioIdentity recurrence domain controls cancellation base step
            assignment)
      (framework.complexity_zero_graph_realizes_shared_base_scope
        assignment graph graphSetup multivariate tube zeroComplexity).2

/--
The proof-free hard-core calculation is grounded by the finite bounded-degree
graph model selected in the Introduction, Preliminaries, and Theorem 4.2,
including an inhabited vertex-count-zero scope, before the empty-graph
nonvanishing calculation or vertex-subset induction is supplied.
-/
theorem hard_core_model_inputs_establish_theory_model_grounding
    (framework : HardCoreZeroFramework T)
    (assignment : T.Assignment)
    (graph : T.Graph)
    (graphSetup : framework.GraphSetupAt graph)
    (multivariate : framework.multivariateAssignmentOn assignment graph)
    (tube :
      framework.assignmentInsideComplexTube framework.selectedDegree
        framework.selectedMargin framework.selectedRadius graph assignment)
    (zeroComplexity : framework.vertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.TheoryModelGroundingAt
        (framework.toFinitePartitionNonvanishingInterpretation assignment)
        ⟨framework.hardCoreDescription⟩
        ⟨framework.hardCoreDescription⟩
        (framework.finitePartitionNonvanishingModelAt assignment) := by
  let calculation :=
    framework.finitePartitionNonvanishingModelAt assignment
  have theoryUse :
      framework.toFinitePartitionNonvanishingInterpretation assignment
        |>.theoryUsesFinitePartitionModel
          ⟨framework.hardCoreDescription⟩ calculation :=
    rfl
  have represents :
      framework.toFinitePartitionNonvanishingInterpretation assignment
        |>.finitePartitionModelRepresentsWorld
          calculation ⟨framework.hardCoreDescription⟩ :=
    rfl
  exact
    framework.toFinitePartitionNonvanishingContext assignment
      |>.theory_model_inputs_establish_grounding
        (framework.toFinitePartitionNonvanishingInterpretation assignment)
          ⟨framework.hardCoreDescription⟩ ⟨framework.hardCoreDescription⟩
            calculation
              (framework.complexity_zero_graph_realizes_shared_base_scope
                assignment graph graphSetup multivariate tube zeroComplexity)
              theoryUse represents
              (fun _claim modelConclusion => modelConclusion)
              (fun _claim modelConclusion => modelConclusion)

theorem vertex_subset_induction_establishes_theory_model_grounded_nonvanishing
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (base : framework.EmptyGraphBaseCalculation)
    (step : framework.VertexSubsetInductionStepCalculation)
    (assignment : T.Assignment)
    (graph : T.Graph)
    (graphSetup : framework.GraphSetupAt graph)
    (multivariate : framework.multivariateAssignmentOn assignment graph)
    (tube :
      framework.assignmentInsideComplexTube framework.selectedDegree
        framework.selectedMargin framework.selectedRadius graph assignment)
    (zeroComplexity : framework.vertexCount graph = 0) :
    framework.toFinitePartitionNonvanishingContext assignment
      |>.TheoryModelGroundedFinitePartitionNonvanishingAt
        (framework.toFinitePartitionNonvanishingInterpretation assignment)
        ⟨framework.hardCoreDescription⟩
        ⟨framework.hardCoreDescription⟩
        (framework.finitePartitionNonvanishingModelAt assignment) := by
  have established :=
    framework.vertex_subset_induction_establishes_shared_finite_partition_nonvanishing
      ratioIdentity recurrence domain controls cancellation base step
        assignment
  exact
    framework.toFinitePartitionNonvanishingContext assignment
      |>.established_nonvanishing_and_grounding_establish_grounded_nonvanishing
        (framework.toFinitePartitionNonvanishingInterpretation assignment)
        established
        (framework
          |>.hard_core_model_inputs_establish_theory_model_grounding
            assignment graph graphSetup multivariate tube zeroComplexity)

theorem grounded_vertex_subset_induction_transfers_every_shared_finite_nonvanishing_claim
    (framework : HardCoreZeroFramework T)
    {assignment : T.Assignment}
    (graph : T.Graph)
    (graphSetup : framework.GraphSetupAt graph)
    (multivariate : framework.multivariateAssignmentOn assignment graph)
    (tube :
      framework.assignmentInsideComplexTube framework.selectedDegree
        framework.selectedMargin framework.selectedRadius graph assignment)
    (zeroComplexity : framework.vertexCount graph = 0)
    (grounded :
      framework.toFinitePartitionNonvanishingContext assignment
        |>.TheoryModelGroundedFinitePartitionNonvanishingAt
          (framework.toFinitePartitionNonvanishingInterpretation assignment)
          ⟨framework.hardCoreDescription⟩
          ⟨framework.hardCoreDescription⟩
          (framework.finitePartitionNonvanishingModelAt assignment)) :
    ∀ claim,
      (framework.toFinitePartitionNonvanishingContext assignment
        |>.toTheoryModelContext
          (framework.toFinitePartitionNonvanishingInterpretation assignment)
        |>.theoryEntails
          (finitePartitionNonvanishingTheoryAt
            (⟨framework.hardCoreDescription⟩ :
              HardCoreNonvanishingTheory T)
            (framework.finitePartitionNonvanishingModelAt assignment))
          claim ()) ∧
        (framework.toFinitePartitionNonvanishingContext assignment
        |>.toTheoryModelContext
          (framework.toFinitePartitionNonvanishingInterpretation assignment)
        |>.trueIn
          (finitePartitionNonvanishingWorldAt
            (⟨framework.hardCoreDescription⟩ :
              HardCoreFiniteWorld T)
            (framework.finitePartitionNonvanishingModelAt assignment))
          claim ()) :=
  framework.toFinitePartitionNonvanishingContext assignment
    |>.grounded_nonvanishing_transfers_all_finite_claims grounded
      (framework.complexity_zero_graph_realizes_shared_base_scope
        assignment graph graphSetup multivariate tube zeroComplexity).2

theorem vertex_subset_induction_establishes_multivariate_tube_nonvanishing
    (framework : HardCoreZeroFramework T)
    (ratioIdentity : framework.RatioIdentityCalculation)
    (recurrence : framework.WeitzOccupationRatioResult)
    (domain : framework.ComplexInvariantDomainResult)
    (controls : framework.RecurrenceDomainControlsOccupationRatio)
    (cancellation : framework.PartitionCancellationCalculation)
    (base : framework.EmptyGraphBaseCalculation)
    (step : framework.VertexSubsetInductionStepCalculation) :
    framework.UniformMultivariateTubeNonzero := by
  refine ⟨domain.1, ?_⟩
  intro assignment graph graphSetup multivariate tube
  have established :=
    framework.vertex_subset_induction_establishes_shared_finite_partition_nonvanishing
      ratioIdentity recurrence domain controls cancellation base step
        assignment
  exact
    framework.toFinitePartitionNonvanishingContext assignment
      |>.established_nonvanishing_exposes_uniform_nonvanishing
        (framework.finitePartitionNonvanishingModelAt assignment)
        established graph graphSetup ⟨multivariate, tube⟩

def UnivariateDomainConstructionCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.UniformMultivariateTubeNonzero →
    framework.openComplexDomain framework.selectedDomain ∧
      framework.domainContainsStrictThresholdInterval
        framework.selectedDomain framework.selectedDegree ∧
      ∀ activity graph,
        framework.activityBelongsToDomain
            activity framework.selectedDomain →
          framework.GraphSetupAt graph →
            framework.partitionNonzeroAt graph
              (framework.constantAssignment activity)

def SokalConjectureResult
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.openComplexDomain framework.selectedDomain ∧
    framework.domainContainsStrictThresholdInterval
      framework.selectedDomain framework.selectedDegree ∧
    ∀ activity graph,
      framework.activityBelongsToDomain activity framework.selectedDomain →
        framework.GraphSetupAt graph →
          framework.partitionNonzeroAt graph
            (framework.constantAssignment activity)

theorem epsilon_exhaustion_produces_the_univariate_sokal_domain
    (framework : HardCoreZeroFramework T)
    (tube : framework.UniformMultivariateTubeNonzero)
    (construction : framework.UnivariateDomainConstructionCalculation) :
    framework.SokalConjectureResult :=
  construction tube

theorem sokal_domain_establishes_actual_univariate_independence_polynomial_nonvanishing
    (framework : HardCoreZeroFramework T)
    (result : framework.SokalConjectureResult)
    (activity : T.Activity) (graph : T.Graph)
    (inDomain : framework.activityBelongsToDomain activity framework.selectedDomain)
    (graphSetup : framework.GraphSetupAt graph) :
    (framework.finiteConfigurationGraphAt graph).hardCorePartitionValue
      (fun _ => framework.complexActivityValue activity) ≠ 0 := by
  rw [← framework.constant_assignment_specializes_the_independence_polynomial
    graph activity (graphSetup.2.2.2 activity)]
  exact result.2.2 activity graph inDomain graphSetup

def PatelRegtsApproximationBridge
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.SokalConjectureResult →
    framework.realActivity framework.selectedRealActivity →
      framework.nonnegativeActivity framework.selectedRealActivity →
        framework.belowTreeThreshold framework.selectedDegree
            framework.selectedMargin framework.selectedRealActivity →
          framework.deterministicPolynomialTimeApproximationAt
            framework.selectedAlgorithm framework.hardCoreDescription
              framework.selectedRealActivity

theorem zero_free_domain_and_external_interpolation_give_approximation
    (framework : HardCoreZeroFramework T)
    (zeroFree : framework.SokalConjectureResult)
    (realActivity :
      framework.realActivity framework.selectedRealActivity)
    (nonnegative :
      framework.nonnegativeActivity framework.selectedRealActivity)
    (belowThreshold :
      framework.belowTreeThreshold framework.selectedDegree
        framework.selectedMargin framework.selectedRealActivity)
    (bridge : framework.PatelRegtsApproximationBridge) :
    framework.deterministicPolynomialTimeApproximationAt
      framework.selectedAlgorithm framework.hardCoreDescription
        framework.selectedRealActivity :=
  bridge zeroFree realActivity nonnegative belowThreshold

theorem sokal_result_threshold_setup_and_bridge_yield_approximation
    (framework : HardCoreZeroFramework T)
    (zeroFree : framework.SokalConjectureResult)
    (threshold : framework.ThresholdSetup)
    (bridge : framework.PatelRegtsApproximationBridge) :
    framework.deterministicPolynomialTimeApproximationAt
      framework.selectedAlgorithm framework.hardCoreDescription
        framework.selectedRealActivity :=
  framework.zero_free_domain_and_external_interpolation_give_approximation
    zeroFree threshold.2.2.1 threshold.2.2.2.1 threshold.2.2.2.2.1
      bridge

def MultivariateProductCounterexampleCalculation
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.domainContainsStrictThresholdInterval
      framework.selectedDomain framework.selectedDegree →
    framework.multivariateProductDomainCounterexample
      framework.selectedDomain framework.selectedDegree

def MultivariateCounterexampleExclusionBridge
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.multivariateProductDomainCounterexample
      framework.selectedDomain framework.selectedDegree →
    ¬framework.literalMultivariateProductDomainZeroFree
      framework.selectedDomain framework.selectedDegree

theorem appendix_refutes_the_literal_multivariate_product_domain
    (framework : HardCoreZeroFramework T)
    (contains :
      framework.domainContainsStrictThresholdInterval
        framework.selectedDomain framework.selectedDegree)
    (counterexample :
      framework.MultivariateProductCounterexampleCalculation)
    (counterexampleExcludesClaim :
      framework.MultivariateCounterexampleExclusionBridge) :
    framework.multivariateProductDomainCounterexample
        framework.selectedDomain framework.selectedDegree ∧
      ¬framework.literalMultivariateProductDomainZeroFree
        framework.selectedDomain framework.selectedDegree := by
  have witness := counterexample contains
  exact ⟨witness, counterexampleExcludesClaim witness⟩

theorem sokal_result_counterexample_and_exclusion_yield_limitation
    (framework : HardCoreZeroFramework T)
    (sokal : framework.SokalConjectureResult)
    (counterexample :
      framework.MultivariateProductCounterexampleCalculation)
    (exclusion : framework.MultivariateCounterexampleExclusionBridge) :
    framework.multivariateProductDomainCounterexample
        framework.selectedDomain framework.selectedDegree ∧
      ¬framework.literalMultivariateProductDomainZeroFree
        framework.selectedDomain framework.selectedDegree :=
  framework.appendix_refutes_the_literal_multivariate_product_domain
    sokal.2.1 counterexample exclusion

def ScopeAssessment
    (framework : HardCoreZeroFramework T) : Prop :=
  framework.concernsHardCorePartitionZeros
      framework.hardCoreDescription ∧
    ¬framework.establishesThermodynamicAnalyticity
      framework.hardCoreDescription ∧
    ¬framework.establishesThermodynamicPhaseTransition
      framework.hardCoreDescription ∧
    ¬framework.establishesZeroFreeImpliesCorrelationDecay
      framework.hardCoreDescription ∧
    ¬framework.establishesClosedThresholdEndpoint
      framework.hardCoreDescription

theorem paper_scope_keeps_zero_freeness_distinct_from_phase_and_endpoint
    (framework : HardCoreZeroFramework T)
    (assessment : framework.ScopeAssessment) :
    framework.concernsHardCorePartitionZeros
        framework.hardCoreDescription ∧
      ¬framework.establishesThermodynamicAnalyticity
        framework.hardCoreDescription ∧
      ¬framework.establishesThermodynamicPhaseTransition
        framework.hardCoreDescription ∧
      ¬framework.establishesZeroFreeImpliesCorrelationDecay
        framework.hardCoreDescription ∧
      ¬framework.establishesClosedThresholdEndpoint
        framework.hardCoreDescription :=
  assessment

namespace Countermodels

open PhysicsLogic.Framework.FiniteBinaryConfigurationGraph

/-- The source polynomial excludes the jointly occupied adjacent vertices. -/
def SourceIndependentSetConfigurationSumAvailable : Prop :=
  sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) = 3 ∧
    unconstrainedOccupationValue (fun _ : Fin 2 => (1 : ℚ)) = 4

/-- Erasing the independence restriction incorrectly counts all occupations. -/
def SourceAdjacentOccupationRestrictionErased : Prop :=
  sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) =
    unconstrainedOccupationValue (fun _ : Fin 2 => (1 : ℚ))

theorem independent_set_sum_is_not_unrestricted_binary_configuration_sum :
    SourceIndependentSetConfigurationSumAvailable ∧
      ¬SourceAdjacentOccupationRestrictionErased := by
  have values := single_edge_independent_set_sum_excludes_adjacent_occupation
  refine ⟨values, ?_⟩
  intro collapsed
  change
    sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) =
      unconstrainedOccupationValue (fun _ : Fin 2 => (1 : ℚ)) at collapsed
  rw [values.1, values.2] at collapsed
  norm_num at collapsed

/-- The paper's constant assignment is a genuine nonzero independence sum. -/
def SourceConstantActivityPartitionNonvanishing : Prop :=
  sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) ≠ 0

/-- A distinct site-dependent assignment can cancel the same finite sum. -/
def SourceMultivariateAssignmentPartitionNonvanishing : Prop :=
  sourceSingleEdgeGraph.hardCorePartitionValue
    sourceSingleEdgeCancellationActivity ≠ 0

theorem constant_activity_sum_does_not_control_arbitrary_multivariate_sum :
    SourceConstantActivityPartitionNonvanishing ∧
      ¬SourceMultivariateAssignmentPartitionNonvanishing := by
  have witness :=
    single_edge_constant_nonvanishing_does_not_control_multivariate_sum
  exact ⟨witness.1, fun nonzero => nonzero witness.2⟩

/-- A finite independence polynomial exists even at its uncontrolled root. -/
def SourceFiniteHardCoreConfigurationSumExists : Prop :=
  sourceSingleEdgeGraph.hardCorePartitionValue
    (fun _ => (-1 / 2 : ℚ)) = 0

/-- Finite configuration summation alone supplies no zero-free domain. -/
def SourceUncontrolledActivityPartitionNonvanishing : Prop :=
  sourceSingleEdgeGraph.hardCorePartitionValue
    (fun _ => (-1 / 2 : ℚ)) ≠ 0

theorem finite_independent_set_sum_does_not_imply_uncontrolled_nonvanishing :
    SourceFiniteHardCoreConfigurationSumExists ∧
      ¬SourceUncontrolledActivityPartitionNonvanishing := by
  have root := single_edge_hard_core_partition_can_vanish_at_uncontrolled_activity
  exact ⟨root, fun nonzero => nonzero root⟩

structure ReducedHardCoreContractionReadout where
  maximumDegree : Nat
  activityNumerator : Nat
  activityDenominator : Nat
  thresholdNumerator : Nat
  thresholdDenominator : Nat
  realContractionMarginPercent : Nat
  realDerivativePercent : Nat
  tubeRadiusUnits : Nat
  nearbyActivityDistanceUnits : Nat
  nearbyDerivativePercent : Nat

def ReducedHardCoreContractionReadout.HasUniformRealContraction
    (readout : ReducedHardCoreContractionReadout) : Prop :=
  2 < readout.maximumDegree ∧
    readout.thresholdNumerator =
      (readout.maximumDegree - 1) ^ (readout.maximumDegree - 1) ∧
        readout.thresholdDenominator =
          (readout.maximumDegree - 2) ^ readout.maximumDegree ∧
            0 < readout.activityDenominator ∧
              readout.activityNumerator * readout.thresholdDenominator <
                readout.thresholdNumerator * readout.activityDenominator ∧
                  0 < readout.realContractionMarginPercent ∧
                    readout.realDerivativePercent +
                        readout.realContractionMarginPercent ≤ 100

def ReducedHardCoreContractionReadout.HasComplexTubeContraction
    (readout : ReducedHardCoreContractionReadout) : Prop :=
  0 < readout.tubeRadiusUnits ∧
    0 < readout.nearbyActivityDistanceUnits ∧
      readout.nearbyActivityDistanceUnits < readout.tubeRadiusUnits ∧
        readout.nearbyDerivativePercent +
            readout.realContractionMarginPercent ≤ 100

def realContractionWithoutComplexTube :
    ReducedHardCoreContractionReadout where
  maximumDegree := 3
  activityNumerator := 1
  activityDenominator := 1
  thresholdNumerator := 4
  thresholdDenominator := 1
  realContractionMarginPercent := 25
  realDerivativePercent := 50
  tubeRadiusUnits := 2
  nearbyActivityDistanceUnits := 1
  nearbyDerivativePercent := 100

theorem real_contraction_does_not_supply_complex_tube_control :
    realContractionWithoutComplexTube.HasUniformRealContraction ∧
      ¬realContractionWithoutComplexTube.HasComplexTubeContraction := by
  simp [ReducedHardCoreContractionReadout.HasUniformRealContraction,
    ReducedHardCoreContractionReadout.HasComplexTubeContraction,
    realContractionWithoutComplexTube]

structure ReducedHardCoreRecurrenceReadout where
  maximumDegree : Nat
  internalNeighborCount : Nat
  finalNeighborCount : Nat
  activityValue : Int
  internalDenominatorProduct : Int
  internalRatio : Int
  finalDenominatorProduct : Int
  finalRatio : Int
  domainLowerBound : Int
  domainUpperBound : Int

def ReducedHardCoreRecurrenceReadout.HasInternalRecurrenceInvariance
    (readout : ReducedHardCoreRecurrenceReadout) : Prop :=
  2 < readout.maximumDegree ∧
    0 < readout.internalNeighborCount ∧
      readout.internalNeighborCount + 1 = readout.maximumDegree ∧
        readout.internalDenominatorProduct ≠ 0 ∧
          readout.internalRatio * readout.internalDenominatorProduct =
            readout.activityValue ∧
              -1 < readout.domainLowerBound ∧
                readout.domainLowerBound < readout.internalRatio ∧
                  readout.internalRatio < readout.domainUpperBound

def ReducedHardCoreRecurrenceReadout.HasFinalRootCancellationExclusion
    (readout : ReducedHardCoreRecurrenceReadout) : Prop :=
  readout.finalNeighborCount = readout.maximumDegree ∧
    readout.finalDenominatorProduct ≠ 0 ∧
      readout.finalRatio * readout.finalDenominatorProduct =
        readout.activityValue ∧
          readout.finalRatio ≠ -1

def internalInvarianceWithoutFinalExclusion :
    ReducedHardCoreRecurrenceReadout where
  maximumDegree := 3
  internalNeighborCount := 2
  finalNeighborCount := 3
  activityValue := 1
  internalDenominatorProduct := 1
  internalRatio := 1
  finalDenominatorProduct := -1
  finalRatio := -1
  domainLowerBound := 0
  domainUpperBound := 2

theorem internal_invariance_does_not_supply_final_root_exclusion :
    internalInvarianceWithoutFinalExclusion.HasInternalRecurrenceInvariance ∧
      ¬internalInvarianceWithoutFinalExclusion.HasFinalRootCancellationExclusion := by
  simp [ReducedHardCoreRecurrenceReadout.HasInternalRecurrenceInvariance,
    ReducedHardCoreRecurrenceReadout.HasFinalRootCancellationExclusion,
    internalInvarianceWithoutFinalExclusion]

structure ReducedHardCoreDomainReadout where
  maximumDegree : Nat
  activityNumerator : Nat
  activityDenominator : Nat
  thresholdNumerator : Nat
  thresholdDenominator : Nat
  strictDomainRadiusUnits : Nat
  endpointNeighborhoodRadiusUnits : Nat
  nearbyZeroDistanceUnits : Nat
  nearbyZeroPartitionValue : Int
  univariateGraphCount : Nat
  univariateNonzeroCount : Nat
  multivariateTreeLevelCount : Nat
  distinctLevelActivityCount : Nat
  inDomainLevelActivityCount : Nat
  multivariateRootRatio : Int
  multivariatePartitionValue : Int
  interpolationBridgeCount : Nat
  approximationAlgorithmCount : Nat

def ReducedHardCoreDomainReadout.HasStrictUnivariateZeroFreeDomain
    (readout : ReducedHardCoreDomainReadout) : Prop :=
  2 < readout.maximumDegree ∧
    readout.thresholdNumerator =
      (readout.maximumDegree - 1) ^ (readout.maximumDegree - 1) ∧
        readout.thresholdDenominator =
          (readout.maximumDegree - 2) ^ readout.maximumDegree ∧
            0 < readout.activityDenominator ∧
              readout.activityNumerator * readout.thresholdDenominator <
                readout.thresholdNumerator * readout.activityDenominator ∧
                  0 < readout.strictDomainRadiusUnits ∧
                    0 < readout.univariateGraphCount ∧
                      readout.univariateNonzeroCount =
                        readout.univariateGraphCount

def ReducedHardCoreDomainReadout.HasLiteralMultivariateCounterexample
    (readout : ReducedHardCoreDomainReadout) : Prop :=
  0 < readout.multivariateTreeLevelCount ∧
    readout.distinctLevelActivityCount = 2 ∧
      readout.inDomainLevelActivityCount =
        readout.distinctLevelActivityCount ∧
          readout.multivariateRootRatio = -1 ∧
            readout.multivariatePartitionValue = 0

def ReducedHardCoreDomainReadout.HasLiteralMultivariateProductNonvanishing
    (readout : ReducedHardCoreDomainReadout) : Prop :=
  readout.multivariatePartitionValue ≠ 0

def ReducedHardCoreDomainReadout.HasThresholdEndpointNeighborhood
    (readout : ReducedHardCoreDomainReadout) : Prop :=
  0 < readout.endpointNeighborhoodRadiusUnits

def ReducedHardCoreDomainReadout.HasNearbyThresholdZero
    (readout : ReducedHardCoreDomainReadout) : Prop :=
  0 < readout.nearbyZeroDistanceUnits ∧
    readout.nearbyZeroPartitionValue = 0

def ReducedHardCoreDomainReadout.HasDeterministicApproximation
    (readout : ReducedHardCoreDomainReadout) : Prop :=
  0 < readout.interpolationBridgeCount ∧
    0 < readout.approximationAlgorithmCount

def separationModel : ReducedHardCoreDomainReadout where
  maximumDegree := 3
  activityNumerator := 1
  activityDenominator := 1
  thresholdNumerator := 4
  thresholdDenominator := 1
  strictDomainRadiusUnits := 1
  endpointNeighborhoodRadiusUnits := 0
  nearbyZeroDistanceUnits := 1
  nearbyZeroPartitionValue := 0
  univariateGraphCount := 1
  univariateNonzeroCount := 1
  multivariateTreeLevelCount := 2
  distinctLevelActivityCount := 2
  inDomainLevelActivityCount := 2
  multivariateRootRatio := -1
  multivariatePartitionValue := 0
  interpolationBridgeCount := 0
  approximationAlgorithmCount := 0

theorem univariate_domain_does_not_imply_literal_multivariate_product_domain :
    separationModel.HasStrictUnivariateZeroFreeDomain ∧
      separationModel.HasLiteralMultivariateCounterexample ∧
        ¬separationModel.HasLiteralMultivariateProductNonvanishing := by
  simp [ReducedHardCoreDomainReadout.HasStrictUnivariateZeroFreeDomain,
    ReducedHardCoreDomainReadout.HasLiteralMultivariateCounterexample,
    ReducedHardCoreDomainReadout.HasLiteralMultivariateProductNonvanishing,
    separationModel]

theorem strict_threshold_interval_does_not_include_the_endpoint :
    separationModel.HasStrictUnivariateZeroFreeDomain ∧
      separationModel.HasNearbyThresholdZero ∧
        ¬separationModel.HasThresholdEndpointNeighborhood := by
  simp [ReducedHardCoreDomainReadout.HasStrictUnivariateZeroFreeDomain,
    ReducedHardCoreDomainReadout.HasNearbyThresholdZero,
    ReducedHardCoreDomainReadout.HasThresholdEndpointNeighborhood,
    separationModel]

theorem zero_free_domain_alone_does_not_supply_approximation_algorithm :
    separationModel.HasStrictUnivariateZeroFreeDomain ∧
      ¬separationModel.HasDeterministicApproximation := by
  simp [ReducedHardCoreDomainReadout.HasStrictUnivariateZeroFreeDomain,
    ReducedHardCoreDomainReadout.HasDeterministicApproximation,
    separationModel]

end Countermodels

end HardCoreZeroFramework

end PhysicsLogic.Papers.PetersRegts2017
