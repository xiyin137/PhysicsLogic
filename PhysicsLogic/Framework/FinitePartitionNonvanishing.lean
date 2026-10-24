import PhysicsLogic.Paradigm.ThermodynamicLimit
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite Partition Nonvanishing

This module captures the narrow repeated inference used by independent
partition-zero arguments: a paper chooses a finite-system complexity measure,
proves nonvanishing at complexity zero, and proves that its paper-local
recurrence, invariant-domain, and cancellation calculations advance the
nonvanishing bound by one.

The two source papers independently require finite binary-configuration sums,
so the module also supplies their actual hard-core independent-set and pinned
zero-field Ising partition functions. Their occupation ratios, correlation
decay, recurrences, invariant domains, and the calculations establishing the
induction step remain paper-local.

Uniform nonvanishing here is still a finite-system statement. To interpret it
as regularity of a family of finite thermodynamic descriptions, a client must
separately identify an in-scope finite system at every size and supply an
explicit regularity bridge. Even then, no regularity claim about the limiting
description follows. That boundary is inherited from
`Paradigm.ThermodynamicLimit`.

The proof-free calculation model retains the selected parameter, finite-system
class, system-indexed parameter domain, complexity measure, and partition
nonvanishing relation. The context owns that parameter and therefore fixes one
exact selected model. Paper adapters must certify the exact induction data used
by the source argument. The theory using the calculation and the finite-system
family it represents remain distinct. Only the exact selected finite-base
scope, selected data, finite base, step, route, and nonvanishing claims
transfer through those explicit bridges; the thermodynamic adapter remains
separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ThermodynamicLimit

universe u v w x y z uTheory uWorld uDerivation

/-- A finite graph retains its actual edge incidences without storing proofs. -/
structure FiniteBinaryConfigurationGraph (vertexCount : Nat) where
  edges : Finset (Fin vertexCount × Fin vertexCount)

namespace FiniteBinaryConfigurationGraph

/-- A simple graph records each unoriented edge once and excludes self-loops. -/
def hasSimpleEdgeEncoding
    {vertexCount : Nat}
    (graph : FiniteBinaryConfigurationGraph vertexCount) : Prop :=
  ∀ edge ∈ graph.edges, edge.1 < edge.2

/-- The source degree bound counts edges incident on the selected vertex. -/
def degreeAt
    {vertexCount : Nat}
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (vertex : Fin vertexCount) : Nat :=
  (graph.edges.filter fun edge =>
    edge.1 = vertex ∨ edge.2 = vertex).card

/-- Maximum degree is an actual finite-graph condition, not a model label. -/
def maximumDegreeAtMost
    {vertexCount : Nat}
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (maximumDegree : Nat) : Prop :=
  ∀ vertex, graph.degreeAt vertex ≤ maximumDegree

/-- Pinned induction complexity counts exactly the unrestricted vertices. -/
def unpinnedVertexCount
    {vertexCount : Nat}
    (pinnedSpin : Fin vertexCount → Option Bool) : Nat :=
  ((Finset.univ : Finset (Fin vertexCount)).filter fun vertex =>
    pinnedSpin vertex = none).card

/-- A hard-core configuration occupies no pair of adjacent vertices. -/
def independentConfiguration
    {vertexCount : Nat}
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (configuration : Fin vertexCount → Bool) : Bool :=
  decide
    ((graph.edges.filter fun edge =>
      configuration edge.1 = true ∧ configuration edge.2 = true).card = 0)

/-- The source multivariate occupation weight is the occupied-vertex product. -/
def occupationWeight
    {vertexCount : Nat} {Value : Type u} [CommSemiring Value]
    (activity : Fin vertexCount → Value)
    (configuration : Fin vertexCount → Bool) : Value :=
  Finset.univ.prod fun vertex =>
    if configuration vertex = true then activity vertex else 1

/-- Peters-Regts: sum occupied-vertex products over independent sets. -/
def hardCorePartitionValue
    {vertexCount : Nat} {Value : Type u} [CommSemiring Value]
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (activity : Fin vertexCount → Value) : Value :=
  Finset.univ.sum fun configuration : Fin vertexCount → Bool =>
    if graph.independentConfiguration configuration = true then
      occupationWeight activity configuration
    else
      0

/-- The unconstrained sum exposes the effect of erasing graph adjacency. -/
def unconstrainedOccupationValue
    {vertexCount : Nat} {Value : Type u} [CommSemiring Value]
    (activity : Fin vertexCount → Value) : Value :=
  Finset.univ.sum fun configuration : Fin vertexCount → Bool =>
    occupationWeight activity configuration

/-- A pinned Ising configuration agrees with every prescribed spin. -/
def respectsPinning
    {vertexCount : Nat}
    (pinnedSpin : Fin vertexCount → Option Bool)
    (configuration : Fin vertexCount → Bool) : Bool :=
  decide
    (((Finset.univ : Finset (Fin vertexCount)).filter fun vertex =>
      (match pinnedSpin vertex with
       | none => false
       | some prescribed => configuration vertex != prescribed) = true).card = 0)

/-- The source interaction exponent counts disagreeing graph edges. -/
def disagreeingEdgeCount
    {vertexCount : Nat}
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (configuration : Fin vertexCount → Bool) : Nat :=
  (graph.edges.filter fun edge =>
    configuration edge.1 ≠ configuration edge.2).card

/-- Liu-Sinclair-Srivastava: sum interaction powers over compatible spins. -/
def pinnedIsingPartitionValue
    {vertexCount : Nat} {Value : Type u} [CommSemiring Value]
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (pinnedSpin : Fin vertexCount → Option Bool)
    (interaction : Value) : Value :=
  Finset.univ.sum fun configuration : Fin vertexCount → Bool =>
    if respectsPinning pinnedSpin configuration = true then
      interaction ^ graph.disagreeingEdgeCount configuration
    else
      0

/-- The unpinned zero-field model sums over every binary spin assignment. -/
def unpinnedIsingPartitionValue
    {vertexCount : Nat} {Value : Type u} [CommSemiring Value]
    (graph : FiniteBinaryConfigurationGraph vertexCount)
    (interaction : Value) : Value :=
  graph.pinnedIsingPartitionValue (fun _ => none) interaction

/-- The smallest graph on which occupation exclusion and interaction differ. -/
def sourceSingleEdgeGraph : FiniteBinaryConfigurationGraph 2 where
  edges := {((0 : Fin 2), (1 : Fin 2))}

/-- The empty graph contributes its unique empty configuration with weight one. -/
def sourceEmptyGraph : FiniteBinaryConfigurationGraph 0 where
  edges := ∅

/-- Removing one endpoint of the one-edge graph leaves an isolated vertex. -/
def sourceIsolatedVertexGraph : FiniteBinaryConfigurationGraph 1 where
  edges := ∅

/-- A genuine multivariate assignment with one positive and one negative site. -/
def sourceSingleEdgeCancellationActivity (vertex : Fin 2) : ℚ :=
  if vertex = 0 then 1 else -2

/-- Pin the first vertex up and leave the second spin unrestricted. -/
def sourceSingleEdgeFirstSpinPinned (vertex : Fin 2) : Option Bool :=
  if vertex = 0 then some true else none

/-- The complementary first-spin pinning gives the second source split term. -/
def sourceSingleEdgeFirstSpinPinnedDown (vertex : Fin 2) : Option Bool :=
  if vertex = 0 then some false else none

/-- Pin the endpoints to opposite spins, retaining one disagreeing edge. -/
def sourceSingleEdgeOppositeSpinsPinned (vertex : Fin 2) : Option Bool :=
  if vertex = 0 then some true else some false

theorem empty_graph_hard_core_partition_is_normalized :
    sourceEmptyGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) = 1 := by
  decide +kernel

theorem source_single_edge_has_one_incident_edge_per_vertex :
    sourceSingleEdgeGraph.hasSimpleEdgeEncoding ∧
      sourceSingleEdgeGraph.maximumDegreeAtMost 1 ∧
        ¬sourceSingleEdgeGraph.maximumDegreeAtMost 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hasSimpleEdgeEncoding, sourceSingleEdgeGraph]
  · intro vertex
    have bound :=
      Finset.card_filter_le sourceSingleEdgeGraph.edges
        (fun edge : Fin 2 × Fin 2 =>
          edge.1 = vertex ∨ edge.2 = vertex)
    simpa [degreeAt, sourceSingleEdgeGraph] using bound
  · intro bounded
    have impossible := bounded (0 : Fin 2)
    norm_num [degreeAt, sourceSingleEdgeGraph] at impossible

theorem single_edge_independent_set_sum_excludes_adjacent_occupation :
    sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) = 3 ∧
      unconstrainedOccupationValue (fun _ : Fin 2 => (1 : ℚ)) = 4 := by
  decide +kernel

theorem single_edge_hard_core_sum_realizes_original_vertex_recurrence :
    sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) = 3 ∧
      sourceIsolatedVertexGraph.hardCorePartitionValue
          (fun _ => (1 : ℚ)) = 2 ∧
        sourceEmptyGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) = 1 ∧
          sourceSingleEdgeGraph.hardCorePartitionValue
                (fun _ => (1 : ℚ)) =
            (1 : ℚ) *
                sourceEmptyGraph.hardCorePartitionValue
                  (fun _ => (1 : ℚ)) +
              sourceIsolatedVertexGraph.hardCorePartitionValue
                (fun _ => (1 : ℚ)) := by
  decide +kernel

theorem single_edge_constant_nonvanishing_does_not_control_multivariate_sum :
    sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) ≠ 0 ∧
      sourceSingleEdgeGraph.hardCorePartitionValue
        sourceSingleEdgeCancellationActivity = 0 := by
  decide +kernel

theorem single_edge_hard_core_partition_can_vanish_at_uncontrolled_activity :
    sourceSingleEdgeGraph.hardCorePartitionValue
      (fun _ => (-1 / 2 : ℚ)) = 0 := by
  decide +kernel

theorem single_edge_ising_sum_retains_disagreement_weights_and_pinning :
    sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 / 2 : ℚ) = 3 ∧
      sourceSingleEdgeGraph.pinnedIsingPartitionValue
          sourceSingleEdgeFirstSpinPinned (1 / 2 : ℚ) = 3 / 2 ∧
        sourceSingleEdgeGraph.pinnedIsingPartitionValue
          sourceSingleEdgeOppositeSpinsPinned (1 / 2 : ℚ) = 1 / 2 := by
  decide +kernel

theorem source_pinning_changes_the_actual_induction_complexity :
    unpinnedVertexCount (fun _ : Fin 2 => none) = 2 ∧
      unpinnedVertexCount sourceSingleEdgeFirstSpinPinned = 1 ∧
        unpinnedVertexCount sourceSingleEdgeOppositeSpinsPinned = 0 := by
  decide +kernel

theorem single_edge_ising_sum_realizes_original_pinned_spin_split :
    sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 / 2 : ℚ) =
      sourceSingleEdgeGraph.pinnedIsingPartitionValue
          sourceSingleEdgeFirstSpinPinned (1 / 2 : ℚ) +
        sourceSingleEdgeGraph.pinnedIsingPartitionValue
          sourceSingleEdgeFirstSpinPinnedDown (1 / 2 : ℚ) := by
  decide +kernel

theorem single_edge_unpinned_nonvanishing_does_not_imply_pinned_nonvanishing :
    sourceSingleEdgeGraph.unpinnedIsingPartitionValue (0 : ℚ) ≠ 0 ∧
      sourceSingleEdgeGraph.pinnedIsingPartitionValue
        sourceSingleEdgeOppositeSpinsPinned (0 : ℚ) = 0 := by
  decide +kernel

theorem single_edge_nonzero_pinned_term_does_not_prevent_unpinned_cancellation :
    sourceSingleEdgeGraph.pinnedIsingPartitionValue
          sourceSingleEdgeOppositeSpinsPinned (-1 : ℚ) ≠ 0 ∧
      sourceSingleEdgeGraph.unpinnedIsingPartitionValue (-1 : ℚ) = 0 := by
  decide +kernel

theorem source_independent_set_and_spin_sums_have_different_configurations :
    sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) = 3 ∧
      sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 : ℚ) = 4 ∧
        sourceSingleEdgeGraph.hardCorePartitionValue (fun _ => (1 : ℚ)) ≠
          sourceSingleEdgeGraph.unpinnedIsingPartitionValue (1 : ℚ) := by
  decide +kernel

end FiniteBinaryConfigurationGraph

/--
A selected finite-partition calculation is data-only. It contains no base
proof, induction step, nonvanishing theorem, thermodynamic regularity bridge,
theory-use claim, or physical representation.
-/
structure FinitePartitionNonvanishingCalculationModel
    (System : Type u) (Parameter : Type v) where
  parameter : Parameter
  admissibleSystem : System → Prop
  parameterAdmissibleAt : System → Parameter → Prop
  complexity : System → Nat
  partitionNonzeroAt : System → Parameter → Prop

/--
Proof-free constraint selecting one exact finite-partition calculation. It
contains no base proof, induction step, nonvanishing output, or source token.
-/
structure FinitePartitionNonvanishingConstraint
    (System : Type u) (Parameter : Type v) where
  calculation :
    FinitePartitionNonvanishingCalculationModel System Parameter

/--
Source-sensitive constraint pairing the selected calculation with one typed
paper-local derivation and its proposition-valued realization relation. No
proof that the derivation or finite induction obtains is stored here.
-/
structure FinitePartitionNonvanishingDerivationConstraint
    (System : Type u) (Parameter : Type v)
    (Derivation : Type uDerivation) where
  nonvanishingConstraint :
    FinitePartitionNonvanishingConstraint System Parameter
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated finite-system phenomenon explained by the induction route. It
retains the selected parameter, admissible finite systems, their
system-indexed parameter domain, complexity measure, and partition relation,
but not the base/step derivation that establishes nonvanishing.
-/
structure UniformFinitePartitionNonvanishingPhenomenon
    (System : Type u) (Parameter : Type v) where
  parameter : Parameter
  admissibleSystem : System → Prop
  parameterAdmissibleAt : System → Parameter → Prop
  complexity : System → Nat
  partitionNonzeroAt : System → Parameter → Prop

/-- The theory using the finite induction is distinct from the calculation. -/
structure FinitePartitionNonvanishingTheory
    (Theory : Type uTheory) (System : Type u) (Parameter : Type v) where
  theory : Theory
  calculation :
    FinitePartitionNonvanishingCalculationModel System Parameter

/-- The represented finite-system family is distinct from model and theory. -/
structure FinitePartitionNonvanishingWorld
    (World : Type uWorld) (System : Type u) (Parameter : Type v) where
  world : World
  calculation :
    FinitePartitionNonvanishingCalculationModel System Parameter

/--
Only the finite induction claims common to both source papers transfer.
Finite-stage regularity and every limiting claim are intentionally absent.
-/
inductive FinitePartitionNonvanishingClaim where
  | selectedFinitePartitionData
  | selectedFiniteBaseScope
  | baseNonvanishing
  | inductionStep
  | routeApplicable
  | uniformFiniteNonvanishing
  | establishedFinitePartitionNonvanishing
  | nonvacuousFinitePartitionNonvanishing

/--
Paper-local meanings for a selected induction calculation, its containing
theory, and the finite-system family it represents.
-/
structure FinitePartitionNonvanishingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type u)
    (Parameter : Type v) where
  theoryUsesFinitePartitionModel :
    Theory →
      FinitePartitionNonvanishingCalculationModel System Parameter →
      Prop
  finitePartitionModelRepresentsWorld :
    FinitePartitionNonvanishingCalculationModel System Parameter →
      World → Prop
  theoryClaim :
    Theory →
      FinitePartitionNonvanishingCalculationModel System Parameter →
      FinitePartitionNonvanishingClaim → Prop
  physicalClaim :
    World →
      FinitePartitionNonvanishingCalculationModel System Parameter →
      FinitePartitionNonvanishingClaim → Prop

def finitePartitionNonvanishingTheoryAt
    {Theory : Type uTheory}
    {System : Type u}
    {Parameter : Type v}
    (theory : Theory)
    (calculation :
      FinitePartitionNonvanishingCalculationModel System Parameter) :
    FinitePartitionNonvanishingTheory Theory System Parameter :=
  ⟨theory, calculation⟩

def finitePartitionNonvanishingWorldAt
    {World : Type uWorld}
    {System : Type u}
    {Parameter : Type v}
    (world : World)
    (calculation :
      FinitePartitionNonvanishingCalculationModel System Parameter) :
    FinitePartitionNonvanishingWorld World System Parameter :=
  ⟨world, calculation⟩

structure FinitePartitionNonvanishingContext
    (System : Type u) (Parameter : Type v) where
  selectedParameter : Parameter
  admissibleSystem : System → Prop
  parameterAdmissibleAt : System → Parameter → Prop
  complexity : System → Nat
  partitionNonzeroAt : System → Parameter → Prop

namespace FinitePartitionNonvanishingContext

variable {System : Type u} {Parameter : Type v}

def calculationModelAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (parameter : Parameter) :
    FinitePartitionNonvanishingCalculationModel System Parameter where
  parameter := parameter
  admissibleSystem := context.admissibleSystem
  parameterAdmissibleAt := context.parameterAdmissibleAt
  complexity := context.complexity
  partitionNonzeroAt := context.partitionNonzeroAt

/--
The unique calculation fixed by the context-owned parameter and all four
route-used relation families.
-/
def selectedModel
    (context : FinitePartitionNonvanishingContext System Parameter) :
    FinitePartitionNonvanishingCalculationModel System Parameter :=
  context.calculationModelAt context.selectedParameter

/-- The exact proof-free constraint selected by this context. -/
def selectedFinitePartitionNonvanishingConstraint
    (context : FinitePartitionNonvanishingContext System Parameter) :
    FinitePartitionNonvanishingConstraint System Parameter where
  calculation := context.selectedModel

/-- The selected source-sensitive version of the finite induction constraint. -/
def selectedFinitePartitionNonvanishingDerivationConstraint
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    FinitePartitionNonvanishingDerivationConstraint
      System Parameter Derivation where
  nonvanishingConstraint :=
    context.selectedFinitePartitionNonvanishingConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated finite nonvanishing phenomenon selected by the context. -/
def selectedUniformFinitePartitionNonvanishingPhenomenon
    (context : FinitePartitionNonvanishingContext System Parameter) :
    UniformFinitePartitionNonvanishingPhenomenon System Parameter where
  parameter := context.selectedParameter
  admissibleSystem := context.admissibleSystem
  parameterAdmissibleAt := context.parameterAdmissibleAt
  complexity := context.complexity
  partitionNonzeroAt := context.partitionNonzeroAt

/--
The selected calculation is exactly the context-owned model. This fixes the
parameter, finite-system class, system-indexed parameter domain, complexity
measure, and partition relation without asserting parameter admissibility, a
base case, or an induction step.
-/
def SelectedFinitePartitionSemanticsAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  model = context.selectedModel

/-- The claim-facing selected-data proposition is exact selected semantics. -/
def SelectedFinitePartitionDataAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.SelectedFinitePartitionSemanticsAt model

/--
Exact selected semantics together with an actual admissible complexity-zero
finite system at the selected parameter. This setup includes no claim that the
partition value is nonzero.
-/
def SelectedFiniteBaseScopeAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.SelectedFinitePartitionSemanticsAt model ∧
    ∃ system,
      model.admissibleSystem system ∧
        model.parameterAdmissibleAt system model.parameter ∧
          model.complexity system = 0

def NonzeroForSystemsUpTo
    (_context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (bound : Nat) : Prop :=
  ∀ system,
    model.admissibleSystem system →
      model.parameterAdmissibleAt system model.parameter →
        model.complexity system ≤ bound →
          model.partitionNonzeroAt system model.parameter

def BaseNonvanishingAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.NonzeroForSystemsUpTo model 0

def InductionStepAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  ∀ bound,
    context.NonzeroForSystemsUpTo model bound →
      context.NonzeroForSystemsUpTo model (bound + 1)

def UniformNonvanishingAt
    (_context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  ∀ system,
    model.admissibleSystem system →
      model.parameterAdmissibleAt system model.parameter →
        model.partitionNonzeroAt system model.parameter

def FinitePartitionNonvanishingRouteApplicableAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.SelectedFinitePartitionDataAt model ∧
    context.BaseNonvanishingAt model ∧
      context.InductionStepAt model

def EstablishedFinitePartitionNonvanishingAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.SelectedFinitePartitionDataAt model ∧
    context.BaseNonvanishingAt model ∧
      context.InductionStepAt model ∧
        context.UniformNonvanishingAt model

theorem established_nonvanishing_iff_selected_base_step_and_uniform
    (context : FinitePartitionNonvanishingContext System Parameter)
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter} :
    context.EstablishedFinitePartitionNonvanishingAt model ↔
      context.SelectedFinitePartitionDataAt model ∧
        context.BaseNonvanishingAt model ∧
          context.InductionStepAt model ∧
            context.UniformNonvanishingAt model :=
  Iff.rfl

/--
One actual complexity-zero system lies in the selected finite scope and has a
nonzero partition value at the selected parameter.  This is stronger than a
universal base statement over a possibly empty admissible class.
-/
def RealizedBaseNonvanishingAt
    (_context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  ∃ system,
    model.admissibleSystem system ∧
      model.parameterAdmissibleAt system model.parameter ∧
        model.complexity system = 0 ∧
          model.partitionNonzeroAt system model.parameter

/--
The direct stopping point of the finite induction.  An actual complexity-zero
finite system is present and nonvanishing, while the universal base,
induction step, and uniform finite conclusion all hold at the same model.
Exact equality to the context-selected model remains semantic-selection data
rather than an additional physical fact in this endpoint.
-/
def NonvacuousFinitePartitionNonvanishingAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.RealizedBaseNonvanishingAt model ∧
    context.BaseNonvanishingAt model ∧
      context.InductionStepAt model ∧
        context.UniformNonvanishingAt model

/-!
The ordinary structural projection records the selected finite calculation,
its base/step route, and an actual complexity-zero finite system while
forgetting which paper supplied them. The source-sensitive projection adds a
typed derivation token. Both stop at the situated nonvacuous finite-system
nonvanishing phenomenon; neither supplies finite-volume regularity or a
thermodynamic-limit conclusion.
-/
def toStructuralExplanationContext
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) :
    StructuralExplanationContext
      (FinitePartitionNonvanishingCalculationModel System Parameter)
      (FinitePartitionNonvanishingConstraint System Parameter)
      (UniformFinitePartitionNonvanishingPhenomenon System Parameter)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = context.selectedFinitePartitionNonvanishingConstraint ∧
        regime = () ∧
          context.FinitePartitionNonvanishingRouteApplicableAt candidate ∧
            ∃ system,
              candidate.admissibleSystem system ∧
                candidate.parameterAdmissibleAt
                    system candidate.parameter ∧
                  candidate.complexity system = 0
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          context.selectedUniformFinitePartitionNonvanishingPhenomenon ∧
        regime = () ∧
          context.NonvacuousFinitePartitionNonvanishingAt candidate

def DirectStructuralFinitePartitionNonvanishingExplanationAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model context.selectedUniformFinitePartitionNonvanishingPhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (FinitePartitionNonvanishingCalculationModel System Parameter)
      (FinitePartitionNonvanishingDerivationConstraint
        System Parameter Derivation)
      (UniformFinitePartitionNonvanishingPhenomenon System Parameter)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          context.selectedFinitePartitionNonvanishingDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            context.FinitePartitionNonvanishingRouteApplicableAt candidate ∧
              ∃ system,
                candidate.admissibleSystem system ∧
                  candidate.parameterAdmissibleAt
                      system candidate.parameter ∧
                    candidate.complexity system = 0
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model context.selectedUniformFinitePartitionNonvanishingPhenomenon ()

def FinitePartitionNonvanishingClaimHoldsAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (claim : FinitePartitionNonvanishingClaim) : Prop :=
  match claim with
  | .selectedFinitePartitionData =>
      context.SelectedFinitePartitionDataAt model
  | .selectedFiniteBaseScope =>
      context.SelectedFiniteBaseScopeAt model
  | .baseNonvanishing =>
      context.BaseNonvanishingAt model
  | .inductionStep =>
      context.InductionStepAt model
  | .routeApplicable =>
      context.FinitePartitionNonvanishingRouteApplicableAt model
  | .uniformFiniteNonvanishing =>
      context.UniformNonvanishingAt model
  | .establishedFinitePartitionNonvanishing =>
      context.EstablishedFinitePartitionNonvanishingAt model
  | .nonvacuousFinitePartitionNonvanishing =>
      context.NonvacuousFinitePartitionNonvanishingAt model

def toTheoryModelContext
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter) :
    TheoryModelContext
      (FinitePartitionNonvanishingWorld World System Parameter)
      (FinitePartitionNonvanishingTheory Theory System Parameter)
      (FinitePartitionNonvanishingCalculationModel System Parameter)
      FinitePartitionNonvanishingClaim
      Unit where
  modelOf model theory :=
    model = theory.calculation ∧
      context.SelectedFiniteBaseScopeAt model ∧
        interpretation.theoryUsesFinitePartitionModel theory.theory model
  represents model world _scope :=
    model = world.calculation ∧
      context.SelectedFiniteBaseScopeAt model ∧
        interpretation.finitePartitionModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedFinitePartitionSemanticsAt model ∧
      context.FinitePartitionNonvanishingClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesFinitePartitionModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.finitePartitionModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter)
    (theory : Theory)
    (world : World)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model
      (finitePartitionNonvanishingTheoryAt theory model)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      model
      (finitePartitionNonvanishingWorldAt world model)
      ())

def TheoryModelGroundedFinitePartitionNonvanishingAt
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter)
    (theory : Theory)
    (world : World)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  context.EstablishedFinitePartitionNonvanishingAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

/--
The selected size-indexed family lies inside both the finite-system scope and
the parameter domain of the nonvanishing theorem.
-/
def FiniteFamilyInScopeAt
    {Size : Type w}
    (_context : FinitePartitionNonvanishingContext System Parameter)
    (systemAt : Size → System)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter) : Prop :=
  ∀ size,
    model.admissibleSystem (systemAt size) ∧
      model.parameterAdmissibleAt (systemAt size) model.parameter

/--
This is the paper- or application-specific interpretation that turns
nonvanishing of a selected finite partition function into regularity of the
corresponding finite thermodynamic description.
-/
def FiniteRegularityBridgeAt
    {Size : Type w} {Description : Type x}
    {Control : Type y} {Region : Type z}
    (_context : FinitePartitionNonvanishingContext System Parameter)
    (phase :
      PhaseLimitContext Size Description Control Region)
    (systemAt : Size → System)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (control : Control) : Prop :=
  ∀ size,
    model.admissibleSystem (systemAt size) →
      model.parameterAdmissibleAt (systemAt size) model.parameter →
        model.partitionNonzeroAt (systemAt size) model.parameter →
          phase.regularAt (phase.finiteDescription size) control

theorem base_and_step_make_nonvanishing_route_applicable
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (selected : context.SelectedFinitePartitionDataAt model)
    (base : context.BaseNonvanishingAt model)
    (step : context.InductionStepAt model) :
    context.FinitePartitionNonvanishingRouteApplicableAt model :=
  ⟨selected, base, step⟩

theorem applicable_route_establishes_uniform_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (applicable :
      context.FinitePartitionNonvanishingRouteApplicableAt model) :
    context.UniformNonvanishingAt model := by
  rcases applicable with ⟨selected, base, step⟩
  intro system admissible parameterAdmissible
  have allBounds :
      ∀ bound, context.NonzeroForSystemsUpTo model bound := by
    intro bound
    induction bound with
    | zero =>
        exact base
    | succ bound inductionHypothesis =>
        simpa [Nat.succ_eq_add_one] using step bound inductionHypothesis
  exact
    allBounds (model.complexity system)
      system admissible parameterAdmissible (Nat.le_refl _)

theorem applicable_route_establishes_finite_partition_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (applicable :
      context.FinitePartitionNonvanishingRouteApplicableAt model) :
    context.EstablishedFinitePartitionNonvanishingAt model :=
  ⟨applicable.1, applicable.2.1, applicable.2.2,
    context.applicable_route_establishes_uniform_nonvanishing
      model applicable⟩

/--
An established induction becomes a direct physical nonvanishing statement
only after a paper supplies an actual admissible complexity-zero system.
-/
theorem
    established_nonvanishing_and_base_system_exhibit_nonvacuous_finite_partition_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model)
    (baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0) :
    context.NonvacuousFinitePartitionNonvanishingAt model := by
  rcases baseSystem with
    ⟨system, admissible, parameterAdmissible, zeroComplexity⟩
  exact
    ⟨⟨system, admissible, parameterAdmissible, zeroComplexity,
        established.2.2.2 system admissible parameterAdmissible⟩,
      established.2.1, established.2.2.1, established.2.2.2⟩

/-- The direct endpoint exposes an actually realized base partition value. -/
theorem nonvacuous_nonvanishing_exposes_realized_base
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (nonvacuous :
      context.NonvacuousFinitePartitionNonvanishingAt model) :
    context.RealizedBaseNonvanishingAt model :=
  nonvacuous.1

/--
The raw finite base/step route and an inhabited complexity-zero scope explain
the selected finite nonvanishing phenomenon without assuming an established
or nonvacuous endpoint.
-/
theorem
    applicable_route_and_base_system_realize_structural_finite_partition_nonvanishing_explanation
    (context : FinitePartitionNonvanishingContext System Parameter)
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (route : context.FinitePartitionNonvanishingRouteApplicableAt model)
    (baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0) :
    context.DirectStructuralFinitePartitionNonvanishingExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model context.selectedFinitePartitionNonvanishingConstraint
      context.selectedUniformFinitePartitionNonvanishingPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route, baseSystem⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateRoute, candidateBaseSystem⟩
    have uniform :=
      context.applicable_route_establishes_uniform_nonvanishing
        candidate candidateRoute
    rcases candidateRoute with ⟨_selected, base, step⟩
    rcases candidateBaseSystem with
      ⟨system, admissible, parameterAdmissible, zeroComplexity⟩
    have nonvacuous :
        context.NonvacuousFinitePartitionNonvanishingAt candidate :=
      ⟨⟨system, admissible, parameterAdmissible, zeroComplexity,
          uniform system admissible parameterAdmissible⟩,
        base, step, uniform⟩
    exact
      ⟨rfl, rfl, rfl, nonvacuous⟩

/--
A realized paper derivation, the raw finite induction route, and an actual
base system explain the selected phenomenon without consuming a shared
established endpoint.
-/
theorem
    source_derivation_route_and_base_system_realize_source_structural_finite_partition_nonvanishing_explanation
    (context : FinitePartitionNonvanishingContext System Parameter)
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.FinitePartitionNonvanishingRouteApplicableAt model)
    (baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0) :
    context.DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (context.selectedFinitePartitionNonvanishingDerivationConstraint
        sourceDerivation derivationObtains)
      context.selectedUniformFinitePartitionNonvanishingPhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, route, baseSystem⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute,
        candidateBaseSystem⟩
    have uniform :=
      context.applicable_route_establishes_uniform_nonvanishing
        candidate candidateRoute
    rcases candidateRoute with ⟨_selected, base, step⟩
    rcases candidateBaseSystem with
      ⟨system, admissible, parameterAdmissible, zeroComplexity⟩
    have nonvacuous :
        context.NonvacuousFinitePartitionNonvanishingAt candidate :=
      ⟨⟨system, admissible, parameterAdmissible, zeroComplexity,
          uniform system admissible parameterAdmissible⟩,
        base, step, uniform⟩
    exact
      ⟨rfl, rfl, rfl, nonvacuous⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_finite_partition_nonvanishing_explanation_exposes_derivation
    (context : FinitePartitionNonvanishingContext System Parameter)
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_finite_partition_nonvanishing_explanation_entails_ordinary_explanation
    (context : FinitePartitionNonvanishingContext System Parameter)
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFinitePartitionNonvanishingExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_and_base_system_realize_structural_finite_partition_nonvanishing_explanation
        satisfies.2.2.2.2.1 satisfies.2.2.2.2.2

/-- Structural explanation entails the complete situated finite phenomenon. -/
theorem
    structural_finite_partition_nonvanishing_explanation_entails_nonvacuous_phenomenon
    (context : FinitePartitionNonvanishingContext System Parameter)
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (explanation :
      context.DirectStructuralFinitePartitionNonvanishingExplanationAt
        model) :
    context.NonvacuousFinitePartitionNonvanishingAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model context.selectedUniformFinitePartitionNonvanishingPhenomenon ()
      explanation
  exact obtains.2.2.2

theorem established_nonvanishing_realizes_every_shared_claim
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model)
    (baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0) :
    ∀ claim,
      context.FinitePartitionNonvanishingClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedFinitePartitionData => exact established.1
  | selectedFiniteBaseScope => exact ⟨established.1, baseSystem⟩
  | baseNonvanishing => exact established.2.1
  | inductionStep => exact established.2.2.1
  | routeApplicable =>
      exact ⟨established.1, established.2.1, established.2.2.1⟩
  | uniformFiniteNonvanishing => exact established.2.2.2
  | establishedFinitePartitionNonvanishing => exact established
  | nonvacuousFinitePartitionNonvanishing =>
      exact
        context
          |>.established_nonvanishing_and_base_system_exhibit_nonvacuous_finite_partition_nonvanishing
            model established baseSystem

/--
Ground an exact selected finite-partition calculation with an actual
complexity-zero system in its parameter domain. The nonzero base value,
induction step, and uniform conclusion remain technical outputs rather than
premises of the theory/model/world relation.
-/
theorem theory_model_inputs_establish_grounding
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter)
    (theory : Theory)
    (world : World)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (selectedBaseScope : context.SelectedFiniteBaseScopeAt model)
    (theoryUses :
      interpretation.theoryUsesFinitePartitionModel theory model)
    (represents :
      interpretation.finitePartitionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.FinitePartitionNonvanishingClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.FinitePartitionNonvanishingClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedBaseScope, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedBaseScope, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_finite_base_scope
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter)
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedFiniteBaseScopeAt model :=
  grounding.1.1.2.1

theorem established_nonvanishing_and_grounding_establish_grounded_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter)
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedFinitePartitionNonvanishingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_nonvanishing_exposes_complete_technical_route
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter}
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (grounded :
      context.TheoryModelGroundedFinitePartitionNonvanishingAt
        interpretation theory world model) :
    context.FinitePartitionNonvanishingRouteApplicableAt model :=
  ⟨grounded.1.1, grounded.1.2.1, grounded.1.2.2.1⟩

theorem grounded_nonvanishing_exposes_selected_finite_base_scope
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter}
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (grounded :
      context.TheoryModelGroundedFinitePartitionNonvanishingAt
        interpretation theory world model) :
    context.SelectedFiniteBaseScopeAt model :=
  context.theory_model_grounding_exposes_selected_finite_base_scope
    interpretation grounded.2

theorem grounded_nonvanishing_exposes_uniform_finite_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter}
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (grounded :
      context.TheoryModelGroundedFinitePartitionNonvanishingAt
        interpretation theory world model) :
    context.UniformNonvanishingAt model :=
  grounded.1.2.2.2

theorem grounded_nonvanishing_exposes_theory_and_world_bridges
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter}
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (grounded :
      context.TheoryModelGroundedFinitePartitionNonvanishingAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_nonvanishing_transfers_all_finite_claims
    (context : FinitePartitionNonvanishingContext System Parameter)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePartitionNonvanishingInterpretation
        Theory World System Parameter}
    {theory : Theory}
    {world : World}
    {model :
      FinitePartitionNonvanishingCalculationModel System Parameter}
    (grounded :
      context.TheoryModelGroundedFinitePartitionNonvanishingAt
        interpretation theory world model)
    (baseSystem :
      ∃ system,
        model.admissibleSystem system ∧
          model.parameterAdmissibleAt system model.parameter ∧
            model.complexity system = 0) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (finitePartitionNonvanishingTheoryAt theory model)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (finitePartitionNonvanishingWorldAt world model)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨grounded.1.1,
      context.established_nonvanishing_realizes_every_shared_claim
        model grounded.1 baseSystem claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model
        (finitePartitionNonvanishingTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model
        (finitePartitionNonvanishingWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem base_and_step_establish_uniform_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (selected : context.SelectedFinitePartitionDataAt model)
    (base : context.BaseNonvanishingAt model)
    (step : context.InductionStepAt model) :
    context.UniformNonvanishingAt model :=
  context.applicable_route_establishes_uniform_nonvanishing model
    (context.base_and_step_make_nonvanishing_route_applicable
      model selected base step)

theorem base_and_step_establish_finite_partition_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (selected : context.SelectedFinitePartitionDataAt model)
    (base : context.BaseNonvanishingAt model)
    (step : context.InductionStepAt model) :
    context.EstablishedFinitePartitionNonvanishingAt model :=
  context.applicable_route_establishes_finite_partition_nonvanishing
    model
      (context.base_and_step_make_nonvanishing_route_applicable
        model selected base step)

theorem established_nonvanishing_exposes_complete_route
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.FinitePartitionNonvanishingRouteApplicableAt model :=
  ⟨established.1, established.2.1, established.2.2.1⟩

theorem established_nonvanishing_exposes_selected_finite_partition_data
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.SelectedFinitePartitionDataAt model :=
  established.1

theorem established_nonvanishing_exposes_base_case
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.BaseNonvanishingAt model :=
  established.2.1

theorem established_nonvanishing_exposes_induction_step
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.InductionStepAt model :=
  established.2.2.1

theorem established_nonvanishing_exposes_uniform_nonvanishing
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.UniformNonvanishingAt model :=
  established.2.2.2

theorem established_nonvanishing_exposes_base_and_step
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.BaseNonvanishingAt model ∧
      context.InductionStepAt model :=
  ⟨established.2.1, established.2.2.1⟩

theorem established_nonvanishing_exposes_all_components
    (context : FinitePartitionNonvanishingContext System Parameter)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model) :
    context.SelectedFinitePartitionDataAt model ∧
      context.BaseNonvanishingAt model ∧
        context.InductionStepAt model ∧
          context.UniformNonvanishingAt model :=
  established

theorem established_nonvanishing_and_regularity_bridge_establish_finite_stages
    {Size : Type w} {Description : Type x}
    {Control : Type y} {Region : Type z}
    (context : FinitePartitionNonvanishingContext System Parameter)
    (phase :
      PhaseLimitContext Size Description Control Region)
    (systemAt : Size → System)
    (model :
      FinitePartitionNonvanishingCalculationModel System Parameter)
    (control : Control)
    (established :
      context.EstablishedFinitePartitionNonvanishingAt model)
    (scope : context.FiniteFamilyInScopeAt systemAt model)
    (bridge :
      context.FiniteRegularityBridgeAt
        phase systemAt model control) :
    phase.FiniteStagesRegularAt control := by
  intro size
  have inScope := scope size
  exact
    bridge size inScope.1 inScope.2
      (established.2.2.2 (systemAt size) inScope.1 inScope.2)

namespace Countermodels

def baseWithoutStep :
    FinitePartitionNonvanishingContext Bool Unit where
  selectedParameter := ()
  admissibleSystem := fun _ => True
  parameterAdmissibleAt := fun _ _ => True
  complexity := fun system => if system then 1 else 0
  partitionNonzeroAt := fun system _ => system = false

def baseWithoutStepModel :=
  baseWithoutStep.selectedModel

theorem base_case_does_not_supply_induction_step :
    baseWithoutStep.BaseNonvanishingAt baseWithoutStepModel ∧
      ¬baseWithoutStep.InductionStepAt baseWithoutStepModel := by
  constructor
  · intro system admissible parameterAdmissible complexity
    simp [baseWithoutStepModel, selectedModel, calculationModelAt,
      baseWithoutStep]
      at complexity ⊢
    exact complexity
  · intro step
    have base :
        baseWithoutStep.NonzeroForSystemsUpTo
          baseWithoutStepModel 0 := by
      intro system admissible parameterAdmissible complexity
      simp [baseWithoutStepModel, selectedModel, calculationModelAt,
        baseWithoutStep]
        at complexity ⊢
      exact complexity
    have advanced := step 0 base true trivial trivial
    simp [baseWithoutStepModel, selectedModel, calculationModelAt,
      baseWithoutStep]
      at advanced

theorem base_case_without_step_is_not_route_applicable :
    baseWithoutStep.BaseNonvanishingAt baseWithoutStepModel ∧
      ¬baseWithoutStep.FinitePartitionNonvanishingRouteApplicableAt
        baseWithoutStepModel := by
  have separation := base_case_does_not_supply_induction_step
  exact
    ⟨separation.1, fun applicable => separation.2 applicable.2.2⟩

def stepWithoutBase :
    FinitePartitionNonvanishingContext Unit Unit where
  selectedParameter := ()
  admissibleSystem := fun _ => True
  parameterAdmissibleAt := fun _ _ => True
  complexity := fun _ => 0
  partitionNonzeroAt := fun _ _ => False

def stepWithoutBaseModel :=
  stepWithoutBase.selectedModel

theorem induction_step_does_not_supply_base_case :
    stepWithoutBase.InductionStepAt stepWithoutBaseModel ∧
      ¬stepWithoutBase.BaseNonvanishingAt stepWithoutBaseModel := by
  constructor
  · intro bound hypothesis system admissible parameterAdmissible complexity
    exact
      hypothesis system admissible parameterAdmissible
        (Nat.zero_le bound)
  · intro base
    exact base () trivial trivial (Nat.le_refl 0)

theorem implication_valued_step_without_base_is_not_route_applicable :
    stepWithoutBase.InductionStepAt stepWithoutBaseModel ∧
      ¬stepWithoutBase.FinitePartitionNonvanishingRouteApplicableAt
        stepWithoutBaseModel := by
  have separation := induction_step_does_not_supply_base_case
  exact
    ⟨separation.1, fun applicable => separation.2 applicable.2.1⟩

def admissibleSystemScope :
    FinitePartitionNonvanishingContext Bool Unit where
  selectedParameter := ()
  admissibleSystem := fun system => system = false
  parameterAdmissibleAt := fun _ _ => True
  complexity := fun _ => 0
  partitionNonzeroAt := fun system _ => system = false

def admissibleSystemModel :=
  admissibleSystemScope.selectedModel

theorem uniform_nonvanishing_does_not_cover_inadmissible_systems :
    admissibleSystemScope.UniformNonvanishingAt admissibleSystemModel ∧
      ¬admissibleSystemScope.partitionNonzeroAt true () := by
  constructor
  · intro system admissible parameterAdmissible
    exact admissible
  · simp [admissibleSystemScope]

def admissibleParameterScope :
    FinitePartitionNonvanishingContext Unit Bool where
  selectedParameter := false
  admissibleSystem := fun _ => True
  parameterAdmissibleAt := fun _ parameter => parameter = true
  complexity := fun _ => 0
  partitionNonzeroAt := fun _ parameter => parameter = true

def inadmissibleParameterModel :=
  admissibleParameterScope.selectedModel

theorem uniform_nonvanishing_does_not_assert_outside_parameter_domain :
    admissibleParameterScope.UniformNonvanishingAt
        inadmissibleParameterModel ∧
      ¬admissibleParameterScope.partitionNonzeroAt () false := by
  constructor
  · intro system admissible parameterAdmissible
    exact parameterAdmissible
  · simp [admissibleParameterScope]

/--
An empty selected parameter domain can make the universal induction statement
vacuously true.  It cannot reach the direct endpoint, which requires an
actual admissible complexity-zero system at that parameter.
-/
theorem
    empty_parameter_scope_can_establish_only_vacuous_uniform_nonvanishing :
    admissibleParameterScope.EstablishedFinitePartitionNonvanishingAt
        inadmissibleParameterModel ∧
      ¬admissibleParameterScope.NonvacuousFinitePartitionNonvanishingAt
        inadmissibleParameterModel := by
  have established :
      admissibleParameterScope.EstablishedFinitePartitionNonvanishingAt
        inadmissibleParameterModel := by
    apply
      admissibleParameterScope
        |>.base_and_step_establish_finite_partition_nonvanishing
          inadmissibleParameterModel
    · rfl
    · intro system admissible parameterAdmissible complexity
      simp [inadmissibleParameterModel, selectedModel, calculationModelAt,
        admissibleParameterScope] at parameterAdmissible
    · intro bound hypothesis system admissible parameterAdmissible complexity
      simp [inadmissibleParameterModel, selectedModel, calculationModelAt,
        admissibleParameterScope] at parameterAdmissible
  refine ⟨established, ?_⟩
  rintro ⟨⟨system, admissible, parameterAdmissible, complexity,
    nonzero⟩, base, step, uniform⟩
  simp [inadmissibleParameterModel, selectedModel, calculationModelAt,
    admissibleParameterScope] at parameterAdmissible

def universallyNonzero :
    FinitePartitionNonvanishingContext Unit Unit where
  selectedParameter := ()
  admissibleSystem := fun _ => True
  parameterAdmissibleAt := fun _ _ => True
  complexity := fun _ => 0
  partitionNonzeroAt := fun _ _ => True

def universallyNonzeroModel :=
  universallyNonzero.selectedModel

theorem universally_nonzero_route_is_established :
    universallyNonzero.EstablishedFinitePartitionNonvanishingAt
      universallyNonzeroModel := by
  apply
    universallyNonzero.base_and_step_establish_finite_partition_nonvanishing
  · rfl
  · intro system admissible parameterAdmissible complexity
    trivial
  · intro bound nonzero system admissible parameterAdmissible complexity
    trivial

theorem universally_nonzero_has_actual_base_system :
    ∃ system,
      universallyNonzeroModel.admissibleSystem system ∧
        universallyNonzeroModel.parameterAdmissibleAt
            system universallyNonzeroModel.parameter ∧
          universallyNonzeroModel.complexity system = 0 := by
  exact ⟨(), trivial, trivial, rfl⟩

theorem universally_nonzero_realizes_ordinary_structural_explanation :
    universallyNonzero.DirectStructuralFinitePartitionNonvanishingExplanationAt
      universallyNonzeroModel :=
  universallyNonzero
    |>.applicable_route_and_base_system_realize_structural_finite_partition_nonvanishing_explanation
      ⟨universally_nonzero_route_is_established.1,
        universally_nonzero_route_is_established.2.1,
        universally_nonzero_route_is_established.2.2.1⟩
      universally_nonzero_has_actual_base_system

def absentFinitePartitionDerivation : Unit → Prop :=
  fun _ => False

/--
A completed finite induction and its ordinary structural explanation do not
manufacture a paper-local derivation. Source-sensitive explanation is
strictly stronger.
-/
theorem
    completed_nonvanishing_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    universallyNonzero.EstablishedFinitePartitionNonvanishingAt
        universallyNonzeroModel ∧
      universallyNonzero.DirectStructuralFinitePartitionNonvanishingExplanationAt
          universallyNonzeroModel ∧
        ¬universallyNonzero.DirectSourceStructuralFinitePartitionNonvanishingExplanationAt
          universallyNonzeroModel () absentFinitePartitionDerivation := by
  refine
    ⟨universally_nonzero_route_is_established,
      universally_nonzero_realizes_ordinary_structural_explanation, ?_⟩
  intro sourceExplanation
  exact
    universallyNonzero
      |>.source_structural_finite_partition_nonvanishing_explanation_exposes_derivation
        sourceExplanation

def nonvanishingWithoutFiniteRegularity :
    PhaseLimitContext Unit Unit Unit Unit where
  finiteDescription := fun _ => ()
  limitingDescription := ()
  regularAt := fun _ _ => False
  singularAt := fun _ _ => False
  exceptionalAt := fun _ _ => False
  contains := fun _ _ => True
  eventually := fun property => property ()

theorem nonvanishing_does_not_supply_a_finite_regularity_bridge :
    universallyNonzero.EstablishedFinitePartitionNonvanishingAt
        universallyNonzeroModel ∧
      ¬universallyNonzero.FiniteRegularityBridgeAt
        nonvanishingWithoutFiniteRegularity (fun _ => ())
          universallyNonzeroModel () := by
  refine ⟨universally_nonzero_route_is_established, ?_⟩
  intro bridge
  exact bridge () trivial trivial trivial

def finiteRegularButSingularLimit :
    PhaseLimitContext Unit Bool Unit Unit where
  finiteDescription := fun _ => false
  limitingDescription := true
  regularAt := fun description _ => description = false
  singularAt := fun description _ => description = true
  exceptionalAt := fun _ _ => False
  contains := fun _ _ => True
  eventually := fun property => property ()

theorem universally_nonzero_family_is_in_scope :
    universallyNonzero.FiniteFamilyInScopeAt
      (fun _ : Unit => ()) universallyNonzeroModel := by
  intro size
  exact ⟨trivial, trivial⟩

theorem universally_nonzero_family_has_finite_regularity_bridge :
    universallyNonzero.FiniteRegularityBridgeAt
      finiteRegularButSingularLimit (fun _ : Unit => ())
        universallyNonzeroModel () := by
  intro size admissible parameterAdmissible nonzero
  rfl

theorem finite_partition_nonvanishing_with_finite_regularity_does_not_force_limit_regularity :
    universallyNonzero.EstablishedFinitePartitionNonvanishingAt
        universallyNonzeroModel ∧
      universallyNonzero.FiniteFamilyInScopeAt
        (fun _ : Unit => ()) universallyNonzeroModel ∧
      universallyNonzero.FiniteRegularityBridgeAt
        finiteRegularButSingularLimit (fun _ : Unit => ())
          universallyNonzeroModel () ∧
      finiteRegularButSingularLimit.SingularityAppearsOnlyInLimit () ∧
      ¬finiteRegularButSingularLimit.regularAt
        finiteRegularButSingularLimit.limitingDescription () := by
  have finiteRegularity :
      finiteRegularButSingularLimit.FiniteStagesRegularAt () :=
    universallyNonzero
      |>.established_nonvanishing_and_regularity_bridge_establish_finite_stages
        finiteRegularButSingularLimit (fun _ : Unit => ())
          universallyNonzeroModel ()
          universally_nonzero_route_is_established
          universally_nonzero_family_is_in_scope
          universally_nonzero_family_has_finite_regularity_bridge
  exact
    ⟨universally_nonzero_route_is_established,
      universally_nonzero_family_is_in_scope,
      universally_nonzero_family_has_finite_regularity_bridge,
      ⟨finiteRegularity, rfl⟩,
      by simp [finiteRegularButSingularLimit]⟩

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedNonvanishing :
    FinitePartitionNonvanishingInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesFinitePartitionModel := fun _ _ => True
  finitePartitionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedFinitePartitionNonvanishing
  physicalClaim := fun _ _ _ => True

theorem completed_nonvanishing_does_not_supply_theory_model_grounding :
    universallyNonzero.EstablishedFinitePartitionNonvanishingAt
        universallyNonzeroModel ∧
      ¬universallyNonzero.TheoryModelGroundingAt
        theoryRejectsEstablishedNonvanishing
        .selected .selected universallyNonzeroModel := by
  refine ⟨universally_nonzero_route_is_established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      FinitePartitionNonvanishingClaim.establishedFinitePartitionNonvanishing
      ⟨rfl, universally_nonzero_route_is_established⟩
  exact transferred.2 rfl

def allFiniteNonvanishingClaimsDeclaredTrue :
    FinitePartitionNonvanishingInterpretation
      TestTheory TestWorld Bool Unit where
  theoryUsesFinitePartitionModel := fun _ _ => True
  finitePartitionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutNonvanishingRoute :
    baseWithoutStep.TheoryModelGroundingAt
      allFiniteNonvanishingClaimsDeclaredTrue
        .selected .selected baseWithoutStepModel := by
  apply
    baseWithoutStep
      |>.theory_model_inputs_establish_grounding
        allFiniteNonvanishingClaimsDeclaredTrue
          .selected .selected baseWithoutStepModel
  · exact ⟨rfl, false, trivial, trivial, rfl⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_nonvanishing_route :
    baseWithoutStep.TheoryModelGroundingAt
        allFiniteNonvanishingClaimsDeclaredTrue
          .selected .selected baseWithoutStepModel ∧
      ¬baseWithoutStep.FinitePartitionNonvanishingRouteApplicableAt
        baseWithoutStepModel :=
  ⟨declaredGroundingWithoutNonvanishingRoute,
    fun route => base_case_does_not_supply_induction_step.2 route.2.2⟩

theorem selected_finite_base_scope_can_ground_without_induction_output :
    baseWithoutStep.TheoryModelGroundingAt
        allFiniteNonvanishingClaimsDeclaredTrue
          .selected .selected baseWithoutStepModel ∧
      baseWithoutStep.SelectedFiniteBaseScopeAt baseWithoutStepModel ∧
        ¬baseWithoutStep.InductionStepAt baseWithoutStepModel ∧
          ¬baseWithoutStep.EstablishedFinitePartitionNonvanishingAt
            baseWithoutStepModel := by
  have noStep := base_case_does_not_supply_induction_step.2
  refine
    ⟨declaredGroundingWithoutNonvanishingRoute,
      ⟨rfl, false, trivial, trivial, rfl⟩, noStep, ?_⟩
  intro established
  exact noStep established.2.2.1

theorem theory_and_world_nonvanishing_claims_do_not_reconstruct_route :
    let calculation := baseWithoutStepModel
    let semantic :=
      baseWithoutStep.toTheoryModelContext
        allFiniteNonvanishingClaimsDeclaredTrue
    (∀ claim,
      semantic.theoryEntails
          (finitePartitionNonvanishingTheoryAt
            TestTheory.selected calculation)
          claim () ∧
        semantic.trueIn
            (finitePartitionNonvanishingWorldAt
              TestWorld.selected calculation)
            claim ()) ∧
        ¬baseWithoutStep.EstablishedFinitePartitionNonvanishingAt
          calculation := by
  dsimp
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact base_case_does_not_supply_induction_step.2 established.2.2.1

def emptyParameterClaimsDeclaredTrue :
    FinitePartitionNonvanishingInterpretation
      TestTheory TestWorld Unit Bool where
  theoryUsesFinitePartitionModel := fun _ _ => True
  finitePartitionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem nonvanishing_outputs_without_selected_base_scope_cannot_ground :
    admissibleParameterScope.EstablishedFinitePartitionNonvanishingAt
        inadmissibleParameterModel ∧
      ¬admissibleParameterScope.SelectedFiniteBaseScopeAt
          inadmissibleParameterModel ∧
        ¬admissibleParameterScope.TheoryModelGroundingAt
          emptyParameterClaimsDeclaredTrue
            .selected .selected inadmissibleParameterModel := by
  have established :=
    empty_parameter_scope_can_establish_only_vacuous_uniform_nonvanishing.1
  have noScope :
      ¬admissibleParameterScope.SelectedFiniteBaseScopeAt
        inadmissibleParameterModel := by
    rintro ⟨_selected, system, _admissible, parameterAdmissible,
      _complexity⟩
    simp [inadmissibleParameterModel, selectedModel, calculationModelAt,
      admissibleParameterScope] at parameterAdmissible
  refine ⟨established, noScope, ?_⟩
  intro grounding
  exact noScope
    (admissibleParameterScope
      |>.theory_model_grounding_exposes_selected_finite_base_scope
        emptyParameterClaimsDeclaredTrue grounding)

def selectedDataContext :
    FinitePartitionNonvanishingContext Bool Bool where
  selectedParameter := true
  admissibleSystem := fun system => system = false
  parameterAdmissibleAt := fun _ parameter => parameter = true
  complexity := fun system => if system then 1 else 0
  partitionNonzeroAt :=
    fun system parameter => system = false ∧ parameter = true

def selectedFinitePartitionModel :=
  selectedDataContext.selectedModel

def changedParameterModel :
    FinitePartitionNonvanishingCalculationModel Bool Bool :=
  { selectedFinitePartitionModel with parameter := false }

def changedAdmissibleSystemModel :
    FinitePartitionNonvanishingCalculationModel Bool Bool :=
  { selectedFinitePartitionModel with
    admissibleSystem := fun _ => True }

def changedParameterDomainModel :
    FinitePartitionNonvanishingCalculationModel Bool Bool :=
  { selectedFinitePartitionModel with
    parameterAdmissibleAt := fun _ _ => False }

def changedComplexityModel :
    FinitePartitionNonvanishingCalculationModel Bool Bool :=
  { selectedFinitePartitionModel with
    complexity := fun _ => 1 }

def changedPartitionRelationModel :
    FinitePartitionNonvanishingCalculationModel Bool Bool :=
  { selectedFinitePartitionModel with
    partitionNonzeroAt := fun _ _ => False }

theorem selected_system_domain_complexity_and_partition_relation_are_not_semantically_inert :
    selectedDataContext.SelectedFinitePartitionSemanticsAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedAdmissibleSystemModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedParameterDomainModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedComplexityModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedPartitionRelationModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atTrue :=
      congrArg (fun model => model.admissibleSystem true) selected
    simp [changedAdmissibleSystemModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext] at atTrue
  · intro selected
    have atTrue :=
      congrArg
        (fun model => model.parameterAdmissibleAt false true)
        selected
    simp [changedParameterDomainModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext] at atTrue
  · intro selected
    have atFalse : 1 = 0 := by
      simpa [changedComplexityModel, selectedFinitePartitionModel,
        selectedModel, calculationModelAt, selectedDataContext] using
          congrArg (fun model => model.complexity false) selected
    exact Nat.one_ne_zero atFalse
  · intro selected
    have atFalse : False = True := by
      simpa [changedPartitionRelationModel, selectedFinitePartitionModel,
        selectedModel, calculationModelAt, selectedDataContext] using
          congrArg
            (fun model => model.partitionNonzeroAt false true)
            selected
    exact Eq.mpr atFalse trivial

/--
The finite Bool model has an actual admissible complexity-zero system and
realizes the complete direct finite-partition nonvanishing endpoint.
-/
theorem
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing :
    selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
      selectedFinitePartitionModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨false, rfl, rfl, rfl, by simp [selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext]⟩
  · intro system admissible parameterAdmissible complexity
    simp [selectedFinitePartitionModel, selectedModel, calculationModelAt,
      selectedDataContext] at admissible parameterAdmissible complexity ⊢
    exact admissible
  · intro bound hypothesis system admissible parameterAdmissible complexity
    simp [selectedFinitePartitionModel, selectedModel, calculationModelAt,
      selectedDataContext] at admissible parameterAdmissible complexity ⊢
    exact admissible
  · intro system admissible parameterAdmissible
    simp [selectedFinitePartitionModel, selectedModel, calculationModelAt,
      selectedDataContext] at admissible parameterAdmissible ⊢
    exact admissible

/--
Every retained parameter or relation family changes the direct endpoint, not
merely equality with the context-selected record.
-/
theorem
    all_five_finite_partition_components_directly_change_nonvacuous_nonvanishing :
    (selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        changedParameterModel) ∧
    (selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        changedAdmissibleSystemModel) ∧
    (selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        changedParameterDomainModel) ∧
    (selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        changedComplexityModel) ∧
    (selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
        changedPartitionRelationModel) := by
  have direct :=
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing
  refine ⟨⟨direct, ?_⟩, ⟨direct, ?_⟩, ⟨direct, ?_⟩,
    ⟨direct, ?_⟩, ⟨direct, ?_⟩⟩
  · rintro ⟨⟨system, admissible, parameterAdmissible, complexity,
      nonzero⟩, base, step, uniform⟩
    simp [changedParameterModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext]
      at parameterAdmissible
  · intro changed
    have nonzero := changed.2.2.2 true (by
      simp [changedAdmissibleSystemModel, selectedFinitePartitionModel,
        selectedModel, calculationModelAt, selectedDataContext]) (by
      simp [changedAdmissibleSystemModel, selectedFinitePartitionModel,
        selectedModel, calculationModelAt, selectedDataContext])
    simp [changedAdmissibleSystemModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext] at nonzero
  · rintro ⟨⟨system, admissible, parameterAdmissible, complexity,
      nonzero⟩, base, step, uniform⟩
    simp [changedParameterDomainModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext]
      at parameterAdmissible
  · rintro ⟨⟨system, admissible, parameterAdmissible, complexity,
      nonzero⟩, base, step, uniform⟩
    simp [changedComplexityModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext] at complexity
  · rintro ⟨⟨system, admissible, parameterAdmissible, complexity,
      nonzero⟩, base, step, uniform⟩
    simp [changedPartitionRelationModel, selectedFinitePartitionModel,
      selectedModel, calculationModelAt, selectedDataContext] at nonzero

theorem selected_finite_partition_parameter_is_distinct :
    selectedDataContext.SelectedFinitePartitionSemanticsAt
        selectedFinitePartitionModel ∧
      selectedFinitePartitionModel ≠ changedParameterModel := by
  refine ⟨rfl, ?_⟩
  intro equal
  have changed := congrArg (fun model => model.parameter) equal
  simp [changedParameterModel, selectedFinitePartitionModel,
    selectedModel, calculationModelAt, selectedDataContext] at changed

theorem selected_finite_partition_parameter_is_not_semantically_inert :
    selectedDataContext.SelectedFinitePartitionSemanticsAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedParameterModel := by
  refine ⟨rfl, ?_⟩
  intro selected
  have changed := congrArg (fun model => model.parameter) selected
  simp [changedParameterModel, selectedFinitePartitionModel,
    selectedModel, calculationModelAt, selectedDataContext] at changed

theorem selected_finite_partition_parameter_and_relations_are_not_semantically_inert :
    (selectedDataContext.SelectedFinitePartitionSemanticsAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedParameterModel) ∧
    (selectedDataContext.SelectedFinitePartitionSemanticsAt
        selectedFinitePartitionModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedAdmissibleSystemModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedParameterDomainModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedComplexityModel ∧
      ¬selectedDataContext.SelectedFinitePartitionSemanticsAt
        changedPartitionRelationModel) :=
  ⟨selected_finite_partition_parameter_is_not_semantically_inert,
    selected_system_domain_complexity_and_partition_relation_are_not_semantically_inert⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalFinitePartitionSource where
  | petersRegts2017HardCoreActivity
  | liuSinclairSrivastava2018IsingInteraction
deriving DecidableEq, Repr

inductive PhysicalFinitePartitionModel where
  | hardCoreIndependentSets
  | zeroFieldFerromagneticIsing
  | zeroFieldAntiferromagneticIsing
  | zeroFieldInfiniteTemperatureIsing
deriving DecidableEq, Repr

inductive PhysicalFinitePartitionZeroKind where
  | hardCoreActivity
  | fisherInteraction
  | leeYangExternalField
deriving DecidableEq, Repr

inductive PhysicalFinitePartitionRecurrence where
  | independentSetOccupationRatio
  | pinnedIsingSelfAvoidingWalk
deriving DecidableEq, Repr

inductive PhysicalFinitePartitionInterpretiveClaim where
  | selectedFiniteZeroFreeInductionIsEstablished
  | zeroContractionMarginIncludesTreeThresholdEndpoint
  | univariateHardCoreDomainImpliesLiteralMultivariateProductDomain
  | internalRecurrenceClosureAutomaticallyControlsTheFinalRoot
  | nonzeroPinnedContributionsAutomaticallyAvoidCancellation
  | fisherInteractionZerosAreLeeYangFieldZeros
  | realTreeUniquenessAutomaticallySuppliesComplexContraction
  | ferromagneticAndAntiferromagneticParametersHaveTheSamePhysicalMeaning
  | finiteZeroFreenessAutomaticallyEstablishesThermodynamicAnalyticity
  | finiteZeroFreenessAutomaticallyEstablishesAPhaseTransition
  | finiteZeroFreenessAutomaticallyProvesCorrelationDecay
  | zeroFreeDomainAutomaticallySuppliesAnApproximationAlgorithm
deriving DecidableEq, Repr

structure PhysicalFinitePartitionReadout where
  source : PhysicalFinitePartitionSource
  model : PhysicalFinitePartitionModel
  zeroKind : PhysicalFinitePartitionZeroKind
  recurrence : PhysicalFinitePartitionRecurrence
  maximumDegree : Nat
  internalRecurrenceArity : Nat
  finalRecurrenceArity : Nat
  parentComplexity : Nat
  childComplexity : Nat
  baseComplexity : Nat
  pinnedBaseEdgeExponent : Nat
  selectedRealParameter : ℚ
  nearbyComplexParameter : ℚ
  complexNeighborhoodRadius : ℚ
  hardCoreTreeThreshold : ℚ
  isingUniquenessLowerEndpoint : ℚ
  isingUniquenessUpperEndpoint : ℚ
  hardCoreParentPartition : ℚ
  hardCoreRemovedVertexPartition : ℚ
  hardCoreRemovedClosedNeighborhoodPartition : ℚ
  hardCoreOccupationRatio : ℚ
  hardCoreInternalChildRatio : ℚ
  hardCoreInternalRecurrenceValue : ℚ
  hardCoreFinalRecurrenceValue : ℚ
  pinnedPlusContribution : ℚ
  pinnedMinusContribution : ℚ
  pinnedRatio : ℚ
  pinnedParentPartition : ℚ
  pinnedBasePartition : ℚ
  isingRecurrenceInput : ℚ
  isingRecurrenceKernelValue : ℚ
  isingRecurrenceSpinExponent : Nat
  isingRecurrenceValue : ℚ
  realContractionCoefficient : ℚ
  complexContractionCoefficient : ℚ
  cancellationRatio : ℚ
  domainContainsInitialRatio : Bool
  domainExcludesCancellationRatio : Bool
  internalRecurrencePreservesDomain : Bool
  finalRootAvoidsCancellation : Bool
  sourceSpecificDerivationObtains : Bool
  complexContractionExtensionEstablished : Bool
  hardCoreDoubleLogCoordinateUsed : Bool
  isingLogRatioCoordinateUsed : Bool
  controlledMultivariateTubeAvailable : Bool
  literalMultivariateProductDomainZeroFree : Bool
  literalMultivariateCounterexampleAvailable : Bool
  counterexampleRootRatio : ℚ
  counterexamplePartitionValue : ℚ
  thresholdEndpointIncluded : Bool
  nearbyThresholdZeroAvailable : Bool
  arbitraryPinnedVerticesAdmitted : Bool
  zeroExternalFieldFixed : Bool
  correlationDecayUsedAsInput : Bool
  zeroFreeToCorrelationDecayConverseEstablished : Bool
  thermodynamicLimitAnalyticityEstablished : Bool
  phaseTransitionEstablished : Bool
  externalApproximationBridgeAvailable : Bool
  deterministicApproximationAlgorithmEstablished : Bool

def physicalPetersRegts2017HardCoreReadout :
    PhysicalFinitePartitionReadout where
  source := .petersRegts2017HardCoreActivity
  model := .hardCoreIndependentSets
  zeroKind := .hardCoreActivity
  recurrence := .independentSetOccupationRatio
  maximumDegree := 3
  internalRecurrenceArity := 2
  finalRecurrenceArity := 3
  parentComplexity := 2
  childComplexity := 1
  baseComplexity := 0
  pinnedBaseEdgeExponent := 0
  selectedRealParameter := 1
  nearbyComplexParameter := 17 / 16
  complexNeighborhoodRadius := 1 / 4
  hardCoreTreeThreshold := 4
  isingUniquenessLowerEndpoint := 0
  isingUniquenessUpperEndpoint := 0
  hardCoreParentPartition := 3
  hardCoreRemovedVertexPartition := 2
  hardCoreRemovedClosedNeighborhoodPartition := 1
  hardCoreOccupationRatio := 1 / 2
  hardCoreInternalChildRatio := 1
  hardCoreInternalRecurrenceValue := 1 / 4
  hardCoreFinalRecurrenceValue := 1 / 8
  pinnedPlusContribution := 0
  pinnedMinusContribution := 0
  pinnedRatio := 0
  pinnedParentPartition := 0
  pinnedBasePartition := 0
  isingRecurrenceInput := 0
  isingRecurrenceKernelValue := 0
  isingRecurrenceSpinExponent := 0
  isingRecurrenceValue := 0
  realContractionCoefficient := 1 / 2
  complexContractionCoefficient := 3 / 4
  cancellationRatio := -1
  domainContainsInitialRatio := true
  domainExcludesCancellationRatio := true
  internalRecurrencePreservesDomain := true
  finalRootAvoidsCancellation := true
  sourceSpecificDerivationObtains := true
  complexContractionExtensionEstablished := true
  hardCoreDoubleLogCoordinateUsed := true
  isingLogRatioCoordinateUsed := false
  controlledMultivariateTubeAvailable := true
  literalMultivariateProductDomainZeroFree := false
  literalMultivariateCounterexampleAvailable := true
  counterexampleRootRatio := -1
  counterexamplePartitionValue := 0
  thresholdEndpointIncluded := false
  nearbyThresholdZeroAvailable := true
  arbitraryPinnedVerticesAdmitted := false
  zeroExternalFieldFixed := false
  correlationDecayUsedAsInput := true
  zeroFreeToCorrelationDecayConverseEstablished := false
  thermodynamicLimitAnalyticityEstablished := false
  phaseTransitionEstablished := false
  externalApproximationBridgeAvailable := false
  deterministicApproximationAlgorithmEstablished := false

def physicalLiuSinclairSrivastava2018FerromagneticReadout :
    PhysicalFinitePartitionReadout where
  source := .liuSinclairSrivastava2018IsingInteraction
  model := .zeroFieldFerromagneticIsing
  zeroKind := .fisherInteraction
  recurrence := .pinnedIsingSelfAvoidingWalk
  maximumDegree := 3
  internalRecurrenceArity := 2
  finalRecurrenceArity := 3
  parentComplexity := 2
  childComplexity := 1
  baseComplexity := 0
  pinnedBaseEdgeExponent := 2
  selectedRealParameter := 1 / 2
  nearbyComplexParameter := 9 / 16
  complexNeighborhoodRadius := 1 / 8
  hardCoreTreeThreshold := 0
  isingUniquenessLowerEndpoint := 1 / 3
  isingUniquenessUpperEndpoint := 3
  hardCoreParentPartition := 0
  hardCoreRemovedVertexPartition := 0
  hardCoreRemovedClosedNeighborhoodPartition := 0
  hardCoreOccupationRatio := 0
  hardCoreInternalChildRatio := 0
  hardCoreInternalRecurrenceValue := 0
  hardCoreFinalRecurrenceValue := 0
  pinnedPlusContribution := 2
  pinnedMinusContribution := 3
  pinnedRatio := 2 / 3
  pinnedParentPartition := 5
  pinnedBasePartition := 1 / 4
  isingRecurrenceInput := 2
  isingRecurrenceKernelValue := 5 / 4
  isingRecurrenceSpinExponent := 1
  isingRecurrenceValue := 5 / 8
  realContractionCoefficient := 1 / 2
  complexContractionCoefficient := 3 / 4
  cancellationRatio := -1
  domainContainsInitialRatio := true
  domainExcludesCancellationRatio := true
  internalRecurrencePreservesDomain := true
  finalRootAvoidsCancellation := true
  sourceSpecificDerivationObtains := true
  complexContractionExtensionEstablished := true
  hardCoreDoubleLogCoordinateUsed := false
  isingLogRatioCoordinateUsed := true
  controlledMultivariateTubeAvailable := false
  literalMultivariateProductDomainZeroFree := false
  literalMultivariateCounterexampleAvailable := false
  counterexampleRootRatio := 0
  counterexamplePartitionValue := 0
  thresholdEndpointIncluded := false
  nearbyThresholdZeroAvailable := false
  arbitraryPinnedVerticesAdmitted := true
  zeroExternalFieldFixed := true
  correlationDecayUsedAsInput := true
  zeroFreeToCorrelationDecayConverseEstablished := false
  thermodynamicLimitAnalyticityEstablished := false
  phaseTransitionEstablished := false
  externalApproximationBridgeAvailable := false
  deterministicApproximationAlgorithmEstablished := false

def physicalLiuSinclairSrivastava2018AntiferromagneticReadout :
    PhysicalFinitePartitionReadout :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
    model := .zeroFieldAntiferromagneticIsing
    selectedRealParameter := 2
    nearbyComplexParameter := 33 / 16
    pinnedBasePartition := 4
    isingRecurrenceKernelValue := 4 / 5
    isingRecurrenceValue := 8 / 5 }

def physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout :
    PhysicalFinitePartitionReadout :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
    model := .zeroFieldInfiniteTemperatureIsing
    selectedRealParameter := 1
    nearbyComplexParameter := 17 / 16
    pinnedBasePartition := 1
    isingRecurrenceKernelValue := 1
    isingRecurrenceValue := 1 }

def PhysicalFinitePartitionInductionAt
    (readout : PhysicalFinitePartitionReadout) : Prop :=
  0 < readout.maximumDegree ∧
    readout.baseComplexity = 0 ∧
      readout.parentComplexity = readout.childComplexity + 1 ∧
        readout.internalRecurrenceArity ≤ readout.maximumDegree - 1 ∧
          readout.finalRecurrenceArity ≤ readout.maximumDegree ∧
            readout.domainContainsInitialRatio = true ∧
              readout.domainExcludesCancellationRatio = true ∧
                readout.internalRecurrencePreservesDomain = true ∧
                  readout.finalRootAvoidsCancellation = true ∧
                    readout.sourceSpecificDerivationObtains = true ∧
                      readout.cancellationRatio = -1 ∧
                        0 < readout.complexNeighborhoodRadius ∧
                          |readout.nearbyComplexParameter -
                              readout.selectedRealParameter| <
                            readout.complexNeighborhoodRadius ∧
                            0 ≤ readout.realContractionCoefficient ∧
                              readout.realContractionCoefficient < 1 ∧
                                0 ≤ readout.complexContractionCoefficient ∧
                                  readout.complexContractionCoefficient < 1 ∧
                                    readout.complexContractionExtensionEstablished =
                                        true ∧
                                      readout.zeroFreeToCorrelationDecayConverseEstablished =
                                          false ∧
                                        readout.thermodynamicLimitAnalyticityEstablished =
                                            false ∧
                                          readout.phaseTransitionEstablished =
                                              false ∧
                                            selectedDataContext.NonvacuousFinitePartitionNonvanishingAt
                                              selectedFinitePartitionModel

def PhysicalHardCoreFiniteNonvanishingAt
    (readout : PhysicalFinitePartitionReadout) : Prop :=
  readout.source = .petersRegts2017HardCoreActivity ∧
    readout.model = .hardCoreIndependentSets ∧
      readout.zeroKind = .hardCoreActivity ∧
        readout.recurrence = .independentSetOccupationRatio ∧
          PhysicalFinitePartitionInductionAt readout ∧
            3 ≤ readout.maximumDegree ∧
              readout.hardCoreTreeThreshold =
                  (((readout.maximumDegree - 1 : Nat) : ℚ) ^
                      (readout.maximumDegree - 1)) /
                    (((readout.maximumDegree - 2 : Nat) : ℚ) ^
                      readout.maximumDegree) ∧
                0 ≤ readout.selectedRealParameter ∧
                  readout.selectedRealParameter <
                      readout.hardCoreTreeThreshold ∧
                    0 < readout.hardCoreRemovedVertexPartition ∧
                      0 < readout.hardCoreRemovedClosedNeighborhoodPartition ∧
                        readout.hardCoreParentPartition =
                            readout.selectedRealParameter *
                                readout.hardCoreRemovedClosedNeighborhoodPartition +
                              readout.hardCoreRemovedVertexPartition ∧
                          readout.hardCoreOccupationRatio =
                              readout.selectedRealParameter *
                                  readout.hardCoreRemovedClosedNeighborhoodPartition /
                                readout.hardCoreRemovedVertexPartition ∧
                            readout.hardCoreOccupationRatio ≠
                                readout.cancellationRatio ∧
                              readout.hardCoreInternalRecurrenceValue =
                                  readout.selectedRealParameter /
                                    (1 + readout.hardCoreInternalChildRatio) ^
                                      readout.internalRecurrenceArity ∧
                                readout.hardCoreFinalRecurrenceValue =
                                    readout.selectedRealParameter /
                                      (1 + readout.hardCoreInternalChildRatio) ^
                                        readout.finalRecurrenceArity ∧
                                  readout.hardCoreDoubleLogCoordinateUsed = true ∧
                                    readout.controlledMultivariateTubeAvailable =
                                        true ∧
                                      readout.literalMultivariateProductDomainZeroFree =
                                          false ∧
                                        readout.literalMultivariateCounterexampleAvailable =
                                            true ∧
                                          readout.counterexampleRootRatio =
                                              readout.cancellationRatio ∧
                                            readout.counterexamplePartitionValue =
                                                0 ∧
                                              readout.thresholdEndpointIncluded =
                                                  false ∧
                                                readout.nearbyThresholdZeroAvailable =
                                                  true

def PhysicalIsingPinnedFiniteNonvanishingAt
    (readout : PhysicalFinitePartitionReadout) : Prop :=
  readout.source = .liuSinclairSrivastava2018IsingInteraction ∧
    readout.zeroKind = .fisherInteraction ∧
      readout.recurrence = .pinnedIsingSelfAvoidingWalk ∧
        PhysicalFinitePartitionInductionAt readout ∧
          2 < readout.maximumDegree ∧
            readout.isingUniquenessLowerEndpoint =
                (((readout.maximumDegree : Nat) : ℚ) - 2) /
                  (readout.maximumDegree : Nat) ∧
              readout.isingUniquenessUpperEndpoint =
                  ((readout.maximumDegree : Nat) : ℚ) /
                    (((readout.maximumDegree : Nat) : ℚ) - 2) ∧
                readout.isingUniquenessLowerEndpoint <
                    readout.selectedRealParameter ∧
                  readout.selectedRealParameter <
                      readout.isingUniquenessUpperEndpoint ∧
                    ((readout.model = .zeroFieldFerromagneticIsing ∧
                        readout.selectedRealParameter < 1) ∨
                      (readout.model = .zeroFieldAntiferromagneticIsing ∧
                        1 < readout.selectedRealParameter) ∨
                      (readout.model = .zeroFieldInfiniteTemperatureIsing ∧
                        readout.selectedRealParameter = 1)) ∧
                      0 < readout.pinnedPlusContribution ∧
                        0 < readout.pinnedMinusContribution ∧
                          readout.pinnedParentPartition =
                              readout.pinnedPlusContribution +
                                readout.pinnedMinusContribution ∧
                            readout.pinnedRatio =
                                readout.pinnedPlusContribution /
                                  readout.pinnedMinusContribution ∧
                              readout.pinnedRatio ≠ readout.cancellationRatio ∧
                                readout.pinnedBasePartition =
                                    readout.selectedRealParameter ^
                                      readout.pinnedBaseEdgeExponent ∧
                                  readout.isingRecurrenceKernelValue =
                                      (readout.selectedRealParameter +
                                          readout.isingRecurrenceInput) /
                                        (readout.selectedRealParameter *
                                            readout.isingRecurrenceInput + 1) ∧
                                    readout.isingRecurrenceValue =
                                        readout.selectedRealParameter ^
                                            readout.isingRecurrenceSpinExponent *
                                          readout.isingRecurrenceKernelValue ∧
                                      readout.isingLogRatioCoordinateUsed = true ∧
                                        readout.arbitraryPinnedVerticesAdmitted =
                                            true ∧
                                          readout.zeroExternalFieldFixed = true ∧
                                            readout.correlationDecayUsedAsInput =
                                              true

def PhysicalSourceFinitePartitionNonvanishingAt
    (source : PhysicalFinitePartitionSource)
    (readout : PhysicalFinitePartitionReadout) : Prop :=
  readout.source = source ∧
    match source with
    | .petersRegts2017HardCoreActivity =>
        PhysicalHardCoreFiniteNonvanishingAt readout
    | .liuSinclairSrivastava2018IsingInteraction =>
        PhysicalIsingPinnedFiniteNonvanishingAt readout

def PhysicalExternalApproximationAt
    (readout : PhysicalFinitePartitionReadout) : Prop :=
  PhysicalFinitePartitionInductionAt readout ∧
    (readout.source = .petersRegts2017HardCoreActivity ∨
      (readout.source = .liuSinclairSrivastava2018IsingInteraction ∧
        readout.model = .zeroFieldFerromagneticIsing)) ∧
      readout.externalApproximationBridgeAvailable = true ∧
        readout.deterministicApproximationAlgorithmEstablished = true

def physicalFinitePartitionInterpretationPossibility :
    PossibilityStatusContext
      PhysicalFinitePartitionInterpretiveClaim PhysicalFinitePartitionSource where
  consideredPossibleAt := fun _ _ => True

def physicalFinitePartitionInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalFinitePartitionInterpretiveClaim PhysicalFinitePartitionSource where
  establishedAt := fun claim _ =>
    claim = .selectedFiniteZeroFreeInductionIsEstablished

def physicalHardCoreWrongThresholdControl :=
  { physicalPetersRegts2017HardCoreReadout with hardCoreTreeThreshold := 3 }

def physicalHardCoreThresholdEndpointControl :=
  { physicalPetersRegts2017HardCoreReadout with
      selectedRealParameter := 4
      thresholdEndpointIncluded := true }

def physicalHardCoreZeroNeighborhoodRadiusControl :=
  { physicalPetersRegts2017HardCoreReadout with complexNeighborhoodRadius := 0 }

def physicalHardCoreOutsideComplexNeighborhoodControl :=
  { physicalPetersRegts2017HardCoreReadout with nearbyComplexParameter := 2 }

def physicalHardCoreWrongVertexSplitControl :=
  { physicalPetersRegts2017HardCoreReadout with
      hardCoreParentPartition := 4 }

def physicalHardCoreWrongOccupationRatioControl :=
  { physicalPetersRegts2017HardCoreReadout with
      hardCoreOccupationRatio := 1 }

def physicalHardCoreWrongInternalRecurrenceControl :=
  { physicalPetersRegts2017HardCoreReadout with
      hardCoreInternalRecurrenceValue := 1 / 8 }

def physicalHardCoreWrongFinalArityControl :=
  { physicalPetersRegts2017HardCoreReadout with finalRecurrenceArity := 4 }

def physicalHardCoreMissingFinalCancellationControl :=
  { physicalPetersRegts2017HardCoreReadout with finalRootAvoidsCancellation := false }

def physicalHardCoreCollapsedMultivariateDomainsControl :=
  { physicalPetersRegts2017HardCoreReadout with
      literalMultivariateProductDomainZeroFree := true }

def physicalHardCoreMissingMultivariateCounterexampleControl :=
  { physicalPetersRegts2017HardCoreReadout with
      literalMultivariateCounterexampleAvailable := false }

def physicalHardCoreWrongMultivariateCancellationControl :=
  { physicalPetersRegts2017HardCoreReadout with counterexampleRootRatio := 1 }

def physicalHardCoreMissingDoubleLogCoordinateControl :=
  { physicalPetersRegts2017HardCoreReadout with
      hardCoreDoubleLogCoordinateUsed := false }

def physicalHardCoreComplexContractionNotEstablishedControl :=
  { physicalPetersRegts2017HardCoreReadout with
      complexContractionExtensionEstablished := false }

def physicalHardCoreApproximationWithoutBridgeControl :=
  { physicalPetersRegts2017HardCoreReadout with
      deterministicApproximationAlgorithmEstablished := true }

def physicalHardCoreExternallyBridgedApproximationReadout :=
  { physicalPetersRegts2017HardCoreReadout with
      externalApproximationBridgeAvailable := true
      deterministicApproximationAlgorithmEstablished := true }

def physicalIsingLeeYangFieldControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      zeroKind := .leeYangExternalField }

def physicalIsingExternalFieldNotFixedControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      zeroExternalFieldFixed := false }

def physicalIsingWrongLowerEndpointControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      isingUniquenessLowerEndpoint := 1 / 2 }

def physicalIsingWrongUpperEndpointControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      isingUniquenessUpperEndpoint := 2 }

def physicalIsingOutsideUniquenessIntervalControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      selectedRealParameter := 1 / 3 }

def physicalIsingFerromagneticSignReversedControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      selectedRealParameter := 2 }

def physicalIsingAntiferromagneticSignReversedControl :=
  { physicalLiuSinclairSrivastava2018AntiferromagneticReadout with
      selectedRealParameter := 1 / 2 }

def physicalIsingMissingPinnedVerticesControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      arbitraryPinnedVerticesAdmitted := false }

def physicalIsingPinnedContributionZeroControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      pinnedMinusContribution := 0 }

def physicalIsingPinnedCancellationControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      pinnedPlusContribution := -3
      pinnedRatio := -1
      pinnedParentPartition := 0 }

def physicalIsingWrongPinnedBaseControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      pinnedBasePartition := 1 / 2 }

def physicalIsingWrongRecurrenceKernelControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      isingRecurrenceKernelValue := 1 }

def physicalIsingWrongSpinOffsetControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      isingRecurrenceSpinExponent := 0 }

def physicalIsingWrongInternalArityControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      internalRecurrenceArity := 3 }

def physicalIsingWrongFinalArityControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      finalRecurrenceArity := 4 }

def physicalIsingMissingFinalCancellationControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      finalRootAvoidsCancellation := false }

def physicalIsingRealContractionWithoutComplexExtensionControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      complexContractionExtensionEstablished := false }

def physicalIsingCorrelationDecayConverseClaimedControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      zeroFreeToCorrelationDecayConverseEstablished := true }

def physicalIsingThermodynamicAnalyticityClaimedControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      thermodynamicLimitAnalyticityEstablished := true }

def physicalIsingPhaseTransitionClaimedControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      phaseTransitionEstablished := true }

def physicalIsingApproximationWithoutBridgeControl :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      deterministicApproximationAlgorithmEstablished := true }

def physicalIsingExternallyBridgedApproximationReadout :=
  { physicalLiuSinclairSrivastava2018FerromagneticReadout with
      externalApproximationBridgeAvailable := true
      deterministicApproximationAlgorithmEstablished := true }

def physicalIsingAntiferromagneticApproximationClaimControl :=
  { physicalLiuSinclairSrivastava2018AntiferromagneticReadout with
      externalApproximationBridgeAvailable := true
      deterministicApproximationAlgorithmEstablished := true }

theorem physical_peters_regts_hard_core_induction_is_nonvacuous :
    PhysicalHardCoreFiniteNonvanishingAt
      physicalPetersRegts2017HardCoreReadout := by
  norm_num [PhysicalHardCoreFiniteNonvanishingAt,
    PhysicalFinitePartitionInductionAt,
    physicalPetersRegts2017HardCoreReadout,
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing]

theorem physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous :
    PhysicalIsingPinnedFiniteNonvanishingAt
      physicalLiuSinclairSrivastava2018FerromagneticReadout := by
  norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
    PhysicalFinitePartitionInductionAt,
    physicalLiuSinclairSrivastava2018FerromagneticReadout,
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing]

theorem physical_liu_sinclair_srivastava_antiferromagnetic_induction_is_nonvacuous :
    PhysicalIsingPinnedFiniteNonvanishingAt
      physicalLiuSinclairSrivastava2018AntiferromagneticReadout := by
  norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
    PhysicalFinitePartitionInductionAt,
    physicalLiuSinclairSrivastava2018AntiferromagneticReadout,
    physicalLiuSinclairSrivastava2018FerromagneticReadout,
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing]

theorem physical_liu_sinclair_srivastava_infinite_temperature_induction_is_nonvacuous :
    PhysicalIsingPinnedFiniteNonvanishingAt
      physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout := by
  norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
    PhysicalFinitePartitionInductionAt,
    physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout,
    physicalLiuSinclairSrivastava2018FerromagneticReadout,
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing]

open FiniteBinaryConfigurationGraph

theorem physical_source_partition_models_compute_actual_configuration_sums :
    PhysicalHardCoreFiniteNonvanishingAt
        physicalPetersRegts2017HardCoreReadout ∧
      physicalPetersRegts2017HardCoreReadout.hardCoreParentPartition =
          sourceSingleEdgeGraph.hardCorePartitionValue
            (fun _ => physicalPetersRegts2017HardCoreReadout.selectedRealParameter) ∧
        physicalPetersRegts2017HardCoreReadout.hardCoreRemovedVertexPartition =
            sourceIsolatedVertexGraph.hardCorePartitionValue
              (fun _ => physicalPetersRegts2017HardCoreReadout.selectedRealParameter) ∧
          physicalPetersRegts2017HardCoreReadout.hardCoreRemovedClosedNeighborhoodPartition =
              sourceEmptyGraph.hardCorePartitionValue
                (fun _ => physicalPetersRegts2017HardCoreReadout.selectedRealParameter) ∧
            PhysicalIsingPinnedFiniteNonvanishingAt
                physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
              sourceSingleEdgeGraph.unpinnedIsingPartitionValue
                    physicalLiuSinclairSrivastava2018FerromagneticReadout.selectedRealParameter =
                  3 ∧
                sourceSingleEdgeGraph.pinnedIsingPartitionValue
                      sourceSingleEdgeFirstSpinPinned
                      physicalLiuSinclairSrivastava2018FerromagneticReadout.selectedRealParameter =
                    3 / 2 ∧
                  sourceSingleEdgeGraph.pinnedIsingPartitionValue
                        sourceSingleEdgeOppositeSpinsPinned
                        physicalLiuSinclairSrivastava2018FerromagneticReadout.selectedRealParameter =
                      1 / 2 ∧
                    unpinnedVertexCount sourceSingleEdgeFirstSpinPinned = 1 := by
  refine
    ⟨physical_peters_regts_hard_core_induction_is_nonvacuous,
      ?_, ?_, ?_,
      physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous,
      ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

theorem
    hard_core_tree_threshold_is_degree_dependent_and_excludes_its_endpoint :
    PhysicalHardCoreFiniteNonvanishingAt
        physicalPetersRegts2017HardCoreReadout ∧
      physicalPetersRegts2017HardCoreReadout.maximumDegree = 3 ∧
        physicalPetersRegts2017HardCoreReadout.hardCoreTreeThreshold = 4 ∧
          physicalPetersRegts2017HardCoreReadout.selectedRealParameter = 1 ∧
            physicalPetersRegts2017HardCoreReadout.thresholdEndpointIncluded =
                false ∧
              physicalPetersRegts2017HardCoreReadout.nearbyThresholdZeroAvailable =
                  true ∧
                ¬PhysicalHardCoreFiniteNonvanishingAt
                    physicalHardCoreWrongThresholdControl ∧
                  ¬PhysicalHardCoreFiniteNonvanishingAt
                    physicalHardCoreThresholdEndpointControl := by
  refine ⟨physical_peters_regts_hard_core_induction_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalHardCoreFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalHardCoreWrongThresholdControl,
      physicalHardCoreThresholdEndpointControl,
      physicalPetersRegts2017HardCoreReadout]

theorem
    hard_core_vertex_split_and_occupation_ratio_require_separate_nonzero_subpartitions :
    PhysicalHardCoreFiniteNonvanishingAt
        physicalPetersRegts2017HardCoreReadout ∧
      physicalPetersRegts2017HardCoreReadout.hardCoreParentPartition = 3 ∧
        physicalPetersRegts2017HardCoreReadout.hardCoreRemovedVertexPartition =
            2 ∧
          physicalPetersRegts2017HardCoreReadout.hardCoreRemovedClosedNeighborhoodPartition =
              1 ∧
            physicalPetersRegts2017HardCoreReadout.hardCoreOccupationRatio =
                1 / 2 ∧
              ¬PhysicalHardCoreFiniteNonvanishingAt
                  physicalHardCoreWrongVertexSplitControl ∧
                ¬PhysicalHardCoreFiniteNonvanishingAt
                  physicalHardCoreWrongOccupationRatioControl := by
  refine ⟨physical_peters_regts_hard_core_induction_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalHardCoreFiniteNonvanishingAt,
      physicalHardCoreWrongVertexSplitControl,
      physicalHardCoreWrongOccupationRatioControl,
      physicalPetersRegts2017HardCoreReadout]

theorem hard_core_internal_and_final_root_recurrences_have_distinct_degree_bounds :
    PhysicalHardCoreFiniteNonvanishingAt
        physicalPetersRegts2017HardCoreReadout ∧
      physicalPetersRegts2017HardCoreReadout.internalRecurrenceArity = 2 ∧
        physicalPetersRegts2017HardCoreReadout.finalRecurrenceArity = 3 ∧
          physicalPetersRegts2017HardCoreReadout.hardCoreInternalRecurrenceValue =
              1 / 4 ∧
            physicalPetersRegts2017HardCoreReadout.hardCoreFinalRecurrenceValue =
                1 / 8 ∧
              ¬PhysicalHardCoreFiniteNonvanishingAt
                  physicalHardCoreWrongInternalRecurrenceControl ∧
                ¬PhysicalHardCoreFiniteNonvanishingAt
                    physicalHardCoreWrongFinalArityControl ∧
                  ¬PhysicalHardCoreFiniteNonvanishingAt
                    physicalHardCoreMissingFinalCancellationControl := by
  refine ⟨physical_peters_regts_hard_core_induction_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHardCoreFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalHardCoreWrongInternalRecurrenceControl,
      physicalHardCoreWrongFinalArityControl,
      physicalHardCoreMissingFinalCancellationControl,
      physicalPetersRegts2017HardCoreReadout]

theorem
    hard_core_controlled_multivariate_tube_does_not_imply_literal_product_domain :
    PhysicalHardCoreFiniteNonvanishingAt
        physicalPetersRegts2017HardCoreReadout ∧
      physicalPetersRegts2017HardCoreReadout.controlledMultivariateTubeAvailable =
          true ∧
        physicalPetersRegts2017HardCoreReadout.literalMultivariateProductDomainZeroFree =
            false ∧
          physicalPetersRegts2017HardCoreReadout.counterexampleRootRatio =
              -1 ∧
            physicalPetersRegts2017HardCoreReadout.counterexamplePartitionValue =
                0 ∧
              ¬PhysicalHardCoreFiniteNonvanishingAt
                  physicalHardCoreCollapsedMultivariateDomainsControl ∧
                ¬PhysicalHardCoreFiniteNonvanishingAt
                    physicalHardCoreMissingMultivariateCounterexampleControl ∧
                  ¬PhysicalHardCoreFiniteNonvanishingAt
                    physicalHardCoreWrongMultivariateCancellationControl := by
  refine ⟨physical_peters_regts_hard_core_induction_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHardCoreFiniteNonvanishingAt,
      physicalHardCoreCollapsedMultivariateDomainsControl,
      physicalHardCoreMissingMultivariateCounterexampleControl,
      physicalHardCoreWrongMultivariateCancellationControl,
      physicalPetersRegts2017HardCoreReadout]

theorem hard_core_complex_neighborhood_requires_a_positive_radius_and_double_log :
    PhysicalHardCoreFiniteNonvanishingAt
        physicalPetersRegts2017HardCoreReadout ∧
      physicalPetersRegts2017HardCoreReadout.complexNeighborhoodRadius =
          1 / 4 ∧
        physicalPetersRegts2017HardCoreReadout.hardCoreDoubleLogCoordinateUsed =
            true ∧
          ¬PhysicalHardCoreFiniteNonvanishingAt
              physicalHardCoreZeroNeighborhoodRadiusControl ∧
            ¬PhysicalHardCoreFiniteNonvanishingAt
                physicalHardCoreOutsideComplexNeighborhoodControl ∧
              ¬PhysicalHardCoreFiniteNonvanishingAt
                  physicalHardCoreMissingDoubleLogCoordinateControl ∧
                ¬PhysicalHardCoreFiniteNonvanishingAt
                  physicalHardCoreComplexContractionNotEstablishedControl := by
  refine ⟨physical_peters_regts_hard_core_induction_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHardCoreFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalHardCoreZeroNeighborhoodRadiusControl,
      physicalHardCoreOutsideComplexNeighborhoodControl,
      physicalHardCoreMissingDoubleLogCoordinateControl,
      physicalHardCoreComplexContractionNotEstablishedControl,
      physicalPetersRegts2017HardCoreReadout]

theorem
    ising_tree_uniqueness_distinguishes_ferromagnetic_antiferromagnetic_and_infinite_temperature :
    PhysicalIsingPinnedFiniteNonvanishingAt
        physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
      PhysicalIsingPinnedFiniteNonvanishingAt
          physicalLiuSinclairSrivastava2018AntiferromagneticReadout ∧
        PhysicalIsingPinnedFiniteNonvanishingAt
            physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout ∧
          physicalLiuSinclairSrivastava2018FerromagneticReadout.isingUniquenessLowerEndpoint =
              1 / 3 ∧
            physicalLiuSinclairSrivastava2018FerromagneticReadout.isingUniquenessUpperEndpoint =
                3 ∧
              physicalLiuSinclairSrivastava2018FerromagneticReadout.selectedRealParameter =
                  1 / 2 ∧
                physicalLiuSinclairSrivastava2018AntiferromagneticReadout.selectedRealParameter =
                    2 ∧
                  physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout.selectedRealParameter =
                      1 ∧
                    ¬PhysicalIsingPinnedFiniteNonvanishingAt
                        physicalIsingWrongLowerEndpointControl ∧
                      ¬PhysicalIsingPinnedFiniteNonvanishingAt
                          physicalIsingWrongUpperEndpointControl ∧
                        ¬PhysicalIsingPinnedFiniteNonvanishingAt
                            physicalIsingOutsideUniquenessIntervalControl ∧
                          ¬PhysicalIsingPinnedFiniteNonvanishingAt
                              physicalIsingFerromagneticSignReversedControl ∧
                            ¬PhysicalIsingPinnedFiniteNonvanishingAt
                              physicalIsingAntiferromagneticSignReversedControl := by
  refine
    ⟨physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous,
      physical_liu_sinclair_srivastava_antiferromagnetic_induction_is_nonvacuous,
      physical_liu_sinclair_srivastava_infinite_temperature_induction_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalIsingWrongLowerEndpointControl,
      physicalIsingWrongUpperEndpointControl,
      physicalIsingOutsideUniquenessIntervalControl,
      physicalIsingFerromagneticSignReversedControl,
      physicalIsingAntiferromagneticSignReversedControl,
      physicalLiuSinclairSrivastava2018AntiferromagneticReadout,
      physicalLiuSinclairSrivastava2018FerromagneticReadout,
      selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing]

theorem ising_fisher_interaction_zero_freeness_is_not_lee_yang_field_zero_freeness :
    PhysicalIsingPinnedFiniteNonvanishingAt
        physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
      physicalLiuSinclairSrivastava2018FerromagneticReadout.zeroKind =
          .fisherInteraction ∧
        physicalLiuSinclairSrivastava2018FerromagneticReadout.zeroExternalFieldFixed =
            true ∧
          ¬PhysicalIsingPinnedFiniteNonvanishingAt
              physicalIsingLeeYangFieldControl ∧
            ¬PhysicalIsingPinnedFiniteNonvanishingAt
              physicalIsingExternalFieldNotFixedControl := by
  refine
    ⟨physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous,
      rfl, rfl, ?_, ?_⟩
  · intro wrongField
    have impossible := wrongField.2.1
    cases impossible
  · norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
      physicalIsingExternalFieldNotFixedControl,
      physicalLiuSinclairSrivastava2018FerromagneticReadout]

theorem pinned_ising_induction_requires_both_contributions_and_ratio_cancellation_exclusion :
    PhysicalIsingPinnedFiniteNonvanishingAt
        physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
      physicalLiuSinclairSrivastava2018FerromagneticReadout.pinnedPlusContribution =
          2 ∧
        physicalLiuSinclairSrivastava2018FerromagneticReadout.pinnedMinusContribution =
            3 ∧
          physicalLiuSinclairSrivastava2018FerromagneticReadout.pinnedRatio =
              2 / 3 ∧
            physicalLiuSinclairSrivastava2018FerromagneticReadout.pinnedParentPartition =
                5 ∧
              physicalLiuSinclairSrivastava2018FerromagneticReadout.pinnedBasePartition =
                  1 / 4 ∧
                ¬PhysicalIsingPinnedFiniteNonvanishingAt
                    physicalIsingMissingPinnedVerticesControl ∧
                  ¬PhysicalIsingPinnedFiniteNonvanishingAt
                      physicalIsingPinnedContributionZeroControl ∧
                    ¬PhysicalIsingPinnedFiniteNonvanishingAt
                        physicalIsingPinnedCancellationControl ∧
                      ¬PhysicalIsingPinnedFiniteNonvanishingAt
                        physicalIsingWrongPinnedBaseControl := by
  refine
    ⟨physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalIsingMissingPinnedVerticesControl,
      physicalIsingPinnedContributionZeroControl,
      physicalIsingPinnedCancellationControl,
      physicalIsingWrongPinnedBaseControl,
      physicalLiuSinclairSrivastava2018FerromagneticReadout]

theorem
    pinned_ising_self_avoiding_walk_retains_spin_offsets_and_distinct_root_arity :
    PhysicalIsingPinnedFiniteNonvanishingAt
        physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
      physicalLiuSinclairSrivastava2018FerromagneticReadout.internalRecurrenceArity =
          2 ∧
        physicalLiuSinclairSrivastava2018FerromagneticReadout.finalRecurrenceArity =
            3 ∧
          physicalLiuSinclairSrivastava2018FerromagneticReadout.isingRecurrenceKernelValue =
              5 / 4 ∧
            physicalLiuSinclairSrivastava2018FerromagneticReadout.isingRecurrenceValue =
                5 / 8 ∧
              ¬PhysicalIsingPinnedFiniteNonvanishingAt
                  physicalIsingWrongRecurrenceKernelControl ∧
                ¬PhysicalIsingPinnedFiniteNonvanishingAt
                    physicalIsingWrongSpinOffsetControl ∧
                  ¬PhysicalIsingPinnedFiniteNonvanishingAt
                      physicalIsingWrongInternalArityControl ∧
                    ¬PhysicalIsingPinnedFiniteNonvanishingAt
                        physicalIsingWrongFinalArityControl ∧
                      ¬PhysicalIsingPinnedFiniteNonvanishingAt
                        physicalIsingMissingFinalCancellationControl := by
  refine
    ⟨physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalIsingWrongRecurrenceKernelControl,
      physicalIsingWrongSpinOffsetControl,
      physicalIsingWrongInternalArityControl,
      physicalIsingWrongFinalArityControl,
      physicalIsingMissingFinalCancellationControl,
      physicalLiuSinclairSrivastava2018FerromagneticReadout]

theorem finite_zero_free_neighborhood_requires_complex_extension_and_no_thermodynamic_overclaim :
    PhysicalIsingPinnedFiniteNonvanishingAt
        physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
      physicalLiuSinclairSrivastava2018FerromagneticReadout.realContractionCoefficient =
          1 / 2 ∧
        physicalLiuSinclairSrivastava2018FerromagneticReadout.complexContractionCoefficient =
            3 / 4 ∧
          physicalLiuSinclairSrivastava2018FerromagneticReadout.correlationDecayUsedAsInput =
              true ∧
            ¬PhysicalIsingPinnedFiniteNonvanishingAt
                physicalIsingRealContractionWithoutComplexExtensionControl ∧
              ¬PhysicalIsingPinnedFiniteNonvanishingAt
                  physicalIsingCorrelationDecayConverseClaimedControl ∧
                ¬PhysicalIsingPinnedFiniteNonvanishingAt
                    physicalIsingThermodynamicAnalyticityClaimedControl ∧
                  ¬PhysicalIsingPinnedFiniteNonvanishingAt
                    physicalIsingPhaseTransitionClaimedControl := by
  refine
    ⟨physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalIsingPinnedFiniteNonvanishingAt,
      PhysicalFinitePartitionInductionAt,
      physicalIsingRealContractionWithoutComplexExtensionControl,
      physicalIsingCorrelationDecayConverseClaimedControl,
      physicalIsingThermodynamicAnalyticityClaimedControl,
      physicalIsingPhaseTransitionClaimedControl,
      physicalLiuSinclairSrivastava2018FerromagneticReadout]

theorem deterministic_approximation_requires_a_separate_source_scoped_algorithmic_bridge :
    ¬PhysicalExternalApproximationAt
        physicalPetersRegts2017HardCoreReadout ∧
      ¬PhysicalExternalApproximationAt
          physicalHardCoreApproximationWithoutBridgeControl ∧
        PhysicalExternalApproximationAt
            physicalHardCoreExternallyBridgedApproximationReadout ∧
          ¬PhysicalExternalApproximationAt
              physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
            ¬PhysicalExternalApproximationAt
                physicalIsingApproximationWithoutBridgeControl ∧
              PhysicalExternalApproximationAt
                  physicalIsingExternallyBridgedApproximationReadout ∧
                ¬PhysicalExternalApproximationAt
                  physicalIsingAntiferromagneticApproximationClaimControl := by
  norm_num [PhysicalExternalApproximationAt,
    PhysicalFinitePartitionInductionAt,
    physicalHardCoreApproximationWithoutBridgeControl,
    physicalHardCoreExternallyBridgedApproximationReadout,
    physicalPetersRegts2017HardCoreReadout,
    physicalIsingApproximationWithoutBridgeControl,
    physicalIsingExternallyBridgedApproximationReadout,
    physicalIsingAntiferromagneticApproximationClaimControl,
    physicalLiuSinclairSrivastava2018AntiferromagneticReadout,
    physicalLiuSinclairSrivastava2018FerromagneticReadout,
    selected_finite_partition_model_exhibits_nonvacuous_finite_partition_nonvanishing]
  all_goals decide

theorem finite_partition_source_overclaims_remain_epistemically_open :
    physicalFinitePartitionInterpretationPossibility.TentativeAt
        physicalFinitePartitionInterpretationEstablishment
          .zeroContractionMarginIncludesTreeThresholdEndpoint
            .petersRegts2017HardCoreActivity ∧
      physicalFinitePartitionInterpretationPossibility.TentativeAt
          physicalFinitePartitionInterpretationEstablishment
            .univariateHardCoreDomainImpliesLiteralMultivariateProductDomain
              .petersRegts2017HardCoreActivity ∧
        physicalFinitePartitionInterpretationPossibility.TentativeAt
            physicalFinitePartitionInterpretationEstablishment
              .internalRecurrenceClosureAutomaticallyControlsTheFinalRoot
                .petersRegts2017HardCoreActivity ∧
          physicalFinitePartitionInterpretationPossibility.TentativeAt
              physicalFinitePartitionInterpretationEstablishment
                .nonzeroPinnedContributionsAutomaticallyAvoidCancellation
                  .liuSinclairSrivastava2018IsingInteraction ∧
            physicalFinitePartitionInterpretationPossibility.TentativeAt
                physicalFinitePartitionInterpretationEstablishment
                  .fisherInteractionZerosAreLeeYangFieldZeros
                    .liuSinclairSrivastava2018IsingInteraction ∧
              physicalFinitePartitionInterpretationPossibility.TentativeAt
                  physicalFinitePartitionInterpretationEstablishment
                    .realTreeUniquenessAutomaticallySuppliesComplexContraction
                      .liuSinclairSrivastava2018IsingInteraction ∧
                physicalFinitePartitionInterpretationPossibility.TentativeAt
                    physicalFinitePartitionInterpretationEstablishment
                      .finiteZeroFreenessAutomaticallyEstablishesThermodynamicAnalyticity
                        .liuSinclairSrivastava2018IsingInteraction ∧
                  physicalFinitePartitionInterpretationPossibility.TentativeAt
                      physicalFinitePartitionInterpretationEstablishment
                        .finiteZeroFreenessAutomaticallyEstablishesAPhaseTransition
                          .liuSinclairSrivastava2018IsingInteraction ∧
                    physicalFinitePartitionInterpretationPossibility.TentativeAt
                        physicalFinitePartitionInterpretationEstablishment
                          .finiteZeroFreenessAutomaticallyProvesCorrelationDecay
                            .liuSinclairSrivastava2018IsingInteraction ∧
                      physicalFinitePartitionInterpretationPossibility.TentativeAt
                          physicalFinitePartitionInterpretationEstablishment
                            .zeroFreeDomainAutomaticallySuppliesAnApproximationAlgorithm
                              .petersRegts2017HardCoreActivity := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalFinitePartitionInterpretationPossibility,
    physicalFinitePartitionInterpretationEstablishment]

theorem
    finite_partition_nonvanishing_distinguishes_hard_core_activity_fisher_interaction_pinned_induction_and_scope :
    PhysicalSourceFinitePartitionNonvanishingAt
        .petersRegts2017HardCoreActivity
          physicalPetersRegts2017HardCoreReadout ∧
      PhysicalSourceFinitePartitionNonvanishingAt
          .liuSinclairSrivastava2018IsingInteraction
            physicalLiuSinclairSrivastava2018FerromagneticReadout ∧
        PhysicalSourceFinitePartitionNonvanishingAt
            .liuSinclairSrivastava2018IsingInteraction
              physicalLiuSinclairSrivastava2018AntiferromagneticReadout ∧
          PhysicalSourceFinitePartitionNonvanishingAt
              .liuSinclairSrivastava2018IsingInteraction
                physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout ∧
            physicalPetersRegts2017HardCoreReadout.hardCoreTreeThreshold = 4 ∧
              physicalPetersRegts2017HardCoreReadout.counterexamplePartitionValue =
                  0 ∧
                physicalLiuSinclairSrivastava2018FerromagneticReadout.pinnedParentPartition =
                    5 ∧
                  physicalLiuSinclairSrivastava2018FerromagneticReadout.zeroKind =
                      .fisherInteraction ∧
                    physicalLiuSinclairSrivastava2018AntiferromagneticReadout.selectedRealParameter =
                        2 ∧
                      physicalLiuSinclairSrivastava2018InfiniteTemperatureReadout.selectedRealParameter =
                          1 ∧
                        physicalLiuSinclairSrivastava2018FerromagneticReadout.thermodynamicLimitAnalyticityEstablished =
                          false := by
  exact
    ⟨⟨rfl, physical_peters_regts_hard_core_induction_is_nonvacuous⟩,
      ⟨rfl,
        physical_liu_sinclair_srivastava_ferromagnetic_induction_is_nonvacuous⟩,
      ⟨rfl,
        physical_liu_sinclair_srivastava_antiferromagnetic_induction_is_nonvacuous⟩,
      ⟨rfl,
        physical_liu_sinclair_srivastava_infinite_temperature_induction_is_nonvacuous⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Countermodels

end FinitePartitionNonvanishingContext

end PhysicsLogic.Framework
