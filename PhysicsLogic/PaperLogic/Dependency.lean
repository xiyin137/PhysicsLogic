import PhysicsLogic.PaperLogic.Claim

/-!
# Dependency Graphs

Dependency graphs connect claims, support headers, frameworks, paradigms, and
bridges. They are metadata about paper logic, not proofs of all dependencies.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive DependencyEndpoint where
  | claim : ClaimId -> DependencyEndpoint
  | support : SupportId -> DependencyEndpoint
  | framework : FrameworkId -> DependencyEndpoint
  | paradigm : ParadigmId -> DependencyEndpoint
  | bridge : BridgeId -> DependencyEndpoint
deriving DecidableEq, Repr

inductive DependencyKind where
  | uses
  | assumes
  | normalizesFrom
  | importsResult
  | bridgesThrough
  | conflictsWith
deriving DecidableEq, Repr

structure DependencyEdge where
  source : DependencyEndpoint
  target : DependencyEndpoint
  kind : DependencyKind
  locator : Option SourceLocator := none
  notes : String := ""
deriving Repr

structure DependencyGraph where
  nodes : List DependencyEndpoint
  edges : List DependencyEdge
  notes : String := ""
deriving Repr

def DependencyGraph.Known
    (graph : DependencyGraph) (target : DependencyEndpoint) : Prop :=
  target ∈ graph.nodes

def DependencyGraph.hasEdge
    (graph : DependencyGraph) (source target : DependencyEndpoint) : Prop :=
  ∃ edge, edge ∈ graph.edges ∧ edge.source = source ∧ edge.target = target

def DependencyGraph.NoDangling (graph : DependencyGraph) : Prop :=
  ∀ edge, edge ∈ graph.edges ->
    graph.Known edge.source ∧ graph.Known edge.target

end PhysicsLogic.PaperLogic
