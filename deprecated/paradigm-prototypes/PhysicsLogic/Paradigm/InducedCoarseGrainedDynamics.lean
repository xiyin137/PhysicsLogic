import PhysicsLogic.Paradigm.Dynamics

/-!
Archived quotient-dynamics prototype removed from the active package after a
semantic-client audit found no primary paper, framework, or non-aggregate
foundation user. Its existential lift of microscopic transitions is one
possible definition of induced macrodynamics, but neither the map nor that
choice of lift was source-grounded. It therefore remains historical material
until independent papers require the same contract.

This prototype is distinct from the active, source-backed contracts for
controlled coarse-graining and rescaling in
`PhysicsLogic.Framework.CoarseGrainedScaling`, and for conserved slow-mode
retention in `PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.InducedCoarseGrainedDynamics

open PhysicsLogic.Paradigm.Dynamics

universe u v w

structure CoarseGraining
    (Microstate : Type u) (Macrostate : Type v) (Time : Type w) where
  microDynamics : Dynamics Microstate Time
  macroOf : Microstate → Macrostate

def CoarseGraining.inducedDynamics
    {Microstate : Type u} {Macrostate : Type v} {Time : Type w}
    (coarse : CoarseGraining Microstate Macrostate Time) :
    Dynamics Macrostate Time where
  evolves time initial final :=
    ∃ microInitial microFinal,
      coarse.macroOf microInitial = initial ∧
        coarse.macroOf microFinal = final ∧
          coarse.microDynamics.evolves time microInitial microFinal

namespace Countermodels

inductive Microstate where
  | sourceLeft
  | sourceRight
  | targetLeft
  | targetRight
deriving DecidableEq

inductive Macrostate where
  | source
  | targetLeft
  | targetRight
deriving DecidableEq

def microDynamics : Dynamics Microstate Unit where
  evolves _ initial final :=
    (initial = .sourceLeft ∧ final = .targetLeft) ∨
      (initial = .sourceRight ∧ final = .targetRight)

theorem micro_dynamics_is_forward_deterministic :
    microDynamics.ForwardDeterministic := by
  intro time initial first second firstEvolution secondEvolution
  rcases firstEvolution with firstEvolution | firstEvolution
  · rcases secondEvolution with secondEvolution | secondEvolution
    · exact firstEvolution.2.trans secondEvolution.2.symm
    · rw [firstEvolution.1] at secondEvolution
      cases secondEvolution.1
  · rcases secondEvolution with secondEvolution | secondEvolution
    · rw [firstEvolution.1] at secondEvolution
      cases secondEvolution.1
    · exact firstEvolution.2.trans secondEvolution.2.symm

def coarseGraining : CoarseGraining Microstate Macrostate Unit where
  microDynamics := microDynamics
  macroOf
    | .sourceLeft => .source
    | .sourceRight => .source
    | .targetLeft => .targetLeft
    | .targetRight => .targetRight

theorem induced_macro_dynamics_branches :
    coarseGraining.inducedDynamics.ForwardBranchingAt () .source := by
  refine ⟨.targetLeft, .targetRight, ?_, ?_, ?_⟩
  · exact
      ⟨.sourceLeft, .targetLeft, rfl, rfl,
        Or.inl ⟨rfl, rfl⟩⟩
  · exact
      ⟨.sourceRight, .targetRight, rfl, rfl,
        Or.inr ⟨rfl, rfl⟩⟩
  · intro equality
    cases equality

theorem deterministic_microdynamics_can_induce_branching_macrodynamics :
    coarseGraining.microDynamics.ForwardDeterministic ∧
      coarseGraining.inducedDynamics.ForwardBranchingAt () .source :=
  ⟨micro_dynamics_is_forward_deterministic,
    induced_macro_dynamics_branches⟩

end Countermodels

end PhysicsLogic.Deprecated.InducedCoarseGrainedDynamics
