import PhysicsLogic.Paradigm.ReductionAndOntologyPositions

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions
universe u v w
variable {Micro : Type u} {Macro : Type v} {Behavior : Type w}

example : ∀ (context : RealizationContext Micro Macro Behavior) (description : Macro) (behavior : Behavior),
    AutonomousEmergenceAt context description behavior ↔
      (∃ first second, context.realizes first description ∧ context.realizes second description ∧
        first ≠ second) ∧ context.macroExhibits description behavior ∧
      ∀ micro, context.realizes micro description → context.microSupports micro behavior :=
  autonomous_emergence_iff_distinct_realizers_and_supported_behavior

#print axioms autonomous_emergence_iff_distinct_realizers_and_supported_behavior
