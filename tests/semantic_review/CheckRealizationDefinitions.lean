import PhysicsLogic.Paradigm.ReductionAndOntologyPositions

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions
universe u v w
variable {Micro : Type u} {Macro : Type v} {Behavior : Type w}

example (realizes : Micro → Macro → Prop) (supports : Micro → Behavior → Prop)
    (exhibits : Macro → Behavior → Prop) :
    (RealizationContext.mk realizes supports exhibits).realizes = realizes ∧
      (RealizationContext.mk realizes supports exhibits).microSupports = supports ∧
        (RealizationContext.mk realizes supports exhibits).macroExhibits = exhibits := ⟨rfl, rfl, rfl⟩

variable (context : RealizationContext Micro Macro Behavior) (description : Macro) (behavior : Behavior)

example : context.MultipleRealization description =
    (∃ first second, context.realizes first description ∧ context.realizes second description ∧
      first ≠ second) := rfl
example : context.UniqueMicroRecovery description =
    (∃ micro, context.realizes micro description ∧
      ∀ candidate, context.realizes candidate description → candidate = micro) := rfl
example : context.DerivationBridge =
    (∀ micro description behavior, context.realizes micro description →
      context.microSupports micro behavior → context.macroExhibits description behavior) := rfl
example : context.AllRealizersSupport description behavior =
    (∀ micro, context.realizes micro description → context.microSupports micro behavior) := rfl
example : context.RobustlyRealized description behavior =
    ((∃ micro, context.realizes micro description) ∧ context.macroExhibits description behavior ∧
      ∀ micro, context.realizes micro description → context.microSupports micro behavior) := rfl
example : DerivationalReductionAt context description behavior =
    ((∀ micro description behavior, context.realizes micro description →
      context.microSupports micro behavior → context.macroExhibits description behavior) ∧
      (∃ micro, context.realizes micro description) ∧
      ∀ micro, context.realizes micro description → context.microSupports micro behavior) := rfl
example : StrictMicroreductionAt context description behavior =
    (DerivationalReductionAt context description behavior ∧
      ∃ micro, context.realizes micro description ∧
        ∀ candidate, context.realizes candidate description → candidate = micro) := rfl
example : AutonomousEmergenceAt context description behavior =
    ((∃ first second, context.realizes first description ∧ context.realizes second description ∧
      first ≠ second) ∧ (∃ micro, context.realizes micro description) ∧
      context.macroExhibits description behavior ∧
      ∀ micro, context.realizes micro description → context.microSupports micro behavior) := rfl
