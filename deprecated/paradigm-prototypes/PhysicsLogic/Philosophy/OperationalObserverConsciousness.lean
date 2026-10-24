import PhysicsLogic.Philosophy.Observer

/-!
# Deprecated Operational-Observer Consciousness Extension

The active operational observer contract is independently realized by Everett
1957 and Rovelli 1996 through physical status, interaction, produced
information, and information availability. Both adapters formerly populated a
fifth consciousness field that no operational theorem consumed. Rovelli's
actual nonconscious-observer result instead uses the independently meaningful
`ObserverRoleContext`. This extension preserves the stronger combined
contract until primary-paper use earns it.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Observer

universe uSystem uTarget uInteraction uInformation uRegime

structure OperationalObserverConsciousnessContext
    (System : Type uSystem) (Target : Type uTarget)
    (Interaction : Type uInteraction) (Information : Type uInformation)
    (Regime : Type uRegime)
    extends
      OperationalObserverContext
        System Target Interaction Information Regime where
  consciousSystemAt : System → Regime → Prop

variable
  {System : Type uSystem} {Target : Type uTarget}
  {Interaction : Type uInteraction} {Information : Type uInformation}
  {Regime : Type uRegime}

def OperationalObserverConsciousnessContext.HasNonconsciousOperationalObserverOfAt
    (context :
      OperationalObserverConsciousnessContext
        System Target Interaction Information Regime)
    (target : Target) (regime : Regime) : Prop :=
  ∃ observer interaction information,
    context.toOperationalObserverContext.OperationalObserverOfAt
        observer target interaction information regime ∧
      ¬context.consciousSystemAt observer regime

def OperationalObserverConsciousnessContext.AllOperationalObserversConsciousOfAt
    (context :
      OperationalObserverConsciousnessContext
        System Target Interaction Information Regime)
    (target : Target) (regime : Regime) : Prop :=
  ∀ observer interaction information,
    context.toOperationalObserverContext.OperationalObserverOfAt
        observer target interaction information regime →
      context.consciousSystemAt observer regime

theorem nonconscious_operational_observer_refutes_consciousness_requirement
    (context :
      OperationalObserverConsciousnessContext
        System Target Interaction Information Regime)
    (target : Target) (regime : Regime)
    (witness : context.HasNonconsciousOperationalObserverOfAt target regime) :
    ¬context.AllOperationalObserversConsciousOfAt target regime := by
  intro allConscious
  obtain
    ⟨observer, interaction, information, role, notConscious⟩ := witness
  exact notConscious (allConscious observer interaction information role)

namespace Countermodels

def operationalObserverConsciousnessRoles :
    OperationalObserverConsciousnessContext
      RoleSystem RoleSystem RoleInteraction RoleInformation Unit where
  toOperationalObserverContext := operationalObserverRoles
  consciousSystemAt := fun system _ => system = .person

theorem instrument_is_nonconscious_operational_observer :
    operationalObserverConsciousnessRoles
      |>.HasNonconsciousOperationalObserverOfAt .target () := by
  refine
    ⟨.instrument, .observe, .record,
      instrument_operationally_observes_target, ?_⟩
  intro equality
  cases equality

theorem operational_observer_role_does_not_require_consciousness :
    (operationalObserverConsciousnessRoles
      |>.HasNonconsciousOperationalObserverOfAt .target ()) ∧
      ¬(operationalObserverConsciousnessRoles
        |>.AllOperationalObserversConsciousOfAt .target ()) :=
  ⟨instrument_is_nonconscious_operational_observer,
    nonconscious_operational_observer_refutes_consciousness_requirement
      operationalObserverConsciousnessRoles .target ()
        instrument_is_nonconscious_operational_observer⟩

end Countermodels

end PhysicsLogic.Philosophy.Observer
