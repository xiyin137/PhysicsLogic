import PhysicsLogic.Philosophy.Observability

/-!
# Deprecated Observability Extensions

These propositions formerly extended the paper-backed access, performance,
existence, and operational-meaning core with three stronger commitments: a
universal support law from every performed procedure to accessible apparatus,
an explicit two-agent accessibility contrast, and an operationalist existence
principle. No active paper or framework realizes those commitments. They are
preserved here until primary sources earn their precise shared semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Observability

universe u v w x y z

/--
Every performed measurement procedure has an implementing apparatus
accessible to the performing agent.
-/
def MeasurementContext.PerformanceHasOperationalSupport
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime) :
    Prop :=
  ∀ agent procedure quantity system regime,
    context.procedureMeasures procedure quantity system regime →
      context.procedurePerformedBy agent procedure system regime →
        ∃ apparatus,
          context.apparatusImplements apparatus procedure regime ∧
            context.accessibleTo agent apparatus regime

theorem performed_measurement_is_operationally_accessible
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime)
    (performed :
      context.MeasurementPerformedAt agent quantity system regime)
    (support : context.PerformanceHasOperationalSupport) :
    context.OperationallyAccessible agent quantity system regime := by
  obtain ⟨procedure, measures, wasPerformed⟩ := performed
  obtain ⟨apparatus, implements, accessible⟩ :=
    support agent procedure quantity system regime measures wasPerformed
  exact ⟨procedure, apparatus, measures, implements, accessible⟩

def MeasurementContext.AccessibilityVariesByAgent
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime)
    (quantity : Quantity) (system : System) (regime : Regime) : Prop :=
  ∃ informed excluded,
    context.OperationallyAccessible informed quantity system regime ∧
      ¬context.OperationallyAccessible excluded quantity system regime

/-- Physical existence entails operational access for some agent. -/
def MeasurementContext.OperationalExistencePrinciple
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime) :
    Prop :=
  ∀ quantity system regime,
    context.physicallyExistsFor quantity system regime →
      ∃ agent,
        context.OperationallyAccessible agent quantity system regime

namespace Countermodels

theorem accessibility_is_observer_relative :
    observerRelativeAccess.AccessibilityVariesByAgent () () () := by
  refine ⟨.inside, .outside, ?_, ?_⟩
  · exact ⟨(), (), trivial, trivial, trivial⟩
  · intro accessible
    obtain ⟨procedure, apparatus, measures, implements, access⟩ := accessible
    exact access

theorem quantity_exists_independently_of_access :
    observerRelativeAccess.ObserverIndependentExistence () () () :=
  trivial

theorem observer_relative_access_does_not_imply_observer_dependent_existence :
    observerRelativeAccess.AccessibilityVariesByAgent () () () ∧
      observerRelativeAccess.ObserverIndependentExistence () () () :=
  ⟨accessibility_is_observer_relative,
    quantity_exists_independently_of_access⟩

end Countermodels

end PhysicsLogic.Philosophy.Observability
