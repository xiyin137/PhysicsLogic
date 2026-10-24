/-!
# Deprecated Combined Observability Measurement Context

This prototype combined physical existence, operational accessibility, and
measurement performance in one structure. Active paper clients demonstrated
that these are independent contracts: Ramsey 1950 uses access only, AMPS 2012
uses access and optional performance, and only Penzias-Wilson 1965 derives a
physical-existence conclusion after its calibrated interpretation route.

The active definitions are split in `PhysicsLogic.Philosophy.Observability`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.CombinedObservabilityMeasurementContext

universe u v w x y z

structure MeasurementContext
    (System : Type u) (Quantity : Type v) (Procedure : Type w)
    (Apparatus : Type x) (Agent : Type y) (Regime : Type z) where
  physicallyExistsFor : Quantity -> System -> Regime -> Prop
  procedureMeasures : Procedure -> Quantity -> System -> Regime -> Prop
  apparatusImplements : Apparatus -> Procedure -> Regime -> Prop
  accessibleTo : Agent -> Apparatus -> Regime -> Prop
  procedurePerformedBy : Agent -> Procedure -> System -> Regime -> Prop

def MeasurementContext.OperationallyAccessible
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime) : Prop :=
  exists procedure apparatus,
    context.procedureMeasures procedure quantity system regime /\
      context.apparatusImplements apparatus procedure regime /\
        context.accessibleTo agent apparatus regime

def MeasurementContext.MeasurementPerformedAt
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime) : Prop :=
  exists procedure,
    context.procedureMeasures procedure quantity system regime /\
      context.procedurePerformedBy agent procedure system regime

def MeasurementContext.ObserverIndependentExistence
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Agent Regime)
    (quantity : Quantity) (system : System) (regime : Regime) : Prop :=
  context.physicallyExistsFor quantity system regime

end PhysicsLogic.Philosophy.CombinedObservabilityMeasurementContext
