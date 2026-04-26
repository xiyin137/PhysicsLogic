import PhysicsLogic.MathSupport.Spectral

/-!
# Trace Support

Trace records separate the mathematical existence of traces from the physics
claim that a particular trace computes an index, partition function, or
correlator.
-/

set_option autoImplicit false

namespace PhysicsLogic.MathSupport

open PhysicsLogic.PaperLogic

universe u v w

inductive TraceCyclicityUse where
  /-- Cyclicity is not required for this trace package. -/
  | notRequired
  /-- Cyclicity is proved or imported as part of the local framework. -/
  | used
  /-- Cyclicity is supplied as a source/literature input. -/
  | sourceSupplied
deriving DecidableEq, Repr

structure TraceCyclicitySupport where
  use : TraceCyclicityUse
  support : SupportId
  notes : String := ""
deriving Repr

inductive SpectrumInputStatus (State : Type u) where
  | notRequired (support : SupportId)
  | supplied (spectrum : DiscreteSpectrumSupport State)
  | sourceSupplied (support : SupportId)

/-- Trace-class support for a concrete operator family. This is not a support
token: `traceClass` and `heatKernelTraceExists` are propositions over the
operators supplied to the trace framework. -/
structure TraceClassSupport (State : Type u) where
  id : SupportId
  Operator : Type v
  actsOn : Operator -> State -> State
  traceClass : Operator -> Prop
  traceClassSupport : SupportId
  heatKernelOperator : Type w
  heatKernelActsOn : heatKernelOperator -> State -> State
  heatKernelTraceExists : heatKernelOperator -> Prop
  heatKernelTraceSupport : SupportId
  cyclicityWhenNeeded : TraceCyclicitySupport
  spectrum : SpectrumInputStatus State
  source : Option SourceLocator := none
  notes : String := ""

def TraceClassSupport.AllTraceClass
    {State : Type u} (support : TraceClassSupport.{u, v, w} State) : Prop :=
  ∀ operator, support.traceClass operator

structure TraceFunctionalData (State : Type u) where
  traceSupport : TraceClassSupport State
  TraceValue : Type w
  trace : traceSupport.Operator -> TraceValue
  notes : String := ""

structure GradedTraceData (State Beta IndexValue : Type u) where
  parityWeight : State -> Int
  traceClassSupport : TraceClassSupport State
  TraceExpression : Type v
  positiveBeta : Beta -> Prop
  indexValue : Beta -> IndexValue
  traceExpressionAt : Beta -> TraceExpression
  traceValue : TraceExpression -> IndexValue
  traceFormula :
    (b : Beta) -> (hb : positiveBeta b) ->
      traceValue (traceExpressionAt b) = indexValue b
  gradingSupport : SupportId
  notes : String := ""

def GradedTraceData.IsDefined
    {State Beta IndexValue : Type u}
    (data : GradedTraceData.{u, v} State Beta IndexValue) : Prop :=
  ∀ b, data.positiveBeta b ->
    data.traceValue (data.traceExpressionAt b) = data.indexValue b

structure HeatKernelTraceSupport (State Beta : Type u) where
  id : SupportId
  positiveBeta : Beta -> Prop
  heatKernelTraceExists : (b : Beta) -> positiveBeta b -> Prop
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

end PhysicsLogic.MathSupport
