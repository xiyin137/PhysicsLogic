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

/-- Trace-class support for a concrete operator family. Trace-class and
heat-kernel trace existence are represented by typed witness carriers mapped
into the ambient operator families, not by arbitrary predicates over all
operators. -/
structure TraceClassSupport (State : Type u) where
  id : SupportId
  Operator : Type v
  actsOn : Operator -> State -> State
  TraceClassOperator : Type v
  traceClassOperator : TraceClassOperator -> Operator
  traceClassOperator_nonempty : Nonempty TraceClassOperator
  traceClassSupport : SupportId
  heatKernelOperator : Type w
  heatKernelActsOn : heatKernelOperator -> State -> State
  HeatKernelTraceOperator : Type w
  heatKernelTraceOperator : HeatKernelTraceOperator -> heatKernelOperator
  heatKernelTraceOperator_nonempty : Nonempty HeatKernelTraceOperator
  heatKernelTraceSupport : SupportId
  cyclicityWhenNeeded : TraceCyclicitySupport
  spectrum : SpectrumInputStatus State
  source : Option SourceLocator := none
  notes : String := ""

namespace TraceClassSupport

/-- Predicate view of trace-class operators derived from the typed witness
carrier. -/
structure traceClass
    {State : Type u} (support : TraceClassSupport.{u, v, w} State)
    (operator : support.Operator) where
  witness : support.TraceClassOperator
  witness_eq :
    support.traceClassOperator witness = operator

/-- Predicate view of heat-kernel operators whose trace existence has a typed
witness. -/
structure heatKernelTraceExists
    {State : Type u} (support : TraceClassSupport.{u, v, w} State)
    (operator : support.heatKernelOperator) where
  witness : support.HeatKernelTraceOperator
  witness_eq :
    support.heatKernelTraceOperator witness = operator

end TraceClassSupport

structure TraceFunctionalData (State : Type u) where
  traceSupport : TraceClassSupport State
  TraceValue : Type w
  trace : traceSupport.Operator -> TraceValue
  notes : String := ""

structure GradedTraceData (State Beta IndexValue : Type u) where
  parityWeight : State -> Int
  traceClassSupport : TraceClassSupport State
  TraceExpression : Type v
  betaValue : Beta -> ℝ
  positiveBeta_nonempty : ∃ beta, 0 < betaValue beta
  indexValue : Beta -> IndexValue
  traceExpressionAt : Beta -> TraceExpression
  traceValue : TraceExpression -> IndexValue
  traceFormula :
    (b : Beta) -> (hb : 0 < betaValue b) ->
      traceValue (traceExpressionAt b) = indexValue b
  gradingSupport : SupportId
  notes : String := ""

structure HeatKernelTraceSupport (State Beta : Type u) where
  id : SupportId
  betaValue : Beta -> ℝ
  TraceParameter : Type u
  traceBeta : TraceParameter -> Beta
  traceBeta_positive : ∀ parameter, 0 < betaValue (traceBeta parameter)
  traceParameter_nonempty : Nonempty TraceParameter
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

namespace HeatKernelTraceSupport

structure heatKernelTraceExists {State Beta : Type u}
    (support : HeatKernelTraceSupport State Beta) (beta : Beta)
    (_hbeta : 0 < support.betaValue beta) where
  parameter : support.TraceParameter
  parameter_beta_eq : support.traceBeta parameter = beta

end HeatKernelTraceSupport

end PhysicsLogic.MathSupport
