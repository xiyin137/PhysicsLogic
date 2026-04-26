import PhysicsLogic.QFT.Supersymmetry.QuantumMechanics

/-!
# Witten-Index Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x

/-- Witten-index data with typed regulator parameter and integer-valued index.
The trace formula is a proposition indexed by positive regulator values. -/
structure WittenIndexData where
  id : String
  system : SUSYQuantumMechanics.{u}
  Beta : Type v
  TraceExpression : Type w
  RegulatorParameter : Type x
  positiveBeta : Beta -> Prop
  positiveBeta_nonempty : ∃ beta, positiveBeta beta
  indexValue : Beta -> Int
  /-- The regulated graded trace expression, such as
      `Tr((-1)^F exp(-β H))`, at the selected positive trace parameter. -/
  traceExpressionAt : Beta -> TraceExpression
  /-- Evaluation of the trace expression in the imported analytic framework. -/
  traceValue : TraceExpression -> Int
  /-- The trace formula computes the integer-valued index. This is an equality,
      not an unconstrained proposition, so the trace expression cannot float
      independently of `indexValue`. -/
  traceFormula :
    (b : Beta) -> (h : positiveBeta b) ->
      traceValue (traceExpressionAt b) = indexValue b
  regulatorParameter : RegulatorParameter
  definitionSupport : SupportId
  traceSupport : SupportId
  betaIndependenceSupport : SupportId
  positiveEnergyPairingSupport : SupportId
  notes : String := ""

structure WittenIndexSupport where
  index : WittenIndexData.{u, v, w, x}
  definitionSupport : SupportId
  spectralSupport : SupportId
  pairingSupport : SupportId
  deformationSupport : SupportId
  notes : String := ""

def WittenIndexDefined (index : WittenIndexData.{u, v, w, x}) : Prop :=
  ∀ b, index.positiveBeta b ->
    index.traceValue (index.traceExpressionAt b) = index.indexValue b

def WittenIndexBetaIndependent (index : WittenIndexData.{u, v, w, x}) : Prop :=
  ∀ b₁ b₂,
    index.positiveBeta b₁ ->
    index.positiveBeta b₂ ->
    index.indexValue b₁ = index.indexValue b₂

def WittenIndexNonzero (index : WittenIndexData.{u, v, w, x}) : Prop :=
  ∃ b, index.positiveBeta b ∧ index.indexValue b ≠ 0

end PhysicsLogic.QFT.Supersymmetry
