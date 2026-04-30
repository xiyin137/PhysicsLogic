import PhysicsLogic.QFT.Supersymmetry.QuantumMechanics

/-!
# Witten-Index Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x

/-- Witten-index data with typed regulator parameter and integer-valued index.
Positive inverse-temperature/regulator values are not an arbitrary predicate:
they are the canonical inequality `0 < betaValue beta`. -/
structure WittenIndexData where
  id : String
  system : SUSYQuantumMechanics.{u}
  Beta : Type v
  TraceExpression : Type w
  RegulatorParameter : Type x
  betaValue : Beta -> ℝ
  positiveBeta_nonempty : ∃ beta, 0 < betaValue beta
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
    (b : Beta) -> (h : 0 < betaValue b) ->
      traceValue (traceExpressionAt b) = indexValue b
  regulatorParameter : RegulatorParameter
  definitionSupport : SupportId
  traceSupport : SupportId
  betaIndependenceSupport : SupportId
  positiveEnergyPairingSupport : SupportId
  notes : String := ""

namespace WittenIndexData

/-- Positive regulator values are exactly positive real values of the selected
beta map. -/
def positiveBeta (index : WittenIndexData.{u, v, w, x})
    (beta : index.Beta) : Prop :=
  0 < index.betaValue beta

end WittenIndexData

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

/-- A nonzero evaluated trace at a positive regulator proves that the Witten
index is nonzero.  This is the small logical step needed after a concrete
finite trace computation has been performed. -/
theorem WittenIndexDefined.nonzero_of_traceValue_ne_zero
    (index : WittenIndexData.{u, v, w, x})
    (h_defined : WittenIndexDefined index)
    (beta : index.Beta) (h_beta : index.positiveBeta beta)
    (h_trace :
      index.traceValue (index.traceExpressionAt beta) ≠ 0) :
    WittenIndexNonzero index := by
  refine ⟨beta, h_beta, ?_⟩
  intro h_index_zero
  exact h_trace ((h_defined beta h_beta).trans h_index_zero)

/-- If the Witten index is beta-independent and nonzero at one positive
regulator, then it is nonzero at every positive regulator. -/
theorem WittenIndexBetaIndependent.nonzero_at_positive
    (index : WittenIndexData.{u, v, w, x})
    (h_beta_independent : WittenIndexBetaIndependent index)
    (h_nonzero : WittenIndexNonzero index)
    (beta : index.Beta) (h_beta : index.positiveBeta beta) :
    index.indexValue beta ≠ 0 := by
  rcases h_nonzero with ⟨beta₀, h_beta₀, h_index₀⟩
  intro h_index
  apply h_index₀
  calc
    index.indexValue beta₀ = index.indexValue beta :=
      h_beta_independent beta₀ beta h_beta₀ h_beta
    _ = 0 := h_index

end PhysicsLogic.QFT.Supersymmetry
