import PhysicsLogic.QFT.Supersymmetry.QuantumMechanics

/-!
# Witten-Index Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x

/-- Paper-level data saying that a trace expression is the regulated graded
supertrace kernel `(-1)^F e^{-βH}` for the selected SUSY-QM system.

This deliberately stops short of Mathlib trace-class analysis: it records the
fermion-parity operator, Hamiltonian operator, and weighted evolution kernel
that the paper-level trace expression uses. -/
structure GradedSupertraceExpressionLaw
    (system : SUSYQuantumMechanics.{u, v}) (TraceExpression : Type w)
    (expr : TraceExpression) where
  traceExpression : TraceExpression
  traceExpression_eq : traceExpression = expr
  betaValue : ℝ
  fermionParityOperator : system.stateSpace.State -> system.stateSpace.State
  fermionParityOperator_eq_system :
    fermionParityOperator = system.fermionParityOperator
  hamiltonianOperator : system.stateSpace.State -> system.stateSpace.State
  hamiltonianOperator_eq_system :
    hamiltonianOperator = system.algebra.hamiltonian
  weightedEvolutionKernel : system.stateSpace.State -> system.stateSpace.State
  parityAfterEvolutionKernel : system.stateSpace.State -> system.stateSpace.State
  parityAfterEvolution_eq :
    ∀ state,
      parityAfterEvolutionKernel state =
        fermionParityOperator (weightedEvolutionKernel state)
  support : SupportId
  notes : String := ""

/-- Paper-level positive-energy pairing law for the spectrum underlying a
Witten trace expression.  This is spectral data rather than trace-class
infrastructure: positive-energy bosonic and fermionic multiplicities must be
paired before the Witten-index cancellation theorem can apply. -/
structure PositiveEnergyTracePairingLaw where
  EnergyLevel : Type u
  fintypeEnergy : Fintype EnergyLevel
  energy : EnergyLevel -> ℝ
  energy_nonnegative : ∀ level, 0 ≤ energy level
  bosonicMultiplicity : EnergyLevel -> Nat
  fermionicMultiplicity : EnergyLevel -> Nat
  positiveEnergy_pairing :
    ∀ level, energy level ≠ 0 ->
      bosonicMultiplicity level = fermionicMultiplicity level
  support : SupportId
  notes : String := ""

/-- Witten-index data with typed regulator parameter and integer-valued index.
Positive inverse-temperature/regulator values are not an arbitrary predicate:
they are the canonical inequality `0 < betaValue beta`. -/
structure WittenIndexData where
  id : String
  system : SUSYQuantumMechanics.{u, v}
  Beta : Type v
  TraceExpression : Type w
  RegulatorParameter : Type x
  betaValue : Beta -> ℝ
  positiveBeta_nonempty : ∃ beta, 0 < betaValue beta
  indexValue : Beta -> Int
  /-- The regulated graded trace expression, such as
      `Tr((-1)^F exp(-β H))`, at the selected positive trace parameter. -/
  traceExpressionAt : Beta -> TraceExpression
  /-- The trace expression is the paper-level graded supertrace kernel built
      from fermion parity and the Hamiltonian, not merely an arbitrary
      integer-valued function. -/
  traceExpressionSupertraceLaw :
    (b : Beta) -> (h : 0 < betaValue b) ->
      GradedSupertraceExpressionLaw system TraceExpression (traceExpressionAt b)
  /-- Evaluation of the trace expression in the imported analytic framework. -/
  traceValue : TraceExpression -> Int
  /-- The trace formula computes the integer-valued index. This is an equality,
      not an unconstrained proposition, so the trace expression cannot float
      independently of `indexValue`. -/
  traceFormula :
    (b : Beta) -> (h : 0 < betaValue b) ->
      traceValue (traceExpressionAt b) = indexValue b
  /-- The Witten index is independent of the positive regulator parameter.
      This is structural paper data, not just a downstream support label. -/
  betaIndependent :
    ∀ b₁ b₂,
      0 < betaValue b₁ ->
      0 < betaValue b₂ ->
      indexValue b₁ = indexValue b₂
  regulatorParameter : RegulatorParameter
  definitionSupport : SupportId
  traceSupport : SupportId
  betaIndependenceSupport : SupportId
  positiveEnergyPairingSupport : SupportId
  /-- Positive-energy bosonic and fermionic spectral multiplicities are paired
      structurally; the support id records where this paper-level law enters. -/
  positiveEnergyPairingLaw : PositiveEnergyTracePairingLaw.{u}
  positiveEnergyPairingLaw_support :
    positiveEnergyPairingLaw.support = positiveEnergyPairingSupport
  notes : String := ""

structure WittenIndexSupport where
  index : WittenIndexData.{u, v, w, x}
  definitionSupport : SupportId
  spectralSupport : SupportId
  pairingSupport : SupportId
  deformationSupport : SupportId
  definitionSupportMatches :
    index.definitionSupport = definitionSupport
  spectralSupportMatches :
    index.traceSupport = spectralSupport
  pairingSupportMatches :
    index.positiveEnergyPairingSupport = pairingSupport
  deformationSupportMatches :
    index.betaIndependenceSupport = deformationSupport
  notes : String := ""

structure WittenIndexDefined (index : WittenIndexData.{u, v, w, x}) : Prop where
  traceFormula :
    ∀ b, 0 < index.betaValue b ->
      index.traceValue (index.traceExpressionAt b) = index.indexValue b

structure WittenIndexBetaIndependent (index : WittenIndexData.{u, v, w, x}) : Prop where
  betaIndependent :
    ∀ b₁ b₂,
      0 < index.betaValue b₁ ->
      0 < index.betaValue b₂ ->
      index.indexValue b₁ = index.indexValue b₂

/-- The structural β-independence law on `WittenIndexData` supplies the
standalone proposition view used by older derivation interfaces. -/
def WittenIndexData.toBetaIndependent
    (index : WittenIndexData.{u, v, w, x}) :
    WittenIndexBetaIndependent index where
  betaIndependent := index.betaIndependent

/-- Projection theorem for the structural graded-supertrace law. -/
def WittenIndexData.supertraceLawAt
    (index : WittenIndexData.{u, v, w, x})
    (beta : index.Beta) (h_beta : 0 < index.betaValue beta) :
    GradedSupertraceExpressionLaw index.system index.TraceExpression
      (index.traceExpressionAt beta) :=
  index.traceExpressionSupertraceLaw beta h_beta

/-- Projection theorem for the structural positive-energy pairing law. -/
theorem WittenIndexData.positiveEnergyPairingLaw_support_eq
    (index : WittenIndexData.{u, v, w, x}) :
    index.positiveEnergyPairingLaw.support =
      index.positiveEnergyPairingSupport :=
  index.positiveEnergyPairingLaw_support

/-- Typed evidence that the Witten index is nonzero at a positive regulator
value.  The witness records the regulator point instead of hiding it inside a
standalone existential predicate. -/
structure NonzeroWittenIndexWitness
    (index : WittenIndexData.{u, v, w, x}) where
  beta : index.Beta
  beta_positive : 0 < index.betaValue beta
  index_ne_zero : index.indexValue beta ≠ 0

/-- A nonzero evaluated trace at a positive regulator proves that the Witten
index is nonzero.  This is the small logical step needed after a concrete
finite trace computation has been performed. -/
def WittenIndexDefined.nonzero_of_traceValue_ne_zero
    (index : WittenIndexData.{u, v, w, x})
    (h_defined : WittenIndexDefined index)
    (beta : index.Beta) (h_beta : 0 < index.betaValue beta)
    (h_trace :
      index.traceValue (index.traceExpressionAt beta) ≠ 0) :
    NonzeroWittenIndexWitness index where
  beta := beta
  beta_positive := h_beta
  index_ne_zero := by
    intro h_index_zero
    exact h_trace ((h_defined.traceFormula beta h_beta).trans h_index_zero)

/-- If the Witten index is beta-independent and nonzero at one positive
regulator, then it is nonzero at every positive regulator. -/
theorem WittenIndexBetaIndependent.nonzero_at_positive
    (index : WittenIndexData.{u, v, w, x})
    (h_beta_independent : WittenIndexBetaIndependent index)
    (h_nonzero : NonzeroWittenIndexWitness index)
    (beta : index.Beta) (h_beta : 0 < index.betaValue beta) :
    index.indexValue beta ≠ 0 := by
  intro h_index
  apply h_nonzero.index_ne_zero
  calc
    index.indexValue h_nonzero.beta = index.indexValue beta :=
      h_beta_independent.betaIndependent h_nonzero.beta beta
        h_nonzero.beta_positive h_beta
    _ = 0 := h_index

end PhysicsLogic.QFT.Supersymmetry
