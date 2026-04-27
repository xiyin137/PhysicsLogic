import PhysicsLogic.Quantum.Basic
import PhysicsLogic.Quantum.Composite
import PhysicsLogic.Assumptions
import Mathlib.Tactic

namespace PhysicsLogic.Quantum

open PhysicsLogic.PaperLogic

/-- Probability (Born rule) -/
noncomputable def bornRule {H : Type _} [QuantumStateSpace H]
    (ψ φ : PureState H) : ℝ :=
  let z := innerProduct ψ.vec φ.vec
  z.re ^ 2 + z.im ^ 2

/-- Two states are orthogonal -/
def orthogonal {H : Type _} [QuantumStateSpace H] (ψ φ : H) : Prop :=
  innerProduct ψ φ = 0

/-- Singlet state (Bell state as a pure state) -/
noncomputable def singlet {T : TensorProductSpace Qubit Qubit} (basis : QubitBasis)
    (bell : BellState basis T) : PureState T.carrier :=
  bell.toPureState

/-- Orthogonal states have zero probability -/
theorem orthogonal_zero_prob {H : Type _} [QuantumStateSpace H]
    (ψ φ : PureState H)
    (h : orthogonal ψ.vec φ.vec) :
    bornRule ψ φ = 0 := by
  unfold bornRule orthogonal innerProduct at *
  simp [h]

-- ========================================
-- OBSERVABLES AND EXPECTATION VALUES
-- ========================================

/-- A bounded/everywhere-defined Hermitian operator on a quantum state space.
General QFT observables are often unbounded; those use `UnboundedObservable`
below. Keeping the bounded case separate prevents the library from silently
pretending every physically relevant operator is defined on the whole Hilbert
space. -/
structure Observable (H : Type*) [QuantumStateSpace H] where
  /-- Apply the observable to a state (as a linear operator) -/
  apply : H → H
  /-- Observables are linear -/
  linear : ∀ (a : ℂ) (ψ φ : H), apply (a • ψ + φ) = a • apply ψ + apply φ
  /-- Self-adjointness: ⟨ψ|Aφ⟩ = ⟨Aψ|φ⟩ (no conjugation needed in Mathlib's convention) -/
  hermitian : ∀ (ψ φ : H), @inner ℂ H _ ψ (apply φ) = @inner ℂ H _ (apply ψ) φ

/-- An unbounded observable with explicit domain and adjoint-graph semantics.

The library does not collapse this to an everywhere-defined operator: linearity
and symmetry are required only on the stated domain.  Density and
self-adjointness are not mere support labels here.  The adjoint domain is
specified by the standard Hilbert-space graph condition, and self-adjointness
requires equality of the operator with that adjoint on the domain.  Deep
existence theorems about closed operators or spectral measures can still be
imported as support, but the observable interface itself no longer permits a
physically unbounded operator without the relevant domain semantics. -/
structure UnboundedObservable (H : Type*) [QuantumStateSpace H] where
  domain : Set H
  domain_nonempty : ∃ state, state ∈ domain
  domain_dense : closure domain = Set.univ
  domain_smul_add :
    ∀ (a : ℂ) (ψ φ : H), ψ ∈ domain -> φ ∈ domain -> a • ψ + φ ∈ domain
  apply : (state : H) -> state ∈ domain -> H
  mapsDomain : ∀ state hstate, apply state hstate ∈ domain
  linear_on_domain :
    ∀ (a : ℂ) (ψ φ : H) (hψ : ψ ∈ domain) (hφ : φ ∈ domain),
      apply (a • ψ + φ) (domain_smul_add a ψ φ hψ hφ) =
        a • apply ψ hψ + apply φ hφ
  symmetric_on_domain :
    ∀ (ψ φ : H) (hψ : ψ ∈ domain) (hφ : φ ∈ domain),
      @inner ℂ H _ ψ (apply φ hφ) = @inner ℂ H _ (apply ψ hψ) φ
  /-- Domain of the Hilbert-space adjoint. -/
  adjointDomain : Set H
  /-- Action of the adjoint on its domain. -/
  adjointApply : (state : H) -> state ∈ adjointDomain -> H
  /-- Graph characterization of the adjoint domain and value. -/
  adjoint_graph :
    ∀ φ : H, φ ∈ adjointDomain ↔
      ∃ η : H,
        (∀ (ψ : H) (hψ : ψ ∈ domain),
          @inner ℂ H _ φ (apply ψ hψ) = @inner ℂ H _ η ψ) ∧
        ∀ hφ : φ ∈ adjointDomain, adjointApply φ hφ = η
  /-- A self-adjoint observable has the same domain as its adjoint. -/
  self_adjoint_domain : adjointDomain = domain
  /-- A self-adjoint observable agrees with its adjoint on that common domain. -/
  self_adjoint_action :
    ∀ (ψ : H) (hψ : ψ ∈ domain),
      adjointApply ψ (by simpa [self_adjoint_domain] using hψ) = apply ψ hψ
  domainSupport : SupportId
  selfAdjointnessSupport : SupportId
  notes : String := ""

/-- Apply observable to a state. -/
def apply_observable {H : Type*} [QuantumStateSpace H] (A : Observable H) (ψ : H) : H :=
  A.apply ψ

/-- Expectation value ⟨ψ|A|ψ⟩. -/
noncomputable def expectation {H : Type*} [QuantumStateSpace H]
    (ψ : PureState H) (A : Observable H) : ℂ :=
  innerProduct ψ.vec (apply_observable A ψ.vec)

/-- Real-valued expectation value. -/
noncomputable def expectation_value {H : Type*} [QuantumStateSpace H]
    (ψ : PureState H) (A : Observable H) : ℝ :=
  (expectation ψ A).re

/-- Any bounded observable can be viewed as an unbounded observable whose
domain is the whole Hilbert space. -/
def Observable.toUnbounded {H : Type*} [QuantumStateSpace H]
    (A : Observable H) (support : SupportId) : UnboundedObservable H where
  domain := Set.univ
  domain_nonempty := ⟨0, by simp⟩
  domain_dense := by
    simp
  domain_smul_add := by
    intro _ _ _ _ _
    trivial
  apply := fun state _ => A.apply state
  mapsDomain := by
    intro _ _
    trivial
  linear_on_domain := by
    intro a ψ φ _ _
    exact A.linear a ψ φ
  symmetric_on_domain := by
    intro ψ φ _ _
    exact A.hermitian ψ φ
  adjointDomain := Set.univ
  adjointApply := fun state _ => A.apply state
  adjoint_graph := by
    intro φ
    constructor
    · intro _
      refine ⟨A.apply φ, ?_, ?_⟩
      · intro ψ _
        exact A.hermitian φ ψ
      · intro _
        rfl
    · intro _
      trivial
  self_adjoint_domain := rfl
  self_adjoint_action := by
    intro _ _
    rfl
  domainSupport := support
  selfAdjointnessSupport := support

inductive MeasurementUpdateKind where
  | projective
  | povm
  | algebraicInstrument
  | operationalRecord
  | paperDefined
deriving DecidableEq, Repr

inductive MeasurementProbabilityRuleKind where
  | spectralProjection
  | povmEffect
  | algebraicStateEvaluation
  | operationalFrequencyModel
  | paperDefined
deriving DecidableEq, Repr

/-- Probability rule for a quantum measurement. The probability is not an
independent table: each outcome has an effect operator and the probability is
the corresponding expectation value. General continuous/spectral measures can
still be represented by choosing an outcome type and an appropriate recomposer
in the enclosing measurement scheme. -/
structure MeasurementProbabilityRule
    (H : Type*) [QuantumStateSpace H] (Outcome : Type*) where
  kind : MeasurementProbabilityRuleKind
  effect : Outcome -> Observable H
  effectExpectation_nonnegative :
    ∀ state outcome, 0 ≤ expectation_value state (effect outcome)
  support : SupportId
  notes : String := ""

namespace MeasurementProbabilityRule

/-- Born/effect probability derived from the outcome effect. -/
noncomputable def probability
    {H : Type*} [QuantumStateSpace H] {Outcome : Type*}
    (rule : MeasurementProbabilityRule H Outcome) :
    PureState H -> Outcome -> ℝ :=
  fun state outcome => expectation_value state (rule.effect outcome)

theorem probability_nonnegative
    {H : Type*} [QuantumStateSpace H] {Outcome : Type*}
    (rule : MeasurementProbabilityRule H Outcome) :
    ∀ state outcome, 0 ≤ rule.probability state outcome :=
  rule.effectExpectation_nonnegative

theorem probability_eq_effectExpectation
    {H : Type*} [QuantumStateSpace H] {Outcome : Type*}
    (rule : MeasurementProbabilityRule H Outcome) :
    ∀ state outcome, rule.probability state outcome = expectation_value state (rule.effect outcome) := by
  intro state outcome
  rfl

end MeasurementProbabilityRule

/-- State-update/instrument rule for a measurement.

The post-measurement state is not an unconstrained optional table.  Each
outcome has an operation on state vectors; the norm of that operation is the
Born/effect probability, and any returned pure state must be the normalized ray
of the operated vector.  This is still abstract enough to cover projective
measurements and POVM/instrument presentations, but it rules out a measurement
whose update map is unrelated to its probability rule. -/
structure MeasurementUpdateRule
    (H : Type*) [QuantumStateSpace H] (Outcome : Type*)
    (probabilityRule : MeasurementProbabilityRule H Outcome) where
  kind : MeasurementUpdateKind
  operation : Outcome -> H -> H
  operation_linear :
    ∀ outcome (a : ℂ) (ψ φ : H),
      operation outcome (a • ψ + φ) =
        a • operation outcome ψ + operation outcome φ
  operation_probability :
    ∀ state outcome,
      ‖operation outcome state.vec‖ ^ 2 =
        probabilityRule.probability state outcome
  postState : PureState H -> Outcome -> Option (PureState H)
  postState_defined_of_positive :
    ∀ state outcome,
      0 < probabilityRule.probability state outcome ->
        ∃ updated, postState state outcome = some updated
  postState_none_of_zero :
    ∀ state outcome,
      probabilityRule.probability state outcome = 0 ->
        postState state outcome = none
  postState_normalizes_operation :
    ∀ state outcome updated,
      postState state outcome = some updated ->
        ∃ c : ℂ, c ≠ 0 ∧
          updated.vec = c • operation outcome state.vec
  support : SupportId
  notes : String := ""

namespace MeasurementUpdateRule

theorem positive_probability_of_postState
    {H : Type*} [QuantumStateSpace H] {Outcome : Type*}
    {probabilityRule : MeasurementProbabilityRule H Outcome}
    (rule : MeasurementUpdateRule H Outcome probabilityRule)
    (state : PureState H) (outcome : Outcome) (updated : PureState H)
    (hupdated : rule.postState state outcome = some updated) :
    probabilityRule.probability state outcome ≠ 0 := by
  intro hzero
  have hnone := rule.postState_none_of_zero state outcome hzero
  simp [hupdated] at hnone

end MeasurementUpdateRule

/-- A measurement scheme records the experimental/logical interface used to
extract outcomes from a quantum state. This is deliberately not identified with
an observable alone: a paper may need the outcome space, probability rule,
state-update convention, apparatus idealization, and support separately. -/
structure MeasurementScheme (H : Type*) [QuantumStateSpace H] where
  Outcome : Type*
  observable : Observable H
  outcomeValue : Outcome -> ℂ
  recomposeEffects : (Outcome -> H) -> H
  probabilityRule : MeasurementProbabilityRule H Outcome
  /-- Outcome-space integration/summation functional used to normalize the
      Born/effect probabilities.  For finite measurements this is a finite
      sum; for continuous measurements it is supplied by spectral/POVM support. -/
  probabilityTotal : (Outcome -> ℝ) -> ℝ
  /-- Normalization of the derived probability law. -/
  probability_normalized :
    ∀ state, probabilityTotal (probabilityRule.probability state) = 1
  observableResolvedByEffects :
    ∀ state,
      observable.apply state =
        recomposeEffects
          (fun outcome =>
            outcomeValue outcome • (probabilityRule.effect outcome).apply state)
  updateKind : MeasurementUpdateKind
  normalizationCondition : PureState H -> Prop
  normalizationCondition_iff_probabilityTotal :
    ∀ state,
      normalizationCondition state ↔
        probabilityTotal (probabilityRule.probability state) = 1
  normalizationSupport : SupportId
  updateRule : MeasurementUpdateRule H Outcome probabilityRule
  updateRule_kind : updateRule.kind = updateKind
  updateSupport : SupportId
  resolutionSupport : SupportId
  support : SupportId
  caveats : List String
  notes : String := ""

noncomputable def MeasurementScheme.probability
    {H : Type*} [QuantumStateSpace H] (scheme : MeasurementScheme H) :
    PureState H -> scheme.Outcome -> ℝ :=
  scheme.probabilityRule.probability

def MeasurementScheme.HasNormalizedProbabilities
    {H : Type*} [QuantumStateSpace H] (scheme : MeasurementScheme H) : Prop :=
  ∀ state, scheme.probabilityTotal (scheme.probability state) = 1

theorem MeasurementScheme.normalizationCondition_holds
    {H : Type*} [QuantumStateSpace H] (scheme : MeasurementScheme H) :
    ∀ state, scheme.normalizationCondition state := by
  intro state
  exact (scheme.normalizationCondition_iff_probabilityTotal state).2
    (scheme.probability_normalized state)

noncomputable def MeasurementScheme.postMeasurementState
    {H : Type*} [QuantumStateSpace H] (scheme : MeasurementScheme H) :
    PureState H -> scheme.Outcome -> Option (PureState H) :=
  scheme.updateRule.postState

theorem MeasurementScheme.postMeasurementState_sound
    {H : Type*} [QuantumStateSpace H] (scheme : MeasurementScheme H)
    (state : PureState H) (outcome : scheme.Outcome) (updated : PureState H)
    (hupdated : scheme.postMeasurementState state outcome = some updated) :
    ∃ c : ℂ, c ≠ 0 ∧
      updated.vec = c • scheme.updateRule.operation outcome state.vec :=
  scheme.updateRule.postState_normalizes_operation state outcome updated hupdated

/-- Finite-outcome measurement data, common in Bell/CHSH and textbook quantum
mechanics benchmarks. The finite case can state normalization as an actual sum
instead of a generic support condition. -/
structure FiniteMeasurementScheme (H : Type*) [QuantumStateSpace H] (n : ℕ) where
  observable : Observable H
  outcomeValue : Fin n -> ℂ
  effect : Fin n -> Observable H
  effectCompleteness : ∀ state, ∑ outcome : Fin n, (effect outcome).apply state = state
  observableResolvedByEffects :
    ∀ state,
      observable.apply state =
        ∑ outcome : Fin n, outcomeValue outcome • (effect outcome).apply state
  updateKind : MeasurementUpdateKind
  effectExpectation_nonnegative :
    ∀ state outcome, 0 ≤ expectation_value state (effect outcome)
  probability_normalized :
    ∀ state, ∑ outcome : Fin n, expectation_value state (effect outcome) = 1
  updateSupport : SupportId
  updateRule :
    MeasurementUpdateRule H (Fin n)
      { kind := .povmEffect
        effect := effect
        effectExpectation_nonnegative := effectExpectation_nonnegative
        support := updateSupport
        notes := "" }
  updateRule_kind : updateRule.kind = updateKind
  resolutionSupport : SupportId
  support : SupportId
  caveats : List String
  notes : String := ""

namespace FiniteMeasurementScheme

/-- Finite-outcome Born/effect probability derived from the corresponding
effect operator. -/
noncomputable def probability
    {H : Type*} [QuantumStateSpace H] {n : ℕ}
    (scheme : FiniteMeasurementScheme H n) :
    PureState H -> Fin n -> ℝ :=
  fun state outcome => expectation_value state (scheme.effect outcome)

theorem probability_nonnegative
    {H : Type*} [QuantumStateSpace H] {n : ℕ}
    (scheme : FiniteMeasurementScheme H n) :
    ∀ state outcome, 0 ≤ scheme.probability state outcome :=
  scheme.effectExpectation_nonnegative

theorem probability_eq_effectExpectation
    {H : Type*} [QuantumStateSpace H] {n : ℕ}
    (scheme : FiniteMeasurementScheme H n) :
    ∀ state outcome, scheme.probability state outcome = expectation_value state (scheme.effect outcome) := by
  intro state outcome
  rfl

noncomputable def postMeasurementState
    {H : Type*} [QuantumStateSpace H] {n : ℕ}
    (scheme : FiniteMeasurementScheme H n) :
    PureState H -> Fin n -> Option (PureState H) :=
  scheme.updateRule.postState

theorem postMeasurementState_sound
    {H : Type*} [QuantumStateSpace H] {n : ℕ}
    (scheme : FiniteMeasurementScheme H n)
    (state : PureState H) (outcome : Fin n) (updated : PureState H)
    (hupdated : scheme.postMeasurementState state outcome = some updated) :
    ∃ c : ℂ, c ≠ 0 ∧
      updated.vec = c • scheme.updateRule.operation outcome state.vec :=
  scheme.updateRule.postState_normalizes_operation state outcome updated hupdated

end FiniteMeasurementScheme

/-- Projective measurement metadata. The projectors are observables in this
lightweight interface, and the idempotence/orthogonality/completeness laws are
explicit operator relations rather than hidden textbook slogans. For infinite
or continuous outcome spaces, `recompose` records the chosen sum/integral
operation used to reconstruct a state from its projected components. -/
structure ProjectiveMeasurementData
    (H : Type*) [QuantumStateSpace H] (Outcome : Type*) where
  observable : Observable H
  projector : Outcome -> Observable H
  outcomeEigenvalue : Outcome -> ℂ
  recompose : (Outcome -> H) -> H
  idempotent : ∀ outcome state,
    (projector outcome).apply ((projector outcome).apply state) =
      (projector outcome).apply state
  orthogonalProjectors : ∀ outcome₁ outcome₂,
    outcome₁ ≠ outcome₂ ->
      ∀ state,
        (projector outcome₁).apply ((projector outcome₂).apply state) = 0
  completenessRelation : ∀ state,
    recompose (fun outcome => (projector outcome).apply state) = state
  spectralDecomposition : ∀ state,
    observable.apply state =
      recompose
        (fun outcome => outcomeEigenvalue outcome • (projector outcome).apply state)
  orthogonalitySupport : SupportId
  completenessSupport : SupportId
  support : SupportId
  notes : String := ""

/-- Hermiticity forces the expectation value of a bounded observable to be real. -/
theorem expectation_im_zero {H : Type*} [QuantumStateSpace H]
    (ψ : PureState H) (A : Observable H) :
    (expectation ψ A).im = 0 := by
  have h_self :
      @inner ℂ H _ ψ.vec (A.apply ψ.vec) =
        @inner ℂ H _ (A.apply ψ.vec) ψ.vec :=
    A.hermitian ψ.vec ψ.vec
  have h_conj :
      @inner ℂ H _ (A.apply ψ.vec) ψ.vec =
        star (@inner ℂ H _ ψ.vec (A.apply ψ.vec)) := by
    simp [inner_conj_symm]
  have h_eq : expectation ψ A = star (expectation ψ A) := by
    unfold expectation apply_observable innerProduct
    exact h_self.trans h_conj
  have h_im := congrArg Complex.im h_eq
  simp at h_im
  linarith

-- ========================================
-- PAULI OPERATORS
-- ========================================

/-- Specification for Pauli operators on a qubit.
    The Pauli matrices σ_x, σ_y, σ_z form a basis for traceless Hermitian 2×2 matrices. -/
structure PauliOperators where
  /-- Pauli X matrix -/
  pauli_x : Observable Qubit
  /-- Pauli Y matrix -/
  pauli_y : Observable Qubit
  /-- Pauli Z matrix -/
  pauli_z : Observable Qubit
  /-- Pauli algebra: σ_x² = I -/
  pauli_x_sq : ∀ ψ : Qubit, pauli_x.apply (pauli_x.apply ψ) = ψ
  /-- Pauli algebra: σ_y² = I -/
  pauli_y_sq : ∀ ψ : Qubit, pauli_y.apply (pauli_y.apply ψ) = ψ
  /-- Pauli algebra: σ_z² = I -/
  pauli_z_sq : ∀ ψ : Qubit, pauli_z.apply (pauli_z.apply ψ) = ψ

/-- Pauli operator in a direction specified by angles (θ, φ) on the Bloch sphere
    σ_n = sin(θ)cos(φ)σ_x + sin(θ)sin(φ)σ_y + cos(θ)σ_z -/
noncomputable def pauliDirectionCoeffX (θ φ : ℝ) : ℂ :=
  ((Real.sin θ * Real.cos φ : ℝ) : ℂ)

noncomputable def pauliDirectionCoeffY (θ φ : ℝ) : ℂ :=
  ((Real.sin θ * Real.sin φ : ℝ) : ℂ)

noncomputable def pauliDirectionCoeffZ (θ : ℝ) : ℂ :=
  ((Real.cos θ : ℝ) : ℂ)

noncomputable def pauliDirectionApply (paulis : PauliOperators) (θ φ : ℝ) (ψ : Qubit) : Qubit :=
  pauliDirectionCoeffX θ φ • paulis.pauli_x.apply ψ +
  pauliDirectionCoeffY θ φ • paulis.pauli_y.apply ψ +
  pauliDirectionCoeffZ θ • paulis.pauli_z.apply ψ

/-- Assumptions for directional Pauli observable proof obligations. -/
structure PauliDirectionAssumptions (paulis : PauliOperators) (θ φ : ℝ) : Prop where
  linear : ∀ (a : ℂ) (ψ₁ ψ₂ : Qubit),
    pauliDirectionApply paulis θ φ (a • ψ₁ + ψ₂) =
      a • pauliDirectionApply paulis θ φ ψ₁ + pauliDirectionApply paulis θ φ ψ₂
  hermitian : ∀ (ψ₁ ψ₂ : Qubit),
    @inner ℂ Qubit _ ψ₁ (pauliDirectionApply paulis θ φ ψ₂) =
      @inner ℂ Qubit _ (pauliDirectionApply paulis θ φ ψ₁) ψ₂

/-- Directional Pauli operators are linear and Hermitian because they are real
linear combinations of the three Hermitian Pauli observables. -/
theorem pauliDirectionAssumptions_derived
    (paulis : PauliOperators) (θ φ : ℝ) :
    PauliDirectionAssumptions paulis θ φ := by
  constructor
  · intro a ψ₁ ψ₂
    unfold pauliDirectionApply
    rw [paulis.pauli_x.linear a ψ₁ ψ₂]
    rw [paulis.pauli_y.linear a ψ₁ ψ₂]
    rw [paulis.pauli_z.linear a ψ₁ ψ₂]
    module
  · intro ψ₁ ψ₂
    have hx :
        (starRingEnd ℂ) (pauliDirectionCoeffX θ φ) =
          pauliDirectionCoeffX θ φ := by
      unfold pauliDirectionCoeffX
      exact Complex.conj_ofReal _
    have hy :
        (starRingEnd ℂ) (pauliDirectionCoeffY θ φ) =
          pauliDirectionCoeffY θ φ := by
      unfold pauliDirectionCoeffY
      exact Complex.conj_ofReal _
    have hz :
        (starRingEnd ℂ) (pauliDirectionCoeffZ θ) =
          pauliDirectionCoeffZ θ := by
      unfold pauliDirectionCoeffZ
      exact Complex.conj_ofReal _
    unfold pauliDirectionApply
    simp [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
      paulis.pauli_x.hermitian ψ₁ ψ₂, paulis.pauli_y.hermitian ψ₁ ψ₂,
      paulis.pauli_z.hermitian ψ₁ ψ₂]
    rw [hx, hy, hz]

/-- Pauli operator in a direction specified by angles (θ, φ) on the Bloch sphere
    σ_n = sin(θ)cos(φ)σ_x + sin(θ)sin(φ)σ_y + cos(θ)σ_z -/
noncomputable def pauli_direction (paulis : PauliOperators) (θ φ : ℝ) :
    Observable Qubit where
  apply := pauliDirectionApply paulis θ φ
  linear := (pauliDirectionAssumptions_derived paulis θ φ).linear
  hermitian := (pauliDirectionAssumptions_derived paulis θ φ).hermitian

/-- Tensor product of observables on a tensor product space.
    Given observables A on H₁ and B on H₂, this defines A ⊗ B on the tensor product.
    This is kept abstract as the detailed construction depends on the tensor product structure. -/
structure TensorObservable {H₁ H₂ : Type*}
    [QuantumStateSpace H₁] [QuantumStateSpace H₂]
    (T : TensorProductSpace H₁ H₂) (A : Observable H₁) (B : Observable H₂) where
  /-- The tensor product observable on the carrier space -/
  obs : Observable T.carrier
  /-- Action on simple tensors: (A ⊗ B)(ψ ⊗ φ) = (Aψ) ⊗ (Bφ) -/
  action_on_tensors : ∀ (ψ : H₁) (φ : H₂),
    obs.apply (T.tensor ψ φ) = T.tensor (A.apply ψ) (B.apply φ)

/-- Notation for tensor observable (requires explicit tensor product structure) -/
notation:100 A " ⊗ᴼ[" T "] " B => TensorObservable T A B

-- ========================================
-- BELL STATE SPIN CORRELATIONS
-- ========================================

/-- Source-claim boundary for singlet state spin correlation (standard QM calculation)

    For the singlet state |ψ⟩ = (|01⟩ - |10⟩)/√2,
    measuring spin along directions a and b gives:
    ⟨ψ| σ_a ⊗ σ_b |ψ⟩ = -cos(a - b)

    This is the famous quantum mechanical prediction for EPR pairs. -/
def singlet_pauli_correlation_from_source_claim (basis : QubitBasis)
    (bell : BellState basis qubitTensorProduct)
    (paulis : PauliOperators) (a b : ℝ)
    (tensorObs : TensorObservable qubitTensorProduct
      (pauli_direction paulis (Real.pi / 2) a)
      (pauli_direction paulis (Real.pi / 2) b))
    (h_phys : SourceClaimFor AssumptionId.quantumSingletPauliCorrelation
      (expectation_value (singlet basis bell) tensorObs.obs =
        -Real.cos (a - b))) :
    expectation_value (singlet basis bell) tensorObs.obs =
    -Real.cos (a - b) := by
  exact h_phys.discharge

end PhysicsLogic.Quantum
