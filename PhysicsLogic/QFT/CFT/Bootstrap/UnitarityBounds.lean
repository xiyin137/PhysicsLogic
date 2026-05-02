-- ModularPhysics/Core/QFT/CFT/Bootstrap/UnitarityBounds.lean
import PhysicsLogic.QFT.CFT.Bootstrap.CrossingSymmetry
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.CFT.Bootstrap

open CFT


/- ============= UNITARITY BOUNDS ============= -/

/-- Typed witness that a quasi-primary belongs to a symmetric traceless
spin-`ℓ` representation. -/
structure SymmetricTracelessRole (d : ℕ) (H : Type _) where
  operator : QuasiPrimary d H
  spinRank : ℕ
  spin_eq_rank : operator.spin = spinRank

/-- Typed witness for a conserved spin-one current.  The residual field is a
boundary interface for the analytic divergence operation rather than an
unconstrained predicate. -/
structure ConservedCurrentRole (d : ℕ) (H : Type _) [Zero H] where
  operator : QuasiPrimary d H
  spin_one : operator.spin = 1
  conservationResidual : (Fin d → ℝ) → H → H
  conservation_law : ∀ x state, conservationResidual x state = 0

/-- Typed witness that a quasi-primary is being used as the stress tensor in
bootstrap unitarity and OPE constraints. -/
structure StressTensorRole (d : ℕ) (H : Type _) [Zero H] where
  operator : QuasiPrimary d H
  scaling_dimension_eq_spacetime_dimension : operator.scaling_dim = d
  spin_two : operator.spin = 2
  divergenceResidual : (Fin d → ℝ) → Fin d → H → H
  conservation_law : ∀ x μ state, divergenceResidual x μ state = 0

/-- Structure for unitarity bounds theory.

    Unitarity of the CFT implies lower bounds on operator dimensions.
    Operators that saturate these bounds correspond to conserved currents
    or free fields. -/
structure UnitarityBoundsTheory where
  /-- Unitarity bound for scalar operators: Δ ≥ (d-2)/2
      This is saturated by free scalar fields -/
  unitarity_bound_scalar : ∀ (d : ℕ) {H : Type _} (φ : QuasiPrimary d H)
    (_h_scalar : φ.spin = 0),
    φ.scaling_dim ≥ (d - 2 : ℝ) / 2
  /-- Unitarity bound for symmetric traceless tensors: Δ ≥ ℓ + (d-2)/2
      This applies to operators in symmetric traceless tensor representations -/
  unitarity_bound_symmetric_traceless : ∀ (d : ℕ) {H : Type _}
    (rep : SymmetricTracelessRole d H),
    rep.operator.scaling_dim ≥ rep.spinRank + (d - 2 : ℝ) / 2
  /-- Conserved currents saturate bound: Δ = d - 1 for spin 1 -/
  conserved_current_saturation : ∀ (d : ℕ) {H : Type _} [Zero H]
    (current : ConservedCurrentRole d H),
    current.operator.scaling_dim = d - 1
  /-- Stress tensor: Δ = d for spin 2 -/
  stress_tensor_saturation : ∀ (d : ℕ) {H : Type _} [Zero H]
    (stress : StressTensorRole d H),
    stress.operator.scaling_dim = d

/- ============= SHORTENING CONDITIONS ============= -/

/-- Expected level of the first null descendant at a unitarity bound:
    level-2 for scalar saturation and level-1 for spin-`ℓ>0` saturation. -/
def expectedNullLevel (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 2 else 1

/-- Structure for shortening conditions theory.

    When an operator's dimension saturates the unitarity bound,
    a descendant becomes null (zero norm). This shortens the conformal multiplet. -/
structure ShorteningConditionsTheory where
  /-- Norm-squared functional on descendants (in a chosen 2-point pairing). -/
  descendantNormSq : ∀ {d : ℕ} {H : Type _}, Descendant d H → ℝ
  /-- Selected first null descendant at the unitarity bound. -/
  selectedNullDescendant : ∀ (d : ℕ) {H : Type _}
    (O : QuasiPrimary d H) (ℓ : ℕ)
    (_h_saturate : O.scaling_dim = ℓ + (d - 2 : ℝ) / 2),
    Descendant d H
  /-- Null descendant at unitarity bound.
      When `Δ = (d-2)/2 + ℓ`, a descendant at the expected first-null level
      has vanishing norm, encoding multiplet shortening. -/
  null_state_at_unitarity_bound : ∀ (d : ℕ) {H : Type _}
    (O : QuasiPrimary d H) (ℓ : ℕ)
    (h_saturate : O.scaling_dim = ℓ + (d - 2 : ℝ) / 2),
    (selectedNullDescendant d O ℓ h_saturate).quasi_primary = O ∧
    (selectedNullDescendant d O ℓ h_saturate).level = expectedNullLevel ℓ ∧
    descendantNormSq (selectedNullDescendant d O ℓ h_saturate) = 0

/-- Long multiplet: Δ > ℓ + (d-2)/2
    Generic case, full descendant tower -/
structure long_multiplet (d : ℕ) {H : Type _} (O : QuasiPrimary d H) (ℓ : ℕ) : Prop where
  dimension_gt_unitarity_bound :
    O.scaling_dim > ℓ + (d - 2 : ℝ) / 2

/-- Short multiplet: Δ = ℓ + (d-2)/2
    Special case with null states, truncated tower -/
structure short_multiplet (d : ℕ) {H : Type _} (O : QuasiPrimary d H) (ℓ : ℕ) : Prop where
  dimension_eq_unitarity_bound :
    O.scaling_dim = ℓ + (d - 2 : ℝ) / 2

/- ============= REFLECTION POSITIVITY ============= -/

/-- Structure for reflection positivity theory.

    In Euclidean signature, unitarity becomes reflection positivity.
    This implies all OPE coefficient-squareds are non-negative and
    all operator dimensions are real and bounded below. -/
structure ReflectionPositivityTheory where
  /-- OPE coefficient map for identical-external data in this positivity package. -/
  opeCoefficient : ∀ {d : ℕ} {H : Type _},
    QuasiPrimary d H → QuasiPrimary d H → ℂ
  /-- Squared OPE coefficient extracted from `opeCoefficient`. -/
  opeCoefficientSquared : ∀ {d : ℕ} {H : Type _},
    QuasiPrimary d H → QuasiPrimary d H → ℝ
  /-- Definition of squared coefficient as a norm square. -/
  ope_coefficient_squared_def : ∀ {d : ℕ} {H : Type _}
    (φ O : QuasiPrimary d H),
    opeCoefficientSquared φ O = Complex.normSq (opeCoefficient φ O)
  /-- OPE coefficients squared are non-negative: C²_{φφO} ≥ 0.
      Fundamental consequence of unitarity in Euclidean signature. -/
  ope_coefficient_squared_positive : ∀ {d : ℕ} {H : Type _}
    (φ O : QuasiPrimary d H),
    0 ≤ opeCoefficientSquared φ O
  /-- In unitary CFT, all operator dimensions are real and bounded below.
      Specifically, Δ ≥ (d-2)/2 for any primary operator. -/
  unitary_cft_real_dimensions : ∀ {d : ℕ} {H : Type _}
    (O : QuasiPrimary d H),
    O.scaling_dim ∈ Set.Ici ((d - 2 : ℝ) / 2)

end PhysicsLogic.QFT.CFT.Bootstrap
