import PhysicsLogic.SpaceTime.Basic
import PhysicsLogic.Quantum
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

namespace PhysicsLogic.QFT.Wightman

open SpaceTime Quantum
open scoped SchwartzMap Nat NNReal ContDiff

/-- Schwartz space test function on d-dimensional Minkowski spacetime.

The library treats fields as operator-valued distributions, so a smearing
profile is not merely a pointwise function.  The analytic content is supplied
by Mathlib's `SchwartzMap`; the additional `support` field is a physics-facing
locality proxy whose only role is to bound the nonzero locus used in
microcausality statements. -/
structure SchwartzFunction (d : ℕ) where
  /-- Underlying Mathlib Schwartz profile on spacetime points. -/
  profile : SchwartzMap (Fin d → ℝ) ℂ
  /-- Region used as the support proxy for locality and smearing statements. -/
  support : Set (Fin d → ℝ)
  /-- The support proxy contains every point where the profile is nonzero. -/
  support_contains_nonzero : ∀ x : Fin d → ℝ, profile x ≠ 0 → x ∈ support

namespace SchwartzFunction

/-- Evaluate the underlying Mathlib Schwartz profile. -/
noncomputable def eval {d : ℕ} (f : SchwartzFunction d) : (Fin d → ℝ) → ℂ :=
  f.profile

@[simp] theorem eval_eq_profile {d : ℕ} (f : SchwartzFunction d) (x : Fin d → ℝ) :
    f.eval x = f.profile x :=
  rfl

/-- Smoothness is inherited from Mathlib's Schwartz-space structure. -/
theorem smooth {d : ℕ} (f : SchwartzFunction d) : ContDiff ℝ ∞ f.eval := by
  simpa [eval] using (SchwartzMap.smooth f.profile ⊤)

/-- Rapid decay of all iterated Frechet derivatives is inherited from Mathlib. -/
theorem rapidly_decreasing {d : ℕ} (f : SchwartzFunction d) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin d → ℝ,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f.eval x‖ ≤ C := by
  simpa [eval] using (SchwartzMap.decay f.profile k n)

end SchwartzFunction

/-- Algebraic interface for Schwartz test functions.  Operations must preserve
the Mathlib Schwartz profile, not merely its pointwise values. -/
structure SchwartzFunctionTheory (d : ℕ) where
  /-- Zero test function. -/
  zero : SchwartzFunction d
  /-- Addition of test functions. -/
  add : SchwartzFunction d → SchwartzFunction d → SchwartzFunction d
  /-- Scalar multiplication of test functions. -/
  smul : ℂ → SchwartzFunction d → SchwartzFunction d
  /-- Complex conjugation of test functions. -/
  conj : SchwartzFunction d → SchwartzFunction d
  /-- Zero has the Mathlib zero Schwartz profile. -/
  zero_profile : zero.profile = 0
  /-- Addition is Mathlib addition on the Schwartz profile. -/
  add_profile : ∀ f g, (add f g).profile = f.profile + g.profile
  /-- Pointwise behavior of addition. -/
  add_eval : ∀ f g x, (add f g).eval x = f.eval x + g.eval x
  /-- Pointwise behavior of scalar multiplication. -/
  smul_eval : ∀ c f x, (smul c f).eval x = c * f.eval x
  /-- Pointwise behavior of conjugation. -/
  conj_eval : ∀ f x, (conj f).eval x = starRingEnd ℂ (f.eval x)
  /-- Zero has zero pointwise profile. -/
  zero_eval : ∀ x, zero.eval x = 0
  /-- Addition is associative as an operation on test functions. -/
  add_assoc : ∀ f g h, add (add f g) h = add f (add g h)
  /-- Addition is commutative as an operation on test functions. -/
  add_comm : ∀ f g, add f g = add g f
  /-- Zero is a left unit for addition. -/
  zero_add : ∀ f, add zero f = f
  /-- Zero is a right unit for addition. -/
  add_zero : ∀ f, add f zero = f
  /-- Scalar multiplication has the expected associativity. -/
  smul_assoc : ∀ (c₁ c₂ : ℂ) (f : SchwartzFunction d),
    smul c₁ (smul c₂ f) = smul (c₁ * c₂) f
  /-- Scalar `1` acts trivially. -/
  one_smul : ∀ f, smul 1 f = f
  /-- Scalar multiplication distributes over addition. -/
  smul_add : ∀ (c : ℂ) (f g : SchwartzFunction d),
    smul c (add f g) = add (smul c f) (smul c g)
  /-- Addition of scalars distributes over a test function. -/
  add_smul : ∀ (c₁ c₂ : ℂ) (f : SchwartzFunction d),
    smul (c₁ + c₂) f = add (smul c₁ f) (smul c₂ f)
  /-- Complex conjugation is involutive. -/
  conj_conj : ∀ f, conj (conj f) = f
  /-- Complex conjugation distributes over addition. -/
  conj_add : ∀ f g, conj (add f g) = add (conj f) (conj g)

/-- Smeared quantum field operator φ(f) = ∫ d^d x f(x) φ(x).
    The integral is over Minkowski spacetime with measure d^d x.
    This is generally an UNBOUNDED operator, defined on a dense invariant domain D ⊂ H.
    Smearing against a Schwartz function ensures the operator is well-defined on D,
    but does not make it bounded in general. -/
structure SmearedFieldOperator (H : Type _) [QuantumStateSpace H] (d : ℕ) where
  /-- Dense/invariant domain where this (generally unbounded) operator is defined. -/
  domain : Set H
  /-- Domain is nonempty. -/
  domain_nonempty : domain.Nonempty
  /-- The operator domain is dense in the Hilbert/state topology. -/
  domain_dense : closure domain = Set.univ
  /-- The chosen domain is a complex-linear subspace for the algebraic operations
      used in Wightman-field products. -/
  domain_smul_add :
    ∀ (a : ℂ) (ψ χ : H), ψ ∈ domain -> χ ∈ domain -> a • ψ + χ ∈ domain
  /-- Underlying action on Hilbert-space states. -/
  apply : H → H
  /-- The operator preserves its chosen domain. -/
  preserves_domain : ∀ ψ : H, ψ ∈ domain → apply ψ ∈ domain
  /-- Linearity on the chosen domain model. -/
  linear_on_domain :
    ∀ (a : ℂ) (ψ χ : H) (_hψ : ψ ∈ domain) (_hχ : χ ∈ domain),
      apply (a • ψ + χ) = a • apply ψ + apply χ
  /-- Algebraic total extension is linear. This field is retained for modules
      that work with a total representative, while domain-sensitive arguments
      should use `linear_on_domain`. -/
  linear : ∀ (a : ℂ) (ψ χ : H), apply (a • ψ + χ) = a • apply ψ + apply χ

/-- Formal notation: φ(x) as operator-valued distribution.
    This is NOT a function but a distribution — only makes sense when integrated
    against test functions. W_n(x₁,...,xₙ) = ⟨0|φ(x₁)...φ(xₙ)|0⟩ are tempered distributions. -/
structure FieldDistribution (H : Type _) [QuantumStateSpace H] (d : ℕ) where
  /-- Distribution evaluation on test functions gives the associated smeared operator. -/
  toSmeared : SchwartzFunction d → SmearedFieldOperator H d

/-- Structure for quantum field-operator operations.  The smearing input lives
in `FieldDistribution.toSmeared`; a smeared operator no longer stores the test
function that produced it. -/
structure FieldOperatorOps (H : Type _) [QuantumStateSpace H] (d : ℕ) where
  /-- Test-function algebra, including complex conjugation of smearings. -/
  testOps : SchwartzFunctionTheory d
  /-- Hermitian adjoint of an operator-valued distribution. -/
  fieldAdjoint : FieldDistribution H d → FieldDistribution H d
  /-- Adjoint of a smeared field:
      `(φ(f))† = φ†(conj f)`.  The conjugation of the test function is essential;
      otherwise the interface confuses the distribution adjoint with pointwise
      Hermitian conjugation of an already-smeared operator. -/
  adjoint_smearing : ∀ (phi : FieldDistribution H d) (f : SchwartzFunction d) (ψ χ : H),
    innerProduct ψ ((phi.toSmeared f).apply χ) =
      innerProduct (((fieldAdjoint phi).toSmeared (testOps.conj f)).apply ψ) χ

/-- Structure relating distributions to smeared operators -/
structure DistributionToSmearedOps (H : Type _) [QuantumStateSpace H] (d : ℕ) where
  /-- The smeared field φ(f) corresponds to integrating the distribution φ(x) against f(x) -/
  distribution_to_smeared :
    FieldDistribution H d → SchwartzFunction d → SmearedFieldOperator H d

/-- Structure for vacuum state -/
structure VacuumTheory (H : Type _) [QuantumStateSpace H] where
  /-- Vacuum state |0⟩ -/
  vacuum : H
  /-- Vacuum is normalized: ⟨0|0⟩ = 1 -/
  vacuum_normalized : ‖vacuum‖ = 1

/-- A field is Hermitian (real scalar) if φ† = φ.
    This is a PROPERTY that some fields satisfy, not all fields.
    Complex scalar fields, spinor fields, etc. are NOT Hermitian. -/
structure IsHermitianField {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (ops : FieldOperatorOps H d)
    (phi : FieldDistribution H d) : Prop where
  field_adjoint_eq : ops.fieldAdjoint phi = phi

/-- Reality condition: for a Hermitian field, φ† = φ.
    NOTE: This is only for fields that ARE Hermitian (real scalar fields).
    Do not use this for complex scalars, spinors, gauge fields, etc. -/
theorem reality_condition {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (ops : FieldOperatorOps H d)
    (phi : FieldDistribution H d)
    (h_hermitian : IsHermitianField ops phi) :
    ops.fieldAdjoint phi = phi :=
  h_hermitian.field_adjoint_eq

end PhysicsLogic.QFT.Wightman
