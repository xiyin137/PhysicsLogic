-- ModularPhysics/Core/QFT/AQFT/LocalAlgebras.lean
-- Local algebras of observables for Algebraic QFT (Haag-Kastler framework)
--
-- In AQFT, the fundamental data is a "net" of C*-algebras: each bounded
-- open region O of spacetime is assigned a C*-algebra A(O) of observables
-- localized in that region. This file defines the algebraic data.
-- The physical axioms (locality, covariance, etc.) are in Axioms.lean.
import PhysicsLogic.SpaceTime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.AQFT

open SpaceTime

/-- A point in d-dimensional spacetime -/
abbrev SpaceTimePointD (d : ℕ) := Fin d → ℝ

/-- A net of local C*-algebras indexed by spacetime regions.

    In AQFT, each bounded open region O of spacetime is assigned a
    C*-algebra A(O) of observables localized in that region.

    Key assumptions bundled here:
    - Each A(O) is a unital C*-algebra (mul, add, smul, adjoint, one, norm)
    - There are inclusion maps A(O₁) → A(O₂) when O₁ ⊆ O₂
    - The C*-identity ‖A†A‖ = ‖A‖² holds

    This structure encodes the *algebraic* data. The physical axioms
    (locality, covariance, spectrum condition) are in HaagKastlerQFT. -/
structure AlgebraNet (d : ℕ) where
  /-- Type of algebra elements for each region -/
  Algebra : Set (SpaceTimePointD d) → Type*
  /-- Algebra multiplication: A · B -/
  mul : ∀ {O}, Algebra O → Algebra O → Algebra O
  /-- Algebra addition: A + B -/
  add : ∀ {O}, Algebra O → Algebra O → Algebra O
  /-- Additive zero: 0 ∈ A(O) -/
  zero : ∀ {O}, Algebra O
  /-- Scalar multiplication: λ · A for λ ∈ ℂ -/
  smul : ∀ {O}, ℂ → Algebra O → Algebra O
  /-- Adjoint (Hermitian conjugate): A† -/
  adjoint : ∀ {O}, Algebra O → Algebra O
  /-- Unit element: 1 ∈ A(O) -/
  one : ∀ {O}, Algebra O
  /-- C*-norm: ‖A‖ -/
  norm : ∀ {O}, Algebra O → ℝ
  /-- Inclusion for nested regions: O₁ ⊆ O₂ → A(O₁) → A(O₂)

      This is the isotony data: observables in a smaller region
      are also observables in any larger region containing it.
      Together with the isotony axiom (in Axioms.lean), this makes
      the assignment O ↦ A(O) into a functor. -/
  inclusion : ∀ {O₁ O₂ : Set (SpaceTimePointD d)}, O₁ ⊆ O₂ → Algebra O₁ → Algebra O₂
  -- C*-algebra axioms:
  /-- Addition is associative -/
  add_assoc : ∀ {O} (A B C : Algebra O), add (add A B) C = add A (add B C)
  /-- Addition is commutative -/
  add_comm : ∀ {O} (A B : Algebra O), add A B = add B A
  /-- Zero is left additive identity -/
  zero_add : ∀ {O} (A : Algebra O), add zero A = A
  /-- Zero is right additive identity -/
  add_zero : ∀ {O} (A : Algebra O), add A zero = A
  /-- Scalar multiplication by `-1` gives additive inverse -/
  add_left_neg : ∀ {O} (A : Algebra O), add (smul (-1) A) A = zero
  /-- Unit scalar acts trivially -/
  one_smul : ∀ {O} (A : Algebra O), smul 1 A = A
  /-- Zero scalar gives additive zero -/
  zero_smul : ∀ {O} (A : Algebra O), smul 0 A = zero
  /-- Scalar multiplication of zero gives zero -/
  smul_zero : ∀ {O : Set (SpaceTimePointD d)} (z : ℂ), smul z (zero : Algebra O) = zero
  /-- Scalar multiplication is associative -/
  smul_assoc : ∀ {O} (z w : ℂ) (A : Algebra O), smul z (smul w A) = smul (z * w) A
  /-- Scalar multiplication distributes over addition -/
  smul_add : ∀ {O} (z : ℂ) (A B : Algebra O), smul z (add A B) = add (smul z A) (smul z B)
  /-- Scalar addition distributes over scalar multiplication -/
  add_smul : ∀ {O} (z w : ℂ) (A : Algebra O), smul (z + w) A = add (smul z A) (smul w A)
  /-- Multiplication is associative -/
  mul_assoc : ∀ {O} (A B C : Algebra O), mul (mul A B) C = mul A (mul B C)
  /-- Multiplication distributes over addition on the left -/
  left_distrib : ∀ {O} (A B C : Algebra O), mul A (add B C) = add (mul A B) (mul A C)
  /-- Multiplication distributes over addition on the right -/
  right_distrib : ∀ {O} (A B C : Algebra O), mul (add A B) C = add (mul A C) (mul B C)
  /-- Complex scalars commute through multiplication on the left factor -/
  smul_mul : ∀ {O} (z : ℂ) (A B : Algebra O), mul (smul z A) B = smul z (mul A B)
  /-- Complex scalars commute through multiplication on the right factor -/
  mul_smul : ∀ {O} (z : ℂ) (A B : Algebra O), mul A (smul z B) = smul z (mul A B)
  /-- Unit is left identity -/
  one_mul : ∀ {O} (A : Algebra O), mul one A = A
  /-- Unit is right identity -/
  mul_one : ∀ {O} (A : Algebra O), mul A one = A
  /-- Adjoint is involutive: (A†)† = A -/
  adjoint_involutive : ∀ {O} (A : Algebra O), adjoint (adjoint A) = A
  /-- Adjoint distributes over addition -/
  adjoint_add : ∀ {O} (A B : Algebra O), adjoint (add A B) = add (adjoint A) (adjoint B)
  /-- Adjoint is conjugate-linear over complex scalars -/
  adjoint_smul : ∀ {O} (z : ℂ) (A : Algebra O),
    adjoint (smul z A) = smul ((starRingEnd ℂ) z) (adjoint A)
  /-- Adjoint reverses multiplication: (AB)† = B†A† -/
  adjoint_mul : ∀ {O} (A B : Algebra O), adjoint (mul A B) = mul (adjoint B) (adjoint A)
  /-- Inclusion maps preserve multiplication -/
  inclusion_mul : ∀ {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂) (A B : Algebra O₁),
    inclusion h (mul A B) = mul (inclusion h A) (inclusion h B)
  /-- Inclusion maps preserve addition -/
  inclusion_add : ∀ {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂) (A B : Algebra O₁),
    inclusion h (add A B) = add (inclusion h A) (inclusion h B)
  /-- Inclusion maps preserve scalars -/
  inclusion_smul : ∀ {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂) (z : ℂ) (A : Algebra O₁),
    inclusion h (smul z A) = smul z (inclusion h A)
  /-- Inclusion maps preserve the adjoint -/
  inclusion_adjoint : ∀ {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂) (A : Algebra O₁),
    inclusion h (adjoint A) = adjoint (inclusion h A)
  /-- Inclusion maps preserve the unit -/
  inclusion_one : ∀ {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂),
    inclusion h (one : Algebra O₁) = (one : Algebra O₂)
  /-- Inclusion maps are functorial under nested regions. -/
  inclusion_trans : ∀ {O₁ O₂ O₃ : Set (SpaceTimePointD d)}
    (h₁₂ : O₁ ⊆ O₂) (h₂₃ : O₂ ⊆ O₃) (A : Algebra O₁),
    inclusion h₂₃ (inclusion h₁₂ A) = inclusion (fun _ hx => h₂₃ (h₁₂ hx)) A
  /-- Norm is non-negative -/
  norm_nonneg : ∀ {O} (A : Algebra O), norm A ≥ 0
  /-- C*-identity: ‖A†A‖ = ‖A‖² -/
  norm_cstar : ∀ {O} (A : Algebra O), norm (mul (adjoint A) A) = (norm A) ^ 2

variable {d : ℕ}

/-- Self-adjoint element: A† = A. These correspond to physical observables. -/
def AlgebraNet.IsSelfAdjoint (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A : net.Algebra O) : Prop :=
  net.adjoint A = A

/-- Commutator [A, B] = AB - BA in a local algebra -/
def AlgebraNet.commutator (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A B : net.Algebra O) : net.Algebra O :=
  net.add (net.mul A B) (net.smul (-1) (net.mul B A))

/-- Two elements commute: [A, B] = 0 -/
def AlgebraNet.Commute (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A B : net.Algebra O) : Prop :=
  net.mul A B = net.mul B A

end PhysicsLogic.QFT.AQFT
