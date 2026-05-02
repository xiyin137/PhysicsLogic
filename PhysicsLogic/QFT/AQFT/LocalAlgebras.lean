-- ModularPhysics/Core/QFT/AQFT/LocalAlgebras.lean
-- Local algebras of observables for Algebraic QFT (Haag-Kastler framework)
--
-- In AQFT, the fundamental data is a "net" of C*-algebras: each bounded
-- open region O of spacetime is assigned a C*-algebra A(O) of observables
-- localized in that region. This file defines the algebraic data.
-- The physical axioms (locality, covariance, etc.) are in Axioms.lean.
import PhysicsLogic.SpaceTime.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.CStarAlgebra.Classes

namespace PhysicsLogic.QFT.AQFT

open SpaceTime

/-- A point in d-dimensional spacetime -/
abbrev SpaceTimePointD (d : ℕ) := Fin d → ℝ

/-- A net of local C*-algebras indexed by spacetime regions.

    In AQFT, each bounded open region O of spacetime is assigned a
    C*-algebra A(O) of observables localized in that region.

    The local algebras are not reaxiomatized here: each fiber is required to
    carry Mathlib's `CStarAlgebra` instance. Isotony maps are unital
    `StarAlgHom`s, so preservation of multiplication, addition, complex
    scalars, adjoints, and units comes from Mathlib rather than from a parallel
    list of hand-written law fields.

    This structure encodes the *algebraic* data. The physical axioms
    (locality, covariance, spectrum condition) are in HaagKastlerQFT. -/
structure AlgebraNet (d : ℕ) where
  /-- Type of algebra elements for each region -/
  Algebra : Set (SpaceTimePointD d) → Type*
  /-- Each local algebra is a unital complex C*-algebra. -/
  [cstarAlgebra : (O : Set (SpaceTimePointD d)) → CStarAlgebra (Algebra O)]
  /-- Inclusion for nested regions: O₁ ⊆ O₂ → A(O₁) → A(O₂)

      This is the isotony data: observables in a smaller region
      are also observables in any larger region containing it.
      Since the map is a `StarAlgHom`, it is a unital complex *-homomorphism. -/
  inclusion : ∀ {O₁ O₂ : Set (SpaceTimePointD d)}, O₁ ⊆ O₂ → Algebra O₁ →⋆ₐ[ℂ] Algebra O₂
  /-- Inclusion maps are functorial under nested regions. -/
  inclusion_trans : ∀ {O₁ O₂ O₃ : Set (SpaceTimePointD d)}
    (h₁₂ : O₁ ⊆ O₂) (h₂₃ : O₂ ⊆ O₃) (A : Algebra O₁),
    inclusion h₂₃ (inclusion h₁₂ A) = inclusion (h₁₂.trans h₂₃) A

variable {d : ℕ}

/-- Mathlib C*-algebra structure carried by each local algebra. -/
instance AlgebraNet.instCStarAlgebra (net : AlgebraNet d)
    (O : Set (SpaceTimePointD d)) : CStarAlgebra (net.Algebra O) :=
  net.cstarAlgebra O

/-- Algebra multiplication, retained as AQFT-facing dot notation. -/
def AlgebraNet.mul (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A B : net.Algebra O) : net.Algebra O :=
  A * B

/-- Algebra addition, retained as AQFT-facing dot notation. -/
def AlgebraNet.add (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A B : net.Algebra O) : net.Algebra O :=
  A + B

/-- Additive zero in a local algebra. -/
def AlgebraNet.zero (net : AlgebraNet d) {O : Set (SpaceTimePointD d)} :
    net.Algebra O :=
  0

/-- Complex scalar multiplication in a local algebra. -/
def AlgebraNet.smul (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (z : ℂ) (A : net.Algebra O) : net.Algebra O :=
  z • A

/-- Adjoint (Hermitian conjugate): A†. -/
def AlgebraNet.adjoint (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A : net.Algebra O) : net.Algebra O :=
  star A

/-- Unit element in a local algebra. -/
def AlgebraNet.one (net : AlgebraNet d) {O : Set (SpaceTimePointD d)} :
    net.Algebra O :=
  1

/-- C*-norm of a local observable. -/
def AlgebraNet.norm (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A : net.Algebra O) : ℝ :=
  ‖A‖

/-- Self-adjoint element: A† = A. These correspond to physical observables. -/
structure AlgebraNet.IsSelfAdjoint (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A : net.Algebra O) : Prop where
  star_eq_self : star A = A

/-- Commutator [A, B] = AB - BA in a local algebra -/
def AlgebraNet.commutator (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A B : net.Algebra O) : net.Algebra O :=
  A * B - B * A

/-- Two elements commute: [A, B] = 0 -/
structure AlgebraNet.Commute (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A B : net.Algebra O) : Prop where
  mul_eq_mul : A * B = B * A

/-- Inclusion maps preserve multiplication because they are `StarAlgHom`s. -/
@[simp] theorem AlgebraNet.inclusion_mul (net : AlgebraNet d)
    {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂)
    (A B : net.Algebra O₁) :
    net.inclusion h (net.mul A B) =
      net.mul (net.inclusion h A) (net.inclusion h B) := by
  simp [AlgebraNet.mul]

/-- Inclusion maps preserve addition because they are `StarAlgHom`s. -/
@[simp] theorem AlgebraNet.inclusion_add (net : AlgebraNet d)
    {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂)
    (A B : net.Algebra O₁) :
    net.inclusion h (net.add A B) =
      net.add (net.inclusion h A) (net.inclusion h B) := by
  simp [AlgebraNet.add]

/-- Inclusion maps preserve complex scalar multiplication because they are algebra homomorphisms. -/
@[simp] theorem AlgebraNet.inclusion_smul (net : AlgebraNet d)
    {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂)
    (z : ℂ) (A : net.Algebra O₁) :
    net.inclusion h (net.smul z A) =
      net.smul z (net.inclusion h A) := by
  simp [AlgebraNet.smul]

/-- Inclusion maps preserve adjoints because they are `StarAlgHom`s. -/
@[simp] theorem AlgebraNet.inclusion_adjoint (net : AlgebraNet d)
    {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂)
    (A : net.Algebra O₁) :
    net.inclusion h (net.adjoint A) =
      net.adjoint (net.inclusion h A) := by
  exact map_star (net.inclusion h) A

/-- Inclusion maps preserve the unit because they are unital homomorphisms. -/
@[simp] theorem AlgebraNet.inclusion_one (net : AlgebraNet d)
    {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂) :
    net.inclusion h (net.one : net.Algebra O₁) = (net.one : net.Algebra O₂) := by
  simp [AlgebraNet.one]

/-- The C*-identity is inherited from Mathlib's `CStarAlgebra` instance. -/
theorem AlgebraNet.norm_cstar (net : AlgebraNet d) {O : Set (SpaceTimePointD d)}
    (A : net.Algebra O) :
    net.norm (net.mul (net.adjoint A) A) = (net.norm A) ^ 2 := by
  simp [AlgebraNet.norm, AlgebraNet.mul, AlgebraNet.adjoint,
    pow_two, CStarRing.norm_star_mul_self]

end PhysicsLogic.QFT.AQFT
