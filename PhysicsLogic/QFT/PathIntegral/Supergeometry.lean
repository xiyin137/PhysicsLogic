-- ModularPhysics/Core/QFT/PathIntegral/Supergeometry.lean
-- Supergeometry foundations for fermionic path integrals
--
-- Fermionic fields require anticommuting (Grassmann) variables:
-- θᵢθⱼ = -θⱼθᵢ, hence θ² = 0. This gives rise to:
-- - Grassmann algebras (algebraic structure of fermionic variables)
-- - Berezin integration (integration over Grassmann variables)
-- - Supermanifolds (geometric structure of mixed bosonic/fermionic spaces)
-- - Berezinian (superdeterminant, replaces Jacobian for fermions)
import PhysicsLogic.Assumptions
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PhysicsLogic.Units

namespace PhysicsLogic.QFT.PathIntegral

/- ============= GRASSMANN ALGEBRA ============= -/

/-- Grassmann algebra: anticommuting variables θᵢθⱼ = -θⱼθᵢ, hence θᵢ² = 0.
    This is the basic algebraic structure for fermionic variables.

    The Grassmann algebra Λ[n] = Λ(V) over an n-dimensional vector space V
    has dimension 2ⁿ, with basis {1, θᵢ, θᵢθⱼ, ...}.

    This record deliberately includes the algebra laws needed by fermionic
    path integrals. Without these laws, "Grassmann algebra" would only be a
    label on a carrier with a product, and sign/nilpotence claims would not
    interact with addition, scalar multiplication, or products. -/
structure GrassmannAlgebra where
  carrier : Type*
  mul : carrier → carrier → carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  zero : carrier
  one : carrier
  smul : ℂ → carrier → carrier
  /-- ℤ/2-grading: 0 = bosonic (even), 1 = fermionic (odd) -/
  grading : carrier → Fin 2
  /-- Addition is associative. -/
  add_assoc : ∀ (a b c : carrier), add (add a b) c = add a (add b c)
  /-- Addition is commutative. -/
  add_comm : ∀ (a b : carrier), add a b = add b a
  /-- Zero is a left additive unit. -/
  zero_add : ∀ (a : carrier), add zero a = a
  /-- Zero is a right additive unit. -/
  add_zero : ∀ (a : carrier), add a zero = a
  /-- Additive inverses exist. -/
  add_left_neg : ∀ (a : carrier), add (neg a) a = zero
  /-- Multiplication is associative. -/
  mul_assoc : ∀ (a b c : carrier), mul (mul a b) c = mul a (mul b c)
  /-- One is a left multiplicative unit. -/
  one_mul : ∀ (a : carrier), mul one a = a
  /-- One is a right multiplicative unit. -/
  mul_one : ∀ (a : carrier), mul a one = a
  /-- Multiplication distributes over addition on the left. -/
  left_distrib : ∀ (a b c : carrier), mul a (add b c) = add (mul a b) (mul a c)
  /-- Multiplication distributes over addition on the right. -/
  right_distrib : ∀ (a b c : carrier), mul (add a b) c = add (mul a c) (mul b c)
  /-- Zero is a left absorbing element for multiplication. -/
  zero_mul : ∀ (a : carrier), mul zero a = zero
  /-- Zero is a right absorbing element for multiplication. -/
  mul_zero : ∀ (a : carrier), mul a zero = zero
  /-- Scalar multiplication by one is trivial. -/
  one_smul : ∀ (a : carrier), smul 1 a = a
  /-- Scalar multiplication by zero gives the additive zero. -/
  zero_smul : ∀ (a : carrier), smul 0 a = zero
  /-- Scalar multiplication of the zero element is zero. -/
  smul_zero : ∀ (z : ℂ), smul z zero = zero
  /-- Scalar multiplication is associative. -/
  smul_assoc : ∀ (z w : ℂ) (a : carrier), smul z (smul w a) = smul (z * w) a
  /-- Scalar multiplication distributes over addition in the algebra. -/
  smul_add : ∀ (z : ℂ) (a b : carrier), smul z (add a b) = add (smul z a) (smul z b)
  /-- Addition of scalars distributes over scalar multiplication. -/
  add_smul : ∀ (z w : ℂ) (a : carrier), smul (z + w) a = add (smul z a) (smul w a)
  /-- Complex scalars commute through the Grassmann product. -/
  smul_mul : ∀ (z : ℂ) (a b : carrier), mul (smul z a) b = smul z (mul a b)
  /-- Complex scalars may equivalently be placed on the right factor. -/
  mul_smul : ∀ (z : ℂ) (a b : carrier), mul a (smul z b) = smul z (mul a b)
  /-- The unit is even. -/
  grading_one : grading one = 0
  /-- The additive zero is even. -/
  grading_zero : grading zero = 0
  /-- Homogeneous addition preserves parity when the two summands have the same parity. -/
  grading_add_homogeneous : ∀ (a b : carrier) (p : Fin 2),
    grading a = p → grading b = p → grading (add a b) = p
  /-- Negation preserves parity. -/
  grading_neg : ∀ (a : carrier), grading (neg a) = grading a
  /-- Multiplication adds parities modulo two. -/
  grading_mul : ∀ (a b : carrier), grading (mul a b) = grading a + grading b
  /-- Anticommutativity: θᵢθⱼ = -θⱼθᵢ for odd elements -/
  anticommute : ∀ (θ₁ θ₂ : carrier),
    grading θ₁ = 1 → grading θ₂ = 1 → mul θ₁ θ₂ = neg (mul θ₂ θ₁)
  /-- Nilpotency: θ² = 0 for fermionic generators -/
  nilpotent : ∀ (θ : carrier), grading θ = 1 → mul θ θ = zero

/- ============= HOMOGENEOUS PARTS OF A GRASSMANN ALGEBRA ============= -/

/-- The even, bosonic part `Λ⁰` of a Grassmann algebra. -/
structure EvenSubalgebra (G : GrassmannAlgebra) where
  val : G.carrier
  parity : G.grading val = 0

/-- The odd, fermionic part `Λ¹` of a Grassmann algebra. -/
structure OddSubalgebra (G : GrassmannAlgebra) where
  val : G.carrier
  parity : G.grading val = 1

namespace EvenSubalgebra

instance {G : GrassmannAlgebra} : CoeOut (EvenSubalgebra G) G.carrier where
  coe e := e.val

@[ext] theorem ext {G : GrassmannAlgebra} {a b : EvenSubalgebra G}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp at h
  subst h
  rfl

/-- The zero element is even. -/
def zero (G : GrassmannAlgebra) : EvenSubalgebra G where
  val := G.zero
  parity := G.grading_zero

/-- The unit element is even. -/
def one (G : GrassmannAlgebra) : EvenSubalgebra G where
  val := G.one
  parity := G.grading_one

/-- Addition in the even subalgebra. -/
def add {G : GrassmannAlgebra} (a b : EvenSubalgebra G) : EvenSubalgebra G where
  val := G.add a.val b.val
  parity := G.grading_add_homogeneous a.val b.val 0 a.parity b.parity

/-- Negation in the even subalgebra. -/
def neg {G : GrassmannAlgebra} (a : EvenSubalgebra G) : EvenSubalgebra G where
  val := G.neg a.val
  parity := (G.grading_neg a.val).trans a.parity

/-- Multiplication in the even subalgebra. -/
def mul {G : GrassmannAlgebra} (a b : EvenSubalgebra G) : EvenSubalgebra G where
  val := G.mul a.val b.val
  parity := by
    rw [G.grading_mul, a.parity, b.parity]
    rfl

theorem mul_closed {G : GrassmannAlgebra} (a b : EvenSubalgebra G) :
    G.grading (G.mul a.val b.val) = 0 :=
  (mul a b).parity

end EvenSubalgebra

namespace OddSubalgebra

instance {G : GrassmannAlgebra} : CoeOut (OddSubalgebra G) G.carrier where
  coe o := o.val

@[ext] theorem ext {G : GrassmannAlgebra} {a b : OddSubalgebra G}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp at h
  subst h
  rfl

/-- Addition in the odd subspace. -/
def add {G : GrassmannAlgebra} (a b : OddSubalgebra G) : OddSubalgebra G where
  val := G.add a.val b.val
  parity := G.grading_add_homogeneous a.val b.val 1 a.parity b.parity

/-- Negation in the odd subspace. -/
def neg {G : GrassmannAlgebra} (a : OddSubalgebra G) : OddSubalgebra G where
  val := G.neg a.val
  parity := (G.grading_neg a.val).trans a.parity

/-- Product of two odd elements lands in the even part. -/
def mulToEven {G : GrassmannAlgebra} (a b : OddSubalgebra G) : EvenSubalgebra G where
  val := G.mul a.val b.val
  parity := by
    rw [G.grading_mul, a.parity, b.parity]
    rfl

theorem odd_mul_even {G : GrassmannAlgebra} (a b : OddSubalgebra G) :
    G.grading (G.mul a.val b.val) = 0 :=
  (mulToEven a b).parity

end OddSubalgebra

/-- Berezin integration: integration over Grassmann variables.
    Key properties (OPPOSITE to ordinary integration!):
    - ∫ dθ = 0  (integral of constant is zero)
    - ∫ θ dθ = 1  (integral of θ is one)
    - Differentiation = Integration for Grassmann variables

    This seemingly bizarre rule is forced by:
    - Translation invariance: ∫ f(θ + η) dθ = ∫ f(θ) dθ
    - Linearity: ∫ (aθ + b) dθ = a·∫ θ dθ + b·∫ dθ
    These two conditions uniquely fix the Berezin rules. -/
structure BerezinIntegral (G : GrassmannAlgebra) where
  integrate : G.carrier → ℂ
  /-- The top Grassmann coefficient selected by the ordered Berezin measure. -/
  topCoefficient : G.carrier → ℂ
  /-- Embedding of ordinary constants into the Grassmann algebra. -/
  constantTerm : ℂ → G.carrier
  /-- The normalized top monomial for this Berezin measure. -/
  normalizedTopMonomial : G.carrier
  /-- Constants are scalar multiples of the algebra unit. -/
  constantTerm_eq_smul_one : ∀ (z : ℂ), constantTerm z = G.smul z G.one
  /-- Berezin integration extracts the top coefficient, not every odd component. -/
  integral_eq_topCoefficient : ∀ (a : G.carrier), integrate a = topCoefficient a
  /-- Integration is additive. -/
  add_linear : ∀ (a b : G.carrier),
    integrate (G.add a b) = integrate a + integrate b
  /-- Integration is complex-linear. -/
  smul_linear : ∀ (z : ℂ) (a : G.carrier),
    integrate (G.smul z a) = z * integrate a
  /-- Integration of zero vanishes -/
  zero_vanishes : integrate G.zero = 0
  /-- Constants have no top Grassmann component. -/
  constant_integral_zero : ∀ (z : ℂ), integrate (constantTerm z) = 0
  /-- The chosen top monomial is normalized to integrate to one. -/
  normalizedTopMonomial_integral : integrate normalizedTopMonomial = 1

/-- Appendix-B fermionic path-integral data:
Grassmann/Berezin integration with thermal anti-periodic boundary conditions
and second-class-constraint handling via Dirac brackets. -/
structure GrassmannPathIntegralData where
  grassmannAlgebra : GrassmannAlgebra
  berezinIntegral : BerezinIntegral grassmannAlgebra
  thermalPeriod : InverseTemperatureScale
  /-- The Euclidean thermal circle has positive circumference. -/
  thermalPeriodPositive : thermalPeriod > 0
  /-- Fermionic histories/sections on the thermal circle. -/
  FermionicHistory : Type
  /-- Translation by the Euclidean thermal period. -/
  thermalTranslate : FermionicHistory → FermionicHistory
  /-- Fermion sign flip ψ ↦ -ψ in the relevant history space. -/
  fermionSignFlip : FermionicHistory → FermionicHistory
  /-- The fermion sign flip is an involution. -/
  fermionSignFlip_involutive : ∀ ψ, fermionSignFlip (fermionSignFlip ψ) = ψ
  /-- Fermions are anti-periodic on the thermal circle: ψ(τ + β) = -ψ(τ). -/
  antiPeriodicBoundaryConditions : ∀ ψ, thermalTranslate ψ = fermionSignFlip ψ
  /-- Constraint labels for Hamiltonian/symplectic reduction. -/
  Constraint : Type
  /-- Second-class constraints as typed data, not an arbitrary predicate. -/
  SecondClassConstraint : Type
  /-- Inclusion of second-class constraints into the ambient constraint labels. -/
  secondClassLabel : SecondClassConstraint → Constraint
  /-- The inclusion remembers which ambient constraint each second-class datum is. -/
  secondClassLabel_injective : Function.Injective secondClassLabel
  /-- Dirac bracket restricted to the constraint sector. -/
  diracBracket : Constraint → Constraint → ℂ
  /-- Dirac brackets are antisymmetric on constraints. -/
  diracBracket_antisymmetric : ∀ c₁ c₂, diracBracket c₁ c₂ = -diracBracket c₂ c₁
  /-- Selected Dirac partner witnessing the nondegenerate constraint pairing. -/
  diracPartner : SecondClassConstraint → SecondClassConstraint
  /-- Nondegeneracy condition expressing that the second-class constraint matrix
      can be used to eliminate second-class constraints. -/
  diracBracket_pairing_nonzero :
    ∀ c, diracBracket (secondClassLabel c) (secondClassLabel (diracPartner c)) ≠ 0

/- ============= SUPER VECTOR SPACES AND SUPERMANIFOLDS ============= -/

/-- Super vector space: ℤ/2-graded vector space V = V₀ ⊕ V₁.
    V₀ is the even (bosonic) part, V₁ is the odd (fermionic) part.
    This simpler structure suffices for ordinary QFT with fermions. -/
structure SuperVectorSpace where
  /-- The underlying carrier type -/
  carrier : Type*
  /-- Addition on the carrier -/
  add : carrier → carrier → carrier
  /-- ℤ/2-grading -/
  grading : carrier → Fin 2
  /-- Even (bosonic) subspace -/
  EvenSubspace : Type*
  /-- Odd (fermionic) subspace -/
  OddSubspace : Type*

/-- Locally ringed space (sheaf-theoretic foundation for supermanifolds).
    A supermanifold is NOT an ordinary set with extra structure —
    it is a ringed space whose structure sheaf has nilpotent elements. -/
structure LocallyRingedSpace where
  /-- Underlying topological space -/
  space : Type*
  /-- Structure sheaf of functions -/
  structure_sheaf : Type*
  /-- Stalk at each point is a local ring -/
  local_rings : space → Type*

/-- Supermanifold of dimension m|n (m bosonic, n fermionic).
    This is a locally ringed space locally isomorphic to ℝ^m × Λⁿ,
    where Λⁿ is the Grassmann algebra on n generators.

    Supermanifolds are essential for:
    - 2d supergravity (super Riemann surfaces)
    - BRST-BV formalism (antifields)
    - Superstring theory -/
structure Supermanifold (m n : ℕ) extends LocallyRingedSpace where
  bosonic_dim : ℕ := m
  fermionic_dim : ℕ := n
  /-- Local model: ℝ^m with Grassmann-valued functions -/
  LocalModel : Type*

/- ============= BEREZINIAN (SUPERDETERMINANT) ============= -/

/-- A supermatrix over a Grassmann algebra with `m` even and `n` odd
coordinates.  The block parities are part of the type:
`A,D : Λ⁰`, `B,C : Λ¹`. -/
structure Supermatrix (G : GrassmannAlgebra) (m n : ℕ) where
  evenEvenBlock : Matrix (Fin m) (Fin m) (EvenSubalgebra G)
  evenOddBlock : Matrix (Fin m) (Fin n) (OddSubalgebra G)
  oddEvenBlock : Matrix (Fin n) (Fin m) (OddSubalgebra G)
  oddOddBlock : Matrix (Fin n) (Fin n) (EvenSubalgebra G)

/-- Algebraic operations needed to state the Berezinian formula without making
PhysicsLogic depend on a full supercommutative-algebra development.  The
definitions live here with the right types; deep determinant and Schur-complement
theorems can be imported later from the dedicated mathematics repos. -/
structure BerezinianFormulaOps (G : GrassmannAlgebra) where
  evenMul : EvenSubalgebra G → EvenSubalgebra G → EvenSubalgebra G
  evenInv : EvenSubalgebra G → EvenSubalgebra G
  evenOne : EvenSubalgebra G
  identityMatrix : (k : ℕ) → Matrix (Fin k) (Fin k) (EvenSubalgebra G)
  evenMatrixMul : {a b c : ℕ} →
    Matrix (Fin a) (Fin b) (EvenSubalgebra G) →
    Matrix (Fin b) (Fin c) (EvenSubalgebra G) →
    Matrix (Fin a) (Fin c) (EvenSubalgebra G)
  supermatrixMul : {m n : ℕ} → Supermatrix G m n → Supermatrix G m n → Supermatrix G m n
  schurComplementD : {m n : ℕ} →
    Supermatrix G m n → Matrix (Fin n) (Fin n) (EvenSubalgebra G) →
      Matrix (Fin m) (Fin m) (EvenSubalgebra G)
  determinant : {k : ℕ} → Matrix (Fin k) (Fin k) (EvenSubalgebra G) → EvenSubalgebra G
  evenMul_one_left : ∀ a, evenMul evenOne a = a
  evenMul_one_right : ∀ a, evenMul a evenOne = a

/-- Data proving that the odd-odd block `D` of a supermatrix has a two-sided
inverse in the even subalgebra. -/
structure BlockDInverse {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M : Supermatrix G m n) where
  inverse : Matrix (Fin n) (Fin n) (EvenSubalgebra G)
  left_inverse :
    ops.evenMatrixMul M.oddOddBlock inverse = ops.identityMatrix n
  right_inverse :
    ops.evenMatrixMul inverse M.oddOddBlock = ops.identityMatrix n

/-- Data form of block-`D` invertibility, for interfaces that only need
existence.  Computations use the bundled `BlockDInverse` witness. -/
structure Supermatrix.BlockDInvertibleWitness {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M : Supermatrix G m n) where
  witness : BlockDInverse ops M

/-- Derived predicate view: the odd-odd block has a displayed two-sided inverse. -/
abbrev Supermatrix.isBlockDInvertible {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M : Supermatrix G m n) :=
  Nonempty (Supermatrix.BlockDInvertibleWitness ops M)

/-- The proper Berezinian value of a block-`D`-invertible supermatrix:
`Ber(M) = det(A - B D⁻¹ C) * det(D)⁻¹`.

The result lives in `Λ⁰`, the even subalgebra of the Grassmann algebra.  A
separate projection/augmentation is required before this can be used as a
complex scalar weight in an ordinary complex-valued path-integral measure. -/
noncomputable def Berezinian {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M : Supermatrix G m n)
    (hD : BlockDInverse ops M) : EvenSubalgebra G :=
  ops.evenMul
    (ops.determinant (ops.schurComplementD M hD.inverse))
    (ops.evenInv (ops.determinant M.oddOddBlock))

/-- The Schur-complement formula is the definition of the PhysicsLogic
Berezinian interface.  The nontrivial mathematics is proving that this formula
has the usual invariance and multiplicativity properties. -/
theorem berezinian_formula {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M : Supermatrix G m n)
    (hD : BlockDInverse ops M) :
    Berezinian ops M hD =
      ops.evenMul
        (ops.determinant (ops.schurComplementD M hD.inverse))
        (ops.evenInv (ops.determinant M.oddOddBlock)) :=
  rfl

/-- Multiplicativity statement for the proper Berezinian.  This is a
mathematical theorem about the superdeterminant, not a definitional unwrapping
of complex numbers. -/
structure BerezinianMultiplicativityStatement {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M N : Supermatrix G m n)
    (hM : BlockDInverse ops M) (hN : BlockDInverse ops N)
    (hMN : BlockDInverse ops (ops.supermatrixMul M N)) : Prop where
  /-- Displayed multiplicativity law for the `Λ⁰`-valued Berezinian. -/
  multiplicative :
    Berezinian ops (ops.supermatrixMul M N) hMN =
      ops.evenMul (Berezinian ops M hM) (Berezinian ops N hN)

/-- Assumption-discharge interface for Berezinian multiplicativity.  The
statement is now against the proper `Λ⁰`-valued supermatrix definition; the
proof may be imported later from a dedicated supergeometry formalization. -/
def berezinian_multiplicative_via_math_support
    {G : GrassmannAlgebra} {m n : ℕ}
    (ops : BerezinianFormulaOps G) (M N : Supermatrix G m n)
    (hM : BlockDInverse ops M) (hN : BlockDInverse ops N)
    (hMN : BlockDInverse ops (ops.supermatrixMul M N))
    (h_math : MathSupportAssumption
      AssumptionId.pathIntegralBerezinianMultiplicativity
      (BerezinianMultiplicativityStatement ops M N hM hN hMN)) :
    BerezinianMultiplicativityStatement ops M N hM hN hMN :=
  h_math.proof

/-- Purely bosonic determinant special case.  This is the old complex-valued
behavior, now explicitly named as the bosonic limit rather than the Berezinian
itself. -/
noncomputable def BerezinianBosonic {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  Matrix.det A

/-- Purely fermionic determinant special case: the Berezinian weight is the
inverse ordinary determinant. -/
noncomputable def BerezinianFermionicBosonicProjection {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (Matrix.det D)⁻¹

/-- A projection/augmentation from the even Grassmann subalgebra to complex
numbers.  Complex-valued formal path-integral measures must name this map
explicitly instead of silently treating a `Λ⁰`-valued Berezinian as a scalar. -/
structure BerezinianWeightProjection (G : GrassmannAlgebra)
    (ops : BerezinianFormulaOps G) where
  toComplex : EvenSubalgebra G → ℂ
  toComplex_one : toComplex ops.evenOne = 1
  toComplex_mul : ∀ a b,
    toComplex (ops.evenMul a b) = toComplex a * toComplex b
  toComplex_inv : ∀ a,
    toComplex (ops.evenInv a) = (toComplex a)⁻¹

end PhysicsLogic.QFT.PathIntegral
