import PhysicsLogic.QFT.Euclidean.SchwingerFunctions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PhysicsLogic.QFT.Euclidean

open PhysicsLogic.QFT.Euclidean Real

/-- Time reflection θ: reflects the time coordinate (first coordinate).
    θ(x₀, x) = (-x₀, x) for x = (x₁, ..., x_{d-1}) -/
def timeReflection {d : ℕ} [NeZero d] (x : EuclideanPoint d) : EuclideanPoint d :=
  fun μ => if μ = 0 then -x μ else x μ

/-- OS Axiom E3: Symmetry (permutation invariance for bosonic fields).
    NOTE: This is already built into the QFT structure as permutation_symmetric.
    This theorem just extracts that property. -/
theorem symmetry {d : ℕ} (theory : QFT d) (n : ℕ)
  (sigma : Equiv.Perm (Fin n))
  (points : Fin n → EuclideanPoint d) :
  theory.schwinger n points = theory.schwinger n (points ∘ sigma) :=
  theory.permutation_symmetric n points sigma

/-- Combine two sets of points into one configuration for the (n+m)-point function -/
def combinePoints {d : ℕ} {n m : ℕ}
  (points_x : Fin n → EuclideanPoint d)
  (points_y : Fin m → EuclideanPoint d) :
  Fin (n + m) → EuclideanPoint d :=
  fun i => if h : i.val < n then points_x ⟨i.val, h⟩
           else points_y ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) i.isLt⟩

/-- Combine two lists of Euclidean test functions into one `(n+m)`-tuple. -/
def combineEuclideanTests {d n m : ℕ}
    (tests_x : Fin n → EuclideanSchwartzFunction d)
    (tests_y : Fin m → EuclideanSchwartzFunction d) :
    Fin (n + m) → EuclideanSchwartzFunction d :=
  fun i => if h : i.val < n then tests_x ⟨i.val, h⟩
           else tests_y ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) i.isLt⟩

/- ============= OSTERWALDER-SCHRADER AXIOMS ============= -/

/-- Distributional/test-function version of the Osterwalder-Schrader axioms.

This is the preferred interface for Euclidean QFT. The pointwise `OSAxioms`
record below is a boundary-value specialization useful for examples, but OS
reflection positivity is fundamentally a positivity statement for smeared
Schwinger distributions on positive-time test functions. -/
structure FunctionalOSAxioms {d : ℕ} [NeZero d] (theory : SchwingerFunctionalTheory d) where
  /-- Time-reflection plus conjugation operation on Euclidean test functions. -/
  osReflectTest : EuclideanSchwartzFunction d → EuclideanSchwartzFunction d
  /-- Pointwise representative of time reflection plus complex conjugation. -/
  osReflectTest_eval : ∀ (f : EuclideanSchwartzFunction d) (x : EuclideanPoint d),
    osReflectTest f x = starRingEnd ℂ (f (timeReflection x))
  /-- OS reflection positivity for finite sums of smeared field monomials. -/
  reflection_positivity : ∀ (N : ℕ)
    (configs : Fin N → (Σ n : ℕ, Fin n → EuclideanSchwartzFunction d))
    (_h_support : ∀ i j x, (configs i).2 j x ≠ 0 → 0 ≤ x 0)
    (coeffs : Fin N → ℂ),
    0 ≤ (∑ i : Fin N, ∑ j : Fin N,
      (starRingEnd ℂ (coeffs i)) * coeffs j *
        theory.schwingerFunctional ((configs i).1 + (configs j).1)
          (combineEuclideanTests
            (fun k => osReflectTest ((configs i).2 k))
            (fun k => (configs j).2 k))).re
  /-- Distributional cluster property for translated test-function clusters. -/
  cluster_property : ∀ (n m : ℕ)
    (tests_x : Fin n → EuclideanSchwartzFunction d)
    (tests_y : Fin m → EuclideanSchwartzFunction d)
    (separation : EuclideanPoint d),
    ∀ ε > 0, ∃ R : ℝ, ∀ a > R,
      let shifted_y : Fin m → EuclideanSchwartzFunction d :=
        fun i => theory.translationPullback (fun μ => a * separation μ) (tests_y i)
      let combined := combineEuclideanTests tests_x shifted_y
      ‖theory.schwingerFunctional (n + m) combined -
        theory.schwingerFunctional n tests_x * theory.schwingerFunctional m shifted_y‖ < ε

/-- The Osterwalder-Schrader axioms for a Euclidean QFT.
    A QFT satisfying these axioms can be analytically continued to a
    relativistic Wightman QFT via the OS reconstruction theorem.

    The axioms are:
    - E2: Reflection positivity (crucial for unitarity!)
    - E3: Permutation symmetry (already in QFT structure)
    - E4: Cluster property (factorization at large separation)
    - E5: Growth bound (added in 1975 follow-up)

    Note: E1 (Euclidean covariance) is part of `QFT` itself via
    `translation_invariant` and `rotation_invariant`, with combined form
    provided by `QFT.euclidean_covariance`. -/
structure OSAxioms {d : ℕ} [NeZero d] (theory : QFT d) where
  /-- OS Axiom E2: Reflection positivity (crucial for unitarity!)

      For any finite collection of point configurations {(nᵢ, pointsᵢ)} with all
      points in the upper half-space (x₀ ≥ 0), and any real coefficients cᵢ,
      the quadratic form must be non-negative:
      ∑ᵢⱼ cᵢ cⱼ S_{nᵢ+nⱼ}(θ(pointsᵢ), pointsⱼ) ≥ 0

      where θ is time reflection: θ(x₀, x⃗) = (-x₀, x⃗).

      This tests ALL n-point Schwinger functions, not just the 2-point function.
      The full positivity is essential for the OS reconstruction theorem to produce
      a Hilbert space with positive-definite inner product (unitarity). -/
  reflection_positivity : ∀ (N : ℕ)
    (configs : Fin N → (Σ n : ℕ, Fin n → EuclideanPoint d))
    (_h_upper : ∀ i j, (configs i).2 j 0 ≥ 0)
    (coeffs : Fin N → ℝ),
    ∑ i : Fin N, ∑ j : Fin N,
      coeffs i * coeffs j *
      theory.schwinger ((configs i).1 + (configs j).1)
        (fun k => if h : k.val < (configs i).1
          then timeReflection ((configs i).2 ⟨k.val, h⟩)
          else (configs j).2 ⟨k.val - (configs i).1,
            Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) k.isLt⟩) ≥ 0
  /-- OS Axiom E4: Cluster property (factorization at large separation) -/
  cluster_property : ∀ (n m : ℕ)
    (points_x : Fin n → EuclideanPoint d)
    (points_y : Fin m → EuclideanPoint d)
    (separation : EuclideanPoint d),
    ∀ ε > 0, ∃ R : ℝ, ∀ a > R,
      let shifted_y : Fin m → EuclideanPoint d := fun i μ => points_y i μ + a * separation μ
      let combined := combinePoints points_x shifted_y
      |theory.schwinger (n + m) combined -
       theory.schwinger n points_x * theory.schwinger m shifted_y| < ε
  /-- OS Axiom E5: Growth bound on n-point functions (added in OS 1975 follow-up).

      This is the crucial condition that was missing in the original 1973 paper.
      It ensures convergence of the GNS construction in the reconstruction theorem.

      The n-point Schwinger functions must satisfy a growth bound of the form:
      |S_n(x₁,...,xₙ)| ≤ C^n · n!^α · (1 + ∑ᵢ |xᵢ|)^β -/
  multipoint_growth_bound :
    ∃ (C α β : ℝ), C > 0 ∧ ∀ (n : ℕ) (points : Fin n → EuclideanPoint d),
      |theory.schwinger n points| ≤
        rpow C (n : ℝ) * rpow (Nat.factorial n : ℝ) α * rpow (1 + ∑ i, ‖points i‖) β

/-- OS E1 (Euclidean covariance) as a derived theorem from the `QFT` structure. -/
theorem OSAxioms.euclidean_covariance {d : ℕ} [NeZero d] (theory : QFT d)
    (_os : OSAxioms theory)
    (n : ℕ)
    (rotation : Fin d → Fin d → ℝ)
    (h_orthogonal : IsOrthogonal rotation)
    (translation : EuclideanPoint d)
    (points : Fin n → EuclideanPoint d) :
    theory.schwinger n points =
    theory.schwinger n (fun i μ => translation μ + ∑ ν, rotation μ ν * points i ν) :=
  theory.euclidean_covariance n rotation h_orthogonal translation points

end PhysicsLogic.QFT.Euclidean
