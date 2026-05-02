import PhysicsLogic.QFT.Wightman.Operators
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.Wightman

open SpaceTime Quantum Complex
open scoped SchwartzMap

/-- Pointwise boundary-value representative for a Wightman distribution.

This is not the primary Wightman object.  It is a separately justified
representative obtained as a limit of smeared distributions along an
approximation family on a declared regular locus.  Paper benchmarks that use
point notation should depend on this record, not on an arbitrary point-evaluable
function pretending to be the distribution itself. -/
structure PointwiseBoundaryValueRepresentative (H : Type _)
    [QuantumStateSpace H] (d : ℕ)
    (distribution : FieldDistribution H d → (n : ℕ) →
      ContinuousMultilinearMap ℝ
        (fun _ : Fin n => SchwartzMap (Fin d → ℝ) ℂ) ℂ) where
  /-- Boundary-value notation for regular point configurations. -/
  value : FieldDistribution H d → (n : ℕ) → (Fin n → (Fin d → ℝ)) → ℂ
  /-- Locus where the pointwise representative is justified. -/
  regularityDomain : (n : ℕ) → Set (Fin n → (Fin d → ℝ))
  /-- Approximate point insertion by Schwartz test functions. -/
  approximationTests :
    FieldDistribution H d → (n : ℕ) → (Fin n → (Fin d → ℝ)) →
      ℕ → Fin n → SchwartzFunction d
  /-- The pointwise representative is the limit of smeared Wightman
      distributions along the chosen approximation family. -/
  distributional_boundary_limit :
    ∀ (phi : FieldDistribution H d) (n : ℕ)
      (points : Fin n → (Fin d → ℝ)),
      points ∈ regularityDomain n →
        Filter.Tendsto
          (fun k : ℕ =>
            distribution phi n
              (fun i => (approximationTests phi n points k i).profile))
          Filter.atTop
          (nhds (value phi n points))

/-- Structure for Wightman distributions.

The primary object is a continuous multilinear functional on Schwartz test
functions. Pointwise boundary values are retained only for benchmark regimes
where point evaluation has been separately justified. -/
structure WightmanFunctionTheory (H : Type _) [QuantumStateSpace H] (d : ℕ) where
  /-- n-point Wightman distribution as a continuous multilinear functional on
      Schwartz test functions, with operator ordering as written. -/
  wightmanDistribution : FieldDistribution H d → (n : ℕ) →
    ContinuousMultilinearMap ℝ
      (fun _ : Fin n => SchwartzMap (Fin d → ℝ) ℂ) ℂ
  /-- Feynman/time-ordered two-point functional on test functions. -/
  feynmanTwoPointFunctional :
    FieldDistribution H d → SchwartzFunction d → SchwartzFunction d → ℂ
  /-- Optional pointwise boundary-value representative with explicit
      approximation/regularity data. This is compatibility notation, not the
      primary Wightman object. -/
  pointwiseBoundaryValueRep :
    PointwiseBoundaryValueRepresentative H d wightmanDistribution

namespace WightmanFunctionTheory

/-- Compatibility access to the justified pointwise boundary-value notation. -/
noncomputable def pointwiseBoundaryValue {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (wft : WightmanFunctionTheory H d)
    (phi : FieldDistribution H d) (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) : ℂ :=
  wft.pointwiseBoundaryValueRep.value phi n points

/-- The regularity condition required to use pointwise boundary-value notation
as more than shorthand. -/
structure pointwiseRegular {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (wft : WightmanFunctionTheory H d) (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) : Prop where
  /-- The selected points lie in the representative's regularity domain. -/
  in_regularity_domain : points ∈ wft.pointwiseBoundaryValueRep.regularityDomain n

/-- Pointwise boundary values are limits of the smeared/distributional primary
object along the representative's approximation family. -/
theorem pointwiseBoundaryValue_is_distributional_limit
    {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (wft : WightmanFunctionTheory H d)
    (phi : FieldDistribution H d) (n : ℕ)
    (points : Fin n → (Fin d → ℝ))
    (hregular : wft.pointwiseRegular n points) :
    Filter.Tendsto
      (fun k : ℕ =>
        wft.wightmanDistribution phi n
          (fun i =>
            (wft.pointwiseBoundaryValueRep.approximationTests
              phi n points k i).profile))
      Filter.atTop
      (nhds (wft.pointwiseBoundaryValue phi n points)) :=
  wft.pointwiseBoundaryValueRep.distributional_boundary_limit
    phi n points hregular.in_regularity_domain

/-- Evaluate the n-point Wightman distribution on a family of test functions. -/
noncomputable def wightmanFunctional {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (wft : WightmanFunctionTheory H d)
    (phi : FieldDistribution H d) (n : ℕ)
    (testFunctions : Fin n → SchwartzFunction d) : ℂ :=
  wft.wightmanDistribution phi n (fun i => (testFunctions i).profile)

/-- Smeared two-point Wightman functional
`⟨0|φ(f)† φ(g)|0⟩`, expressed through the distributional two-point object. -/
noncomputable def smearedTwoPointWightman {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (wft : WightmanFunctionTheory H d)
    (phi : FieldDistribution H d) (f g : SchwartzFunction d) : ℂ :=
  wft.wightmanFunctional phi 2 (fun i => if i = 0 then f else g)

end WightmanFunctionTheory

/-- Structure for Wightman positivity -/
structure WightmanPositivity (H : Type _) [QuantumStateSpace H] (d : ℕ)
    (wft : WightmanFunctionTheory H d) (testOps : SchwartzFunctionTheory d) where
  /-- Wightman positivity (reflection positivity in Minkowski space):
      For any finite collection of test functions {fᵢ} and complex coefficients {cᵢ},
      the quadratic form ∑ᵢⱼ c̄ᵢ cⱼ ⟨0|φ(fᵢ)† φ(fⱼ)|0⟩ ≥ 0.
      The first smearing is conjugated, matching the adjoint law for
      operator-valued distributions.

      This ensures the reconstructed Hilbert space has positive-definite inner product.
      It is equivalent to reflection positivity in the Euclidean formulation. -/
  wightman_positivity : ∀ (phi : FieldDistribution H d) (n : ℕ)
    (test_functions : Fin n → SchwartzFunction d) (coeffs : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n,
      (starRingEnd ℂ) (coeffs i) * coeffs j *
      wft.smearedTwoPointWightman phi
        (testOps.conj (test_functions i)) (test_functions j)).re ≥ 0

/-- Structure for cluster decomposition property -/
structure ClusterDecomposition (H : Type _) [QuantumStateSpace H] (d : ℕ)
    (wft : WightmanFunctionTheory H d) where
  /-- Cluster decomposition at the distributional/smeared level.

      At large spacelike separation, the `(n+m)`-point distribution evaluated
      on the first block and a translated second block factorizes into the
      product of the two block distributions.  The translation of the second
      block is supplied as a family of Schwartz test functions indexed by the
      separation parameter; pointwise boundary-value notation is deliberately
      not used in this axiom. -/
  cluster_decomposition : ∀ (phi : FieldDistribution H d) (n m : ℕ)
    (test_x : Fin n → SchwartzFunction d)
    (translated_y : ℝ -> Fin m → SchwartzFunction d)
    (ε : ℝ), ε > 0 →
    ∃ R : ℝ, R > 0 ∧ ∀ a > R,
      let combined_tests : Fin (n + m) → SchwartzFunction d :=
        fun i => if h : i.val < n then test_x ⟨i.val, h⟩
                 else translated_y a
                   ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) i.isLt⟩
      ‖wft.wightmanFunctional phi (n + m) combined_tests -
       wft.wightmanFunctional phi n test_x *
         wft.wightmanFunctional phi m (translated_y a)‖ < ε

/-- 2-point Wightman function W₂(x,y) = ⟨0|φ(x)φ(y)|0⟩ -/
noncomputable def twoPointWightman {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (wft : WightmanFunctionTheory H d)
    (phi : FieldDistribution H d)
    (x y : Fin d → ℝ) : ℂ :=
  wft.pointwiseBoundaryValue phi 2 (fun i => if i = 0 then x else y)

end PhysicsLogic.QFT.Wightman
