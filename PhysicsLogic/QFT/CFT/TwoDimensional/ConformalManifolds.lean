import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

set_option autoImplicit false

/-- `C^2/Z_k` twisted-sector counting with exactly marginal descendants in `(4,4)` SCFT. -/
structure OrbifoldConformalManifoldData where
  orbifoldOrder : Nat
  twistedSectorCount : Nat
  exactlyMarginalCount : Nat

/-- Twisted-sector count `(k-1)` and exactly-marginal count `4(k-1)` for `C^2/Z_k`. -/
structure OrbifoldConformalManifoldDimensionFormula
    (data : OrbifoldConformalManifoldData) : Prop where
  orbifold_order_gt_one : data.orbifoldOrder > 1
  twisted_sector_count_eq : data.twistedSectorCount = data.orbifoldOrder - 1
  exactly_marginal_count_eq :
    data.exactlyMarginalCount = 4 * data.twistedSectorCount

/-- Squared complex distance `|z₁-z₂|²` used in two-point normalization formulas. -/
def squaredDistance (z₁ z₂ : ℂ) : ℝ :=
  Complex.normSq (z₁ - z₂)

/-- Zamolodchikov metric/two-point function package for exactly marginal operators. -/
structure ZamolodchikovMetricTwoPointNormalization {I : Type*}
    (G : I → I → ℝ) (twoPoint : I → I → ℂ → ℂ → ℂ) : Prop where
  metric_symmetric : ∀ i j : I, G i j = G j i
  metric_diagonal_nonnegative : ∀ i : I, 0 ≤ G i i
  twoPoint_eq_metric_over_distance :
    ∀ i j : I, ∀ z₁ z₂ : ℂ, z₁ ≠ z₂ ->
      twoPoint i j z₁ z₂ =
        ((G i j : ℂ) / ((squaredDistance z₁ z₂ : ℂ) ^ (2 : Nat)))

/-- Distinguishing regular/singular fixed points on the `k=2` orbifold conformal manifold. -/
structure OrbifoldKTwoConformalManifoldData where
  relativeModuliDimension : Nat
  z2FixedPointCount : Nat
  regularFixedPointCount : Nat
  singularFixedPointCount : Nat
  aleResolutionTripletDimension : Nat
  bFieldPeriodSingletDimension : Nat
  /-- `M̃₂=(R³×S¹)/Z₂` has four relative deformation directions. -/
  relativeModuliDimensionFormula : relativeModuliDimension = 4
  /-- The quotient has two `Z₂` fixed points. -/
  z2FixedPointCountFormula : z2FixedPointCount = 2
  /-- One fixed point is the regular undeformed `C²/Z₂` orbifold CFT. -/
  regularFixedPointCountFormula : regularFixedPointCount = 1
  /-- The other fixed point is the singular CFT associated to the NS5 throat. -/
  singularFixedPointCountFormula : singularFixedPointCount = 1
  /-- ALE resolution deformations form the triplet direction. -/
  aleResolutionTripletDimensionFormula : aleResolutionTripletDimension = 3
  /-- The flat `B`-period deformation is the singlet direction. -/
  bFieldPeriodSingletDimensionFormula : bFieldPeriodSingletDimension = 1

/-- D1-D5 conformal-manifold/U-duality arithmetic data for the 2D `(4,4)` CFT. -/
structure D1D5ConformalManifoldGeometryData where
  q1 : Nat
  q5 : Nat
  gcdCharge : Nat
  invariantK : Nat
  marginalMultipletCount : Nat
  moduliDimension : Nat
  /-- D1 charge is positive. -/
  q1Positive : q1 > 0
  /-- D5 charge is positive. -/
  q5Positive : q5 > 0
  /-- The common divisor is the actual charge gcd. -/
  gcdChargeFormula : gcdCharge = Nat.gcd q1 q5
  /-- U-duality invariant `k = Q1 Q5 / gcd(Q1,Q5)^2`, cleared of division. -/
  invariantKFormula : invariantK * gcdCharge ^ (2 : Nat) = q1 * q5
  /-- D1-D5 conformal-manifold dimension in the extracted slice. -/
  moduliDimensionFormula : moduliDimension = 20
  /-- Exactly marginal directions organize into four-dimensional multiplets. -/
  marginalMultipletFormula : moduliDimension = 4 * marginalMultipletCount

/-- Axion-dilaton attractor/U-duality data on the D1-D5 conformal-manifold subspace. -/
structure D1D5AttractorTauData where
  q1 : Nat
  q5 : Nat
  gcdCharge : Nat
  gamma0Level : Nat
  tau : ℂ
  tauTilde : ℂ
  /-- D1 charge is positive. -/
  q1Positive : q1 > 0
  /-- D5 charge is positive. -/
  q5Positive : q5 > 0
  /-- The axion-dilaton lies in the upper half-plane. -/
  tauUpperHalfPlane : 0 < tau.im
  /-- The common divisor is the actual charge gcd. -/
  gcdChargeFormula : gcdCharge = Nat.gcd q1 q5
  /-- `Gamma_0(k)` level arithmetic, cleared of division. -/
  gamma0LevelFormula : gamma0Level * gcdCharge ^ (2 : Nat) = q1 * q5
  /-- Attractor relation `tauTilde = (Q1/Q5) tau`. -/
  tauTildeFormula : tauTilde = ((q1 : ℂ) / (q5 : ℂ)) * tau

/-- Symmetric-product orbifold locus data inside the D1-D5 conformal manifold. -/
structure D1D5SymmetricProductOrbifoldData where
  q1 : Nat
  q5 : Nat
  tau : ℂ
  a : Int
  b : Int
  gPrime : ℝ
  singularLocusReTau : ℝ
  symmetricOrbifoldReTau : ℝ
  /-- D1 charge is positive. -/
  q1Positive : q1 > 0
  /-- D5 charge is positive. -/
  q5Positive : q5 > 0
  /-- The symmetric-orbifold point in this parametrization uses coprime charges. -/
  chargesCoprime : Nat.Coprime q1 q5
  /-- Positive coupling parameter `g'`. -/
  gPrimePositive : gPrime > 0
  /-- Singular locus convention `Re(tau)=0`. -/
  singularLocusReTauFormula : singularLocusReTau = 0
  /-- Symmetric-product orbifold locus convention `Re(tau)=1/2`. -/
  symmetricOrbifoldReTauFormula : symmetricOrbifoldReTau = (1 / 2 : ℝ)
  /-- The symmetric-product locus is distinct from the singular locus. -/
  lociDistinct : singularLocusReTau ≠ symmetricOrbifoldReTau
  /-- Bezout relation for the chosen U-duality matrix entries. -/
  bezoutRelation : a * (q5 : Int) - b * (q1 : Int) = 1
  /-- U-duality denominator is nonzero. -/
  uDualityDenominatorNonzero : ((q1 : ℂ) * tau + (q5 : ℂ)) ≠ 0
  /-- U-duality parametrization `(a tau + b)/(Q1 tau + Q5) = 1/2 + i/g'`. -/
  uDualityParametrization :
    (((a : ℂ) * tau + (b : ℂ)) /
        ((q1 : ℂ) * tau + (q5 : ℂ)) =
      ((1 / 2 : ℂ) + Complex.I * (1 / (gPrime : ℂ))))

end PhysicsLogic.QFT.CFT.TwoDimensional
