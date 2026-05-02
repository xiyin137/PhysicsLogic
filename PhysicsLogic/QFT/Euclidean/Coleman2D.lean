import PhysicsLogic.QFT.Euclidean.OsterwalderSchrader
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Coleman Two-Dimensional No-SSB Interface

Reusable Euclidean-QFT substrate for Coleman's no-Goldstone theorem in two
dimensions.  The normalized theorem below proves the no-long-range-order
contradiction from explicit Goldstone and infrared-fluctuation inputs.
-/

namespace PhysicsLogic.QFT.Euclidean.Coleman2D

open PhysicsLogic.QFT.Euclidean
open Real

/-- A two-dimensional Euclidean quantum field theory. -/
abbrev QFT2D := QFT 2

/-- Order parameter: vacuum expectation value `⟨φ⟩`. -/
def orderParameter (theory : QFT2D) : ℝ :=
  vev theory

/-- A continuous internal symmetry of the theory, represented at this level by
the positive dimension of its Lie algebra. -/
structure ContinuousSymmetry (theory : QFT2D) where
  /-- Dimension of the symmetry Lie algebra. -/
  lie_algebra_dim : ℕ
  /-- The symmetry has at least one infinitesimal generator. -/
  dim_pos : lie_algebra_dim ≥ 1

/-- A theory has a massless mode when its spectral density contains an isolated
mass-zero pole with positive residue, together with a decomposition of the
two-point function into pole and continuum terms. -/
structure HasMasslessMode (theory : QFT2D) where
  /-- Massive-kernel data for the Euclidean propagator. -/
  K : MassiveKernelData
  /-- Spectral representation of the two-point function. -/
  has_spectral : HasSpectralRepresentation theory
  /-- Isolated mass-zero pole in the spectral density. -/
  massless_pole : IsolatedMass K has_spectral.spectral 0
  /-- Positive pole residue. -/
  Z : ℝ
  /-- Positivity of the pole residue. -/
  Z_pos : Z > 0
  /-- The displayed residue agrees with the isolated-mass residue. -/
  Z_eq : Z = massless_pole.residue
  /-- Spectral decomposition into pole and continuum pieces. -/
  decomp : SpectralDecomposition theory has_spectral
  /-- Two-point function decomposition into the massless pole plus continuum. -/
  correlation_decomposition : ∀ x : EuclideanPoint 2,
    correlationFunction theory x (euclideanOrigin 2) =
      Z * K.kernel 2 0 (radialDistance x) + decomp.continuum_part x

/-- Long-range order in the normalized Coleman benchmark: the two-point
function remains uniformly close to the square of the order parameter. -/
inductive hasLongRangeOrder (theory : QFT2D) : Prop where
  | witness (tolerance : ℝ) (tolerance_pos : tolerance > 0)
      (uniformly_close : ∀ x : EuclideanPoint 2,
        |correlationFunction theory x (euclideanOrigin 2) - (orderParameter theory)^2| <
          tolerance) : hasLongRangeOrder theory

/-- Spontaneous symmetry breaking as nonzero order parameter plus long-range
order in the infinite-volume two-dimensional theory. -/
structure HasSSB (theory : QFT2D) : Prop where
  order_parameter_nonzero : orderParameter theory ≠ 0
  long_range_order : hasLongRangeOrder theory

/-- Mean-square fluctuation `⟨(φ(x)-φ(0))²⟩` in the pointwise Schwinger
representative used by the Coleman benchmark. -/
noncomputable def meanSquareFluctuation
    (theory : QFT2D)
    (x : EuclideanPoint 2) : ℝ :=
  2 * correlationFunction theory (euclideanOrigin 2) (euclideanOrigin 2) -
  2 * correlationFunction theory x (euclideanOrigin 2)

/-- Normalized analytic setup for the proved Coleman implication.  The two
load-bearing analytic inputs are explicit fields: Goldstone's theorem and the
unbounded fluctuation conclusion for a massless two-dimensional mode. -/
structure Coleman2DSetup where
  /-- The two-dimensional Euclidean QFT. -/
  theory : QFT2D
  /-- The continuous symmetry being tested for spontaneous breaking. -/
  symmetry : ContinuousSymmetry theory
  /-- Massless two-dimensional modes have unbounded mean-square fluctuations. -/
  massless_fluctuations_unbounded : ∀ (_massless : HasMasslessMode theory),
    ∀ M : ℝ, ∃ x : EuclideanPoint 2, meanSquareFluctuation theory x > M
  /-- Goldstone input: continuous SSB gives a massless spectral pole. -/
  goldstone : HasSSB theory → HasMasslessMode theory

/-- In two dimensions with a massless mode, the isolated pole contributes a
logarithmic term to the two-point function at large radius. -/
theorem massless_pole_logarithmic_contribution
    (theory : QFT2D)
    (massless : HasMasslessMode theory)
    (x : EuclideanPoint 2)
    (hx : radialDistance x > 1) :
    ∃ ε_r : ℝ, |ε_r| ≤ 1 ∧
      correlationFunction theory x (euclideanOrigin 2) =
        massless.Z * (-log (radialDistance x) + ε_r) +
          massless.decomp.continuum_part x := by
  have decomp := massless.correlation_decomposition x
  obtain ⟨ε_r, hε_eq, hε_bound⟩ :=
    massless.K.massless_2d_logarithmic (radialDistance x) hx
  exact ⟨ε_r, hε_bound, by rw [decomp, hε_eq]⟩

lemma unbounded_fluctuations_no_long_range_order
    (theory : QFT2D)
    (h_unbounded :
      ∀ M : ℝ, ∃ x : EuclideanPoint 2, meanSquareFluctuation theory x > M) :
    ¬ hasLongRangeOrder theory := by
  intro h_lro
  rcases h_lro with ⟨c, _hc_pos, hc⟩
  let φ_sq := correlationFunction theory (euclideanOrigin 2) (euclideanOrigin 2)
  let v₀ := (orderParameter theory)^2
  let upper_bound := 2 * φ_sq - 2 * (v₀ - c)
  have ⟨x, hx⟩ := h_unbounded (upper_bound + 1)
  unfold meanSquareFluctuation at hx
  have bound_abs := hc x
  have lower_bound :
      v₀ - c < correlationFunction theory x (euclideanOrigin 2) := by
    have h := abs_sub_lt_iff.mp bound_abs
    linarith
  have fluct_bounded :
      2 * φ_sq - 2 * correlationFunction theory x (euclideanOrigin 2) <
        upper_bound := by
    linarith
  linarith

/-- Normalized Coleman theorem: once Goldstone's theorem and the
two-dimensional massless-fluctuation divergence are supplied explicitly, a
continuous symmetry cannot be spontaneously broken with long-range order. -/
theorem coleman_no_goldstone_2d (setup : Coleman2DSetup) :
    ¬ HasSSB setup.theory := by
  intro h_ssb
  have massless := setup.goldstone h_ssb
  have no_lro := unbounded_fluctuations_no_long_range_order setup.theory
    (setup.massless_fluctuations_unbounded massless)
  exact no_lro h_ssb.long_range_order

end PhysicsLogic.QFT.Euclidean.Coleman2D
