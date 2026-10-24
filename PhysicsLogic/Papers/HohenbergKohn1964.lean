import PhysicsLogic.Framework.DensityFunctional
import PhysicsLogic.Papers.HohenbergKohn1964.GroundStateComparison
import PhysicsLogic.Framework.DensityPotentialGaugeDetermination
import PhysicsLogic.Philosophy.Determination
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Paradigm.EffectiveTheory
import PhysicsLogic.Paradigm.ReductionAndOntologyPositions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Hohenberg and Kohn's 1964 Inhomogeneous Electron Gas

The exact density-determination and variational arguments are separated from
the nearly uniform response expansion, the assumed slowly varying gradient
expansion, and the proposed partial resummation. Mathematical calculations
enter as exact proposition-valued hypotheses with their paper-level outputs.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.HohenbergKohn1964

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions

universe uPotential uGroundState uDensity uApproximation

namespace ResponseKernel

open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem positive_derivative_divergence_excludes_analyticity
    (kernel : Real -> Real) (momentum : Real)
    (singular : Tendsto (deriv kernel) (𝓝[≠] momentum) atTop) :
    ¬AnalyticAt Real kernel momentum := by
  intro analytic
  have smooth : ContDiffAt Real 1 kernel momentum := analytic.contDiffAt
  have continuous : ContinuousAt (deriv kernel) momentum :=
    (smooth.derivWithin (m := 0) (by norm_num)).continuousAt
  exact not_tendsto_nhds_of_tendsto_atTop singular (deriv kernel momentum)
    (continuous.mono_left nhdsWithin_le_nhds)

theorem negative_derivative_divergence_excludes_analyticity
    (response : Real -> Real) (momentum : Real)
    (singular : Tendsto (deriv response) (𝓝[≠] momentum) atBot) :
    ¬AnalyticAt Real response momentum := by
  intro analytic
  have smooth : ContDiffAt Real 1 response momentum := analytic.contDiffAt
  have continuous : ContinuousAt (deriv response) momentum :=
    (smooth.derivWithin (m := 0) (by norm_num)).continuousAt
  exact not_tendsto_nhds_of_tendsto_atBot singular (deriv response momentum)
    (continuous.mono_left nhdsWithin_le_nhds)

def FiniteIsotropicGradientKernelAt (kernel : Real -> Real) : Prop :=
  ∃ polynomial : Polynomial Real, ∀ momentum, kernel momentum = polynomial.eval (momentum ^ 2)

theorem a_finite_isotropic_gradient_kernel_is_analytic
    (kernel : Real -> Real) (finite : FiniteIsotropicGradientKernelAt kernel)
    (momentum : Real) : AnalyticAt Real kernel momentum := by
  rcases finite with ⟨polynomial, agrees⟩
  have same : kernel = fun q => polynomial.eval (q ^ 2) := funext agrees
  rw [same]
  simpa using (analyticAt_id.pow 2 : AnalyticAt Real (fun q : Real => q ^ 2) momentum).aeval_polynomial polynomial

theorem a_finite_gradient_kernel_cannot_agree_near_a_nonanalytic_kernel
    (approximation kernel : Real -> Real) (momentum : Real)
    (finite : FiniteIsotropicGradientKernelAt approximation)
    (nonanalytic : ¬AnalyticAt Real kernel momentum) :
    ¬approximation =ᶠ[𝓝 momentum] kernel := by
  intro agrees
  exact nonanalytic
    ((a_finite_isotropic_gradient_kernel_is_analytic approximation finite momentum).congr agrees)

/-- The leading oscillatory profile in equation (49). -/
def friedelProfile (frequency amplitude phase radius : Real) : Real :=
  amplitude * Real.cos (frequency * radius + phase) / radius ^ 3

/-- Additive inverse-cube accuracy, without dividing by an oscillating profile. -/
def InverseCubeEquivalentAt (first second : Real -> Real) : Prop :=
  Tendsto (fun radius => radius ^ 3 * (first radius - second radius)) atTop (𝓝 0)

def FriedelTailAt (kernel : Real -> Real) (frequency amplitude phase : Real) : Prop :=
  0 < frequency ∧ amplitude ≠ 0 ∧
    InverseCubeEquivalentAt kernel (friedelProfile frequency amplitude phase)

theorem the_leading_profile_has_its_own_friedel_tail
    (frequency amplitude phase : Real) (positive : 0 < frequency) (nonzero : amplitude ≠ 0) :
    FriedelTailAt (friedelProfile frequency amplitude phase) frequency amplitude phase := by
  refine ⟨positive, nonzero, ?_⟩
  simp [InverseCubeEquivalentAt]

theorem a_friedel_tail_is_an_actual_scaled_envelope_limit
    (kernel : Real -> Real) (frequency amplitude phase : Real)
    (tail : FriedelTailAt kernel frequency amplitude phase) :
    Tendsto (fun radius => radius ^ 3 * kernel radius -
      amplitude * Real.cos (frequency * radius + phase)) atTop (𝓝 0) := by
  apply tail.2.2.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with radius positive
  dsimp [friedelProfile]
  field_simp

theorem inverse_cube_small_remainders_preserve_the_friedel_tail
    (kernel remainder : Real -> Real) (frequency amplitude phase : Real)
    (tail : FriedelTailAt kernel frequency amplitude phase)
    (small : Tendsto (fun radius => radius ^ 3 * remainder radius) atTop (𝓝 0)) :
    FriedelTailAt (fun radius => kernel radius + remainder radius) frequency amplitude phase := by
  refine ⟨tail.1, tail.2.1, ?_⟩
  have limit : Tendsto (fun radius => radius ^ 3 *
      (kernel radius - friedelProfile frequency amplitude phase radius) +
      radius ^ 3 * remainder radius) atTop (𝓝 0) := by
    simpa using tail.2.2.add small
  apply limit.congr'
  exact Eventually.of_forall (fun radius => by ring)

namespace Countermodels

/-- Local singular part in a deviation coordinate from the critical momentum,
not a global microscopic electron-gas polarizability. -/
def criticalOffsetResponse (offset : Real) : Real := offset * Real.log offset

theorem the_continuous_critical_response_has_a_divergent_derivative :
    Continuous criticalOffsetResponse ∧
      Tendsto (deriv criticalOffsetResponse) (𝓝[≠] (0 : Real)) atBot ∧
      ¬AnalyticAt Real criticalOffsetResponse 0 := by
  have same : deriv criticalOffsetResponse =ᶠ[𝓝[≠] (0 : Real)]
      (fun offset => Real.log offset + 1) := by
    apply eventuallyEq_nhdsWithin_of_eqOn
    intro offset nonzero
    exact Real.deriv_mul_log (by simpa using nonzero)
  have singular : Tendsto (deriv criticalOffsetResponse) (𝓝[≠] (0 : Real)) atBot := by
    exact (tendsto_congr' same).mpr
      (Real.tendsto_log_nhdsNE_zero.atBot_add (tendsto_const_nhds (x := 1)))
  exact ⟨Real.continuous_mul_log, singular,
    negative_derivative_divergence_excludes_analyticity criticalOffsetResponse 0 singular⟩

def finiteGradientControl (momentum : Real) : Real := 1 + momentum ^ 2

theorem a_finite_gradient_control_does_not_have_the_source_derivative_singularity :
    FiniteIsotropicGradientKernelAt finiteGradientControl ∧
      ¬Tendsto (deriv finiteGradientControl) (𝓝[≠] (2 : Real)) atTop := by
  have finite : FiniteIsotropicGradientKernelAt finiteGradientControl := by
    refine ⟨Polynomial.C 1 + Polynomial.X, ?_⟩
    intro momentum
    simp [finiteGradientControl]
  exact ⟨finite, fun singular => positive_derivative_divergence_excludes_analyticity
    finiteGradientControl 2 singular
    (a_finite_isotropic_gradient_kernel_is_analytic finiteGradientControl finite 2)⟩

def correctedTail (radius : Real) : Real :=
  friedelProfile 2 3 0 radius + 1 / radius ^ 4

theorem a_subleading_correction_preserves_the_tail_but_not_exact_equality :
    FriedelTailAt correctedTail 2 3 0 ∧ ¬(correctedTail = friedelProfile 2 3 0) := by
  have small : Tendsto (fun radius : Real => radius ^ 3 * (1 / radius ^ 4)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero : Tendsto (fun radius : Real => radius⁻¹) atTop (𝓝 0)).congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with radius positive
    field_simp
  refine ⟨inverse_cube_small_remainders_preserve_the_friedel_tail
    (friedelProfile 2 3 0) (fun radius => 1 / radius ^ 4) 2 3 0
    (the_leading_profile_has_its_own_friedel_tail 2 3 0 (by norm_num) (by norm_num)) small, ?_⟩
  intro same
  have impossible := congrFun same 1
  norm_num [correctedTail] at impossible

theorem a_nonzero_oscillatory_leading_tail_has_positive_radius_nodes :
    FriedelTailAt (friedelProfile 2 3 0) 2 3 0 ∧
      ¬(∀ radius : Real, 0 < radius -> friedelProfile 2 3 0 radius ≠ 0) := by
  refine ⟨the_leading_profile_has_its_own_friedel_tail 2 3 0 (by norm_num) (by norm_num), ?_⟩
  intro nonvanishing
  apply nonvanishing (Real.pi / 4) (by positivity)
  have angle : (2 : Real) * (Real.pi / 4) + 0 = Real.pi / 2 := by ring
  simp [friedelProfile, angle, Real.cos_pi_div_two]

theorem inverse_cube_decay_without_nonzero_frequency_is_not_a_friedel_tail :
    InverseCubeEquivalentAt (friedelProfile 0 3 0) (fun radius => 3 / radius ^ 3) ∧
      ¬FriedelTailAt (friedelProfile 0 3 0) 0 3 0 := by
  constructor
  · simp [InverseCubeEquivalentAt, friedelProfile]
  · intro tail
    exact lt_irrefl 0 tail.1

end Countermodels
end ResponseKernel

/-- One selected partial-energy-density readout along the scaled family in
equations (59)-(61). Coefficients are independent of the scale. -/
structure GradientSeries where
  coefficient : Nat -> Real
  valueAtScale : Real -> Real

namespace GradientSeries

open Filter
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false

def partialSum (series : GradientSeries) (order : Nat) (scale : Real) : Real :=
  ∑ index ∈ Finset.range (order + 1), series.coefficient index / scale ^ index

theorem partialSum_succ (series : GradientSeries) (order : Nat) (scale : Real) :
    series.partialSum (order + 1) scale = series.partialSum order scale +
      series.coefficient (order + 1) / scale ^ (order + 1) := by
  exact Finset.sum_range_succ _ (order + 1)

/-- Convergence in truncation order at one fixed scale, to some sum.
It does not assert that the sum equals the selected physical readout. -/
def ConvergesAt (series : GradientSeries) (scale : Real) : Prop :=
  ∃ value, Tendsto (fun order => series.partialSum order scale) atTop (𝓝 value)

def AsymptoticThroughOrder (series : GradientSeries) (order : Nat) : Prop :=
  Tendsto (fun scale => scale ^ order *
    (series.valueAtScale scale - series.partialSum order scale)) atTop (𝓝 0)

/-- Fixed order first, then large scale. No uniformity in order is assumed. -/
def AsymptoticAtLargeScale (series : GradientSeries) : Prop :=
  ∀ order, series.AsymptoticThroughOrder order

theorem asymptotic_series_has_an_eventual_orderwise_error_budget
    (series : GradientSeries) (asymptotic : series.AsymptoticAtLargeScale)
    (order : Nat) (tolerance : Real) (positive : 0 < tolerance) :
    ∀ᶠ scale in atTop, 0 < scale ∧
      |series.valueAtScale scale - series.partialSum order scale| <
        tolerance / scale ^ order := by
  have bound := (Metric.tendsto_nhds.mp (asymptotic order)) tolerance positive
  filter_upwards [bound, eventually_gt_atTop (0 : Real)] with scale bound scalePositive
  refine ⟨scalePositive, ?_⟩
  rw [lt_div_iff₀ (pow_pos scalePositive order)]
  simpa [Real.dist_eq, abs_mul, abs_of_pos scalePositive, mul_comm] using bound

def withRemainder (series : GradientSeries) (remainder : Real -> Real) : GradientSeries :=
  { series with valueAtScale := fun scale => series.valueAtScale scale + remainder scale }

theorem beyond_all_orders_remainders_preserve_the_expansion
    (series : GradientSeries) (remainder : Real -> Real)
    (asymptotic : series.AsymptoticAtLargeScale)
    (small : ∀ order : Nat,
      Tendsto (fun scale => scale ^ order * remainder scale) atTop (𝓝 0)) :
    (series.withRemainder remainder).AsymptoticAtLargeScale := by
  intro order
  have limit := (asymptotic order).add (small order)
  simp only [add_zero] at limit
  apply limit.congr'
  exact Eventually.of_forall (fun scale => by
    dsimp [withRemainder, partialSum]
    ring)

theorem same_asymptotic_coefficients_allow_only_beyond_all_orders_differences
    (first second : GradientSeries)
    (same : first.coefficient = second.coefficient)
    (firstAsymptotic : first.AsymptoticAtLargeScale)
    (secondAsymptotic : second.AsymptoticAtLargeScale) (order : Nat) :
    Tendsto (fun scale => scale ^ order *
      (first.valueAtScale scale - second.valueAtScale scale)) atTop (𝓝 0) := by
  have limit := (firstAsymptotic order).sub (secondAsymptotic order)
  simp only [sub_zero] at limit
  apply limit.congr'
  exact Eventually.of_forall (fun scale => by
    dsimp [partialSum]
    rw [same]
    ring)

namespace Countermodels

def constantSeries : GradientSeries where
  coefficient := fun order => if order = 0 then 1 else 0
  valueAtScale := fun _ => 1

theorem the_constant_partial_sums_are_one (order : Nat) (scale : Real) :
    constantSeries.partialSum order scale = 1 := by
  classical
  rw [partialSum, Finset.sum_eq_single 0]
  · simp [constantSeries]
  · intro index _ nonzero
    simp [constantSeries, nonzero]
  · simp

theorem the_constant_series_is_asymptotic : constantSeries.AsymptoticAtLargeScale := by
  intro order
  change Tendsto (fun scale => scale ^ order * (1 - constantSeries.partialSum order scale)) atTop (𝓝 0)
  simp only [the_constant_partial_sums_are_one, sub_self, mul_zero]
  exact tendsto_const_nhds

def flatCorrectedSeries : GradientSeries :=
  constantSeries.withRemainder (fun scale => Real.exp (-scale))

theorem a_nonzero_exponential_correction_is_invisible_at_every_gradient_order :
    flatCorrectedSeries.AsymptoticAtLargeScale ∧
      flatCorrectedSeries.coefficient = constantSeries.coefficient ∧
      ∀ scale : Real, flatCorrectedSeries.valueAtScale scale ≠ constantSeries.valueAtScale scale := by
  refine ⟨beyond_all_orders_remainders_preserve_the_expansion constantSeries
    (fun scale => Real.exp (-scale)) the_constant_series_is_asymptotic
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero, rfl, ?_⟩
  intro scale same
  have positive := Real.exp_pos (-scale)
  dsimp [flatCorrectedSeries, withRemainder, constantSeries] at same
  linarith

theorem convergent_asymptotic_coefficients_need_not_sum_to_the_target :
    flatCorrectedSeries.AsymptoticAtLargeScale ∧
      flatCorrectedSeries.ConvergesAt 2 ∧
      ¬Tendsto (fun order => flatCorrectedSeries.partialSum order 2) atTop
        (𝓝 (flatCorrectedSeries.valueAtScale 2)) := by
  have limit : Tendsto (fun order => flatCorrectedSeries.partialSum order 2) atTop (𝓝 1) := by
    change Tendsto (fun order => constantSeries.partialSum order 2) atTop (𝓝 1)
    simpa only [the_constant_partial_sums_are_one]
      using (tendsto_const_nhds : Tendsto (fun _ : Nat => (1 : Real)) atTop (𝓝 1))
  refine ⟨a_nonzero_exponential_correction_is_invisible_at_every_gradient_order.1,
    ⟨1, limit⟩, ?_⟩
  intro targetLimit
  have equal := tendsto_nhds_unique limit targetLimit
  exact (a_nonzero_exponential_correction_is_invisible_at_every_gradient_order.2.2 2) equal.symm

/-- A diagnostic expansion, not the electron-gas coefficients. Its bounded
small-scale extension has no bearing on its large-scale asymptotics. -/
def geometricSeries : GradientSeries where
  coefficient := fun _ => 1
  valueAtScale := fun scale => if 1 < scale then scale / (scale - 1) else 0

theorem the_geometric_series_has_an_exact_orderwise_remainder
    (order : Nat) (scale : Real) (large : 1 < scale) :
    scale ^ order * (geometricSeries.valueAtScale scale - geometricSeries.partialSum order scale) =
      1 / (scale - 1) := by
  have nonzero : scale ≠ 0 := ne_of_gt (lt_trans zero_lt_one large)
  have notOne : scale ≠ 1 := ne_of_gt large
  have difference : scale - 1 ≠ 0 := sub_ne_zero.mpr notOne
  simp only [geometricSeries, partialSum, if_pos large, one_div, ← inv_pow]
  rw [geom_sum_inv notOne nonzero]
  simp only [inv_pow, pow_succ]
  field_simp
  ring

theorem the_geometric_series_is_asymptotic : geometricSeries.AsymptoticAtLargeScale := by
  intro order
  have inverse : Tendsto (fun scale : Real => (scale - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : Real) tendsto_id)
  apply inverse.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with scale large
  simpa only [one_div] using (the_geometric_series_has_an_exact_orderwise_remainder order scale large).symm

theorem asymptotic_usefulness_does_not_give_convergence_at_every_finite_scale :
    geometricSeries.AsymptoticAtLargeScale ∧ ¬geometricSeries.ConvergesAt 1 := by
  refine ⟨the_geometric_series_is_asymptotic, ?_⟩
  rintro ⟨value, converges⟩
  have divergent : Tendsto (fun order => geometricSeries.partialSum order 1) atTop atTop := by
    simpa [partialSum, geometricSeries] using
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop :
        Tendsto (fun order : Nat => (order : Real) + 1) atTop atTop)
  exact not_tendsto_nhds_of_tendsto_atTop divergent value converges

end Countermodels
end GradientSeries

/-- Typed token for Hohenberg and Kohn's original density-minimum derivation. -/
inductive HohenbergKohnGroundDensityDerivation where
  | universalFunctionalAndWavefunctionVariationalPrinciple
deriving DecidableEq, Repr

/-- The original theorem-I double-variational derivation is not TDDFT. -/
inductive HohenbergKohnDensityPotentialDerivation where
  | nondegenerateStrictVariationalReductioAndConstantPotentialShift
deriving DecidableEq, Repr

/--
The paper's position and displacement variables in equation (83). Keeping
the three coordinates explicit prevents the two half-displaced density values
from collapsing into an opaque scalar approximation label.
-/
abbrev ElectronGasPosition := Fin 3 → Real

/--
The source's delta-function formula is distributional. Test functions and
distributions stay paper-local here; the analytic facts about them are
imported rather than silently treating delta(r) as an ordinary function.
-/
abbrev ElectronGasTestFunction := ElectronGasPosition → Real

abbrev ElectronGasDistribution := ElectronGasTestFunction → Real

/-- The origin supporting the delta distribution in equation (47). -/
def electronGasOrigin : ElectronGasPosition :=
  fun _ => 0

/-- Delta(r) represented by evaluation of a test function at the origin. -/
def electronGasDiracDeltaAtOrigin : ElectronGasDistribution :=
  fun testFunction => testFunction electronGasOrigin

/--
Paper-local readouts for the divergence-reduced fourth-order gradient
expansion displayed in equation (63). The derivative values remain imported
mathematics, but the source's four distinct scalar invariants are retained.
-/
structure GradientExpansionEquationSixtyThreeData
    (Density : Type uDensity) where
  densityValueAt : Density → ElectronGasPosition → Real
  densityGradientAt : Density → ElectronGasPosition → ElectronGasPosition
  densityLaplacianAt : Density → ElectronGasPosition → Real
  uniformResidualEnergyDensity : Real → Real
  secondOrderGradientSquaredCoefficient : Real → Real
  fourthOrderLaplacianSquaredCoefficient : Real → Real
  fourthOrderLaplacianGradientSquaredCoefficient : Real → Real
  fourthOrderGradientQuarticCoefficient : Real → Real
  sixthOrderRemainderAt : Density → ElectronGasPosition → Real
  reducedGradientEnergyDensityAt :
    Density → ElectronGasPosition → Real
  spatialIntegral : (ElectronGasPosition → Real) → Real

/--
Paper-local coefficients and remainders for equations (38)-(40) and
(44)-(46). The same c2 and c4 readouts are used on both sides of equation
(35), so the kernel expansion cannot drift away from the polarizability
expansion by renaming a coefficient.
-/
structure NearlyUniformResponseAsymptoticData
    (Density : Type uDensity) where
  secondPolarizabilityCoefficient : Density → Real
  fourthPolarizabilityCoefficient : Density → Real
  polarizabilitySmallMomentumRemainderAt : Density → Real → Real
  kernelSmallMomentumRemainderAt : Density → Real → Real
  polarizabilityLargeMomentumCoefficient : Density → Real
  kernelLargeMomentumCoefficient : Density → Real
  radialKernelDistributionAt : (Real → Real) → ElectronGasDistribution
  distributionalLaplacian :
    ElectronGasDistribution → ElectronGasDistribution
  kernelDistributionHigherGradientRemainderAt :
    Density → ElectronGasDistribution
  densityValueAt : Density → ElectronGasPosition → Real
  uniformReferenceDensityAt : Density → Density
  uniformReferenceDensityValueAt : Density → Real
  gradientAt :
    (ElectronGasPosition → Real) → ElectronGasPosition → ElectronGasPosition
  spatialIntegral : (ElectronGasPosition → Real) → Real
  functionalHigherGradientRemainderAt : Density → Real

/--
Paper-local readouts for the partial summation displayed in equation (83).
The data store values only: the source calculation must separately establish
the displayed equality and its integration to the residual functional.
-/
structure PartialSummationEquationEightyThreeData
    (Density : Type uDensity)
    (Approximation : Type uApproximation) where
  densityValueAt : Density → ElectronGasPosition → Real
  uniformGasResidualEnergyDensity : Real → Real
  kernelAtLocalDensity : Real → ElectronGasPosition → Real
  boxVolume : Real
  reciprocalMomentumAt : Nat → ElectronGasPosition
  dielectricFunctionAtLocalDensity :
    Real → ElectronGasPosition → Complex
  spatialIntegral : (ElectronGasPosition → Real) → Real
  resummedResidualEnergyDensityAt :
    Approximation → Density → ElectronGasPosition → Real
  divergenceRemainderAt :
    Approximation → Density → ElectronGasPosition → Real
  higherOrderRemainderAt :
    Approximation → Density → ElectronGasPosition → Real

/-- The position r + r' / 2 appearing in equation (83). -/
def plusHalfDisplacement
    (position displacement : ElectronGasPosition) :
    ElectronGasPosition :=
  fun coordinate =>
    position coordinate + (1 / 2 : Real) * displacement coordinate

/-- The position r - r' / 2 appearing in equation (83). -/
def minusHalfDisplacement
    (position displacement : ElectronGasPosition) :
    ElectronGasPosition :=
  fun coordinate =>
    position coordinate - (1 / 2 : Real) * displacement coordinate

/-- Euclidean scalar product q . r' used in equation (84). -/
def electronGasDotProduct
    (first second : ElectronGasPosition) : Real :=
  ∑ coordinate : Fin 3,
    first coordinate * second coordinate

/-- The squared reciprocal momentum q^2 in equation (84). -/
def electronGasMomentumSquared
    (momentum : ElectronGasPosition) : Real :=
  electronGasDotProduct momentum momentum

/-- The rotational scalar grad n . grad n used in equation (63). -/
def EquationSixtyThreeGradientSquaredAt
    {Density : Type uDensity}
    (data : GradientExpansionEquationSixtyThreeData Density)
    (density : Density)
    (position : ElectronGasPosition) : Real :=
  electronGasDotProduct
    (data.densityGradientAt density position)
    (data.densityGradientAt density position)

/--
The divergence-reduced local energy density in equation (63):
g0(n) + g2^(2)(n) (grad n . grad n)
  + g4^(2)(n) (laplacian n)^2
  + g4^(3)(n) (laplacian n) (grad n . grad n)
  + g4^(4)(n) (grad n . grad n)^2 + O(grad^6).
-/
def EquationSixtyThreeLocalGradientEnergyDensityFormulaAt
    {Density : Type uDensity}
    (data : GradientExpansionEquationSixtyThreeData Density)
    (density : Density) : Prop :=
  ∀ position,
    data.reducedGradientEnergyDensityAt density position =
      data.uniformResidualEnergyDensity
          (data.densityValueAt density position) +
        data.secondOrderGradientSquaredCoefficient
            (data.densityValueAt density position) *
          EquationSixtyThreeGradientSquaredAt data density position +
          (data.fourthOrderLaplacianSquaredCoefficient
              (data.densityValueAt density position) *
              data.densityLaplacianAt density position ^ 2 +
            data.fourthOrderLaplacianGradientSquaredCoefficient
                (data.densityValueAt density position) *
              data.densityLaplacianAt density position *
                EquationSixtyThreeGradientSquaredAt data density position +
            data.fourthOrderGradientQuarticCoefficient
                (data.densityValueAt density position) *
              EquationSixtyThreeGradientSquaredAt data density position ^ 2) +
            data.sixthOrderRemainderAt density position

/--
One reciprocal-momentum summand in equation (84):
(2 pi / q^2) (1 / epsilon_n(q)) exp(-i q . r').
-/
noncomputable def EquationEightyFourFourierKernelTermAt
    {Density : Type uDensity}
    {Approximation : Type uApproximation}
    (data : PartialSummationEquationEightyThreeData Density Approximation)
    (localDensity : Real)
    (displacement momentum : ElectronGasPosition) : Complex :=
  Complex.ofReal
      (2 * Real.pi / electronGasMomentumSquared momentum) *
    (1 / data.dielectricFunctionAtLocalDensity localDensity momentum) *
      Complex.exp
        (-Complex.I *
          Complex.ofReal
            (electronGasDotProduct momentum displacement))

/--
Equation (84), including its finite-box reciprocal-momentum sum:
K_n(r') = (1 / Omega) sum_q
  (2 pi / q^2) (1 / epsilon_n(q)) exp(-i q . r').

The positive-volume and nonzero-denominator conditions are explicit because
the source formula is not meaningful at a zero mode or dielectric zero.
-/
def EquationEightyFourLocalDensityKernelFormula
    {Density : Type uDensity}
    {Approximation : Type uApproximation}
    (data : PartialSummationEquationEightyThreeData Density Approximation) :
    Prop :=
  0 < data.boxVolume ∧
    (∀ mode,
      electronGasMomentumSquared (data.reciprocalMomentumAt mode) ≠ 0) ∧
      (∀ localDensity mode,
        data.dielectricFunctionAtLocalDensity
          localDensity (data.reciprocalMomentumAt mode) ≠ 0) ∧
        ∀ localDensity displacement,
          Summable
              (fun mode : Nat =>
                EquationEightyFourFourierKernelTermAt
                  data localDensity displacement
                    (data.reciprocalMomentumAt mode)) ∧
            Complex.ofReal
                (data.kernelAtLocalDensity localDensity displacement) =
              (1 / (data.boxVolume : Complex)) *
                ∑' mode : Nat,
                  EquationEightyFourFourierKernelTermAt
                    data localDensity displacement
                      (data.reciprocalMomentumAt mode)

/--
The symmetric-density-difference integrand in equation (83):
K_{n(r)}(r') [n(r+r'/2)-n(r)] [n(r-r'/2)-n(r)].
-/
def EquationEightyThreeSymmetricDifferenceIntegrandAt
    {Density : Type uDensity}
    {Approximation : Type uApproximation}
    (data : PartialSummationEquationEightyThreeData Density Approximation)
    (density : Density)
    (position displacement : ElectronGasPosition) : Real :=
  data.kernelAtLocalDensity
      (data.densityValueAt density position) displacement *
    (data.densityValueAt density
        (plusHalfDisplacement position displacement) -
      data.densityValueAt density position) *
      (data.densityValueAt density
          (minusHalfDisplacement position displacement) -
        data.densityValueAt density position)

/--
The literal local-energy-density content of equation (83). The final two
terms retain the paper's qualification that divergence terms or terms higher
in the superscript nu may still be present.
-/
def EquationEightyThreeLocalEnergyDensityFormulaAt
    {Density : Type uDensity}
    {Approximation : Type uApproximation}
    (data : PartialSummationEquationEightyThreeData Density Approximation)
    (approximation : Approximation)
    (density : Density) : Prop :=
  ∀ position,
    data.resummedResidualEnergyDensityAt approximation density position =
      data.uniformGasResidualEnergyDensity
          (data.densityValueAt density position) +
        data.spatialIntegral
          (fun displacement =>
            EquationEightyThreeSymmetricDifferenceIntegrandAt
              data density position displacement) +
          data.divergenceRemainderAt approximation density position +
            data.higherOrderRemainderAt approximation density position

/-- The exact state-equality contracts below apply to physical-ray labels or
consistently phase-fixed representatives. Instantiating `GroundState` by all
normalized wavefunctions does not supply those contracts: global phase leaves
density and energy unchanged. `HohenbergKohn1964.GroundStateQuotient` supplies
a conditional quotient construction for this entire framework. Concrete
continuum domains and phase-invariance inputs remain separate obligations. -/
structure DensityFunctionalFramework
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity)
    (Approximation : Type uApproximation) where
  densityOf : GroundState → Density
  particleNumber : Density → Nat
  groundEnergy : Potential → Real
  kineticEnergy : GroundState → Real
  coulombRepulsionEnergy : GroundState → Real
  potentialEnergy : Potential → Density → Real
  potentialDifferenceIntegral : Potential → Potential → Density → Real
  universalFunctional : Density → Real
  hartreeEnergy : Density → Real
  residualFunctional : Density → Real
  nearlyUniformExpansionValue : Density → Real
  slowlyVaryingGradientExpansionValue : Density → Real
  gradientSeriesAt : Density → ElectronGasPosition → GradientSeries
  gradientExpansionScale : Density → Real
  gradientDensityFamily : Density → Real → Density
  equationSixtyThree :
    GradientExpansionEquationSixtyThreeData Density
  partialSummationValue : Approximation → Density → Real
  equationEightyThree :
    PartialSummationEquationEightyThreeData Density Approximation
  responseAsymptotics :
    NearlyUniformResponseAsymptoticData Density
  fermiMomentum : Density → Real
  densityGradientOverDensityWavenumber : Density → Real
  densityCurvatureOverGradientWavenumber : Density → Real
  parametricallySmallerThan : Real → Real → Prop
  parametricallySmallerThanImpliesStrictOrder :
    ∀ first second,
      parametricallySmallerThan first second → first < second
  electronicPolarizability : Density → Real → Real
  exactMomentumKernel : Density → Real → Real
  exactPositionKernel : Density → Real → Real
  finiteGradientMomentumKernel : Approximation → Density → Real → Real
  finiteGradientPositionKernel : Approximation → Density → Real → Real

  groundStateFor : GroundState → Potential → Prop
  nondegenerateGroundStateFor : GroundState → Potential → Prop
  potentialsDifferOnlyByConstant : Potential → Potential → Prop
  positiveNormalizedDensity : Density → Nat → Prop
  firstOrderPerturbationOfNormalizedUniformDensityAt :
    Density → Nat → Prop
  externallyRealizableToFirstOrderAt : Density → Nat → Prop
  nonpathologicalDensity : Density → Prop

  nearlyUniformDensity : Density → Prop
  zeroMeanDensityPerturbation : Density → Prop
  exactUniformGasResponseData : Density → Prop

  finiteGradientApproximation : Approximation → Prop

  slowlyVaryingDensity : Density → Prop
  allowsSubstantialDensityVariation : Density → Prop
  gradientExpansionAssumed : Density → Prop
  rotationallyInvariantEnergyDensity : Density → Prop
  divergenceEquivalentEnergyDensities : Density → Prop
  uniformLinearAndNonlinearResponseData : Density → Prop
  gradientCoefficientsDeterminedByResponses : Density → Prop

  partialSummation : Approximation → Prop
  testedOnActualPhysicalSystems : Approximation → Prop
  predictsFiniteNuclearDensity : Approximation → Prop
  predictsAtomicShellOscillations : Approximation → Prop

/-- The physical ground-state system represented by one variational model. -/
structure HohenbergKohnGroundSystem
    (Potential : Type uPotential)
    (GroundState : Type uGroundState) where
  state : GroundState
  potential : Potential
  particleNumber : Nat

namespace DensityFunctionalFramework

variable
  {Potential : Type uPotential}
  {GroundState : Type uGroundState}
  {Density : Type uDensity}
  {Approximation : Type uApproximation}

/-- Compatibility API with actual real analyticity, not a freely assigned predicate. -/
def kernelAnalyticAt
    (_framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (kernel : Real -> Real) (momentum : Real) : Prop := AnalyticAt Real kernel momentum

/-- Pointwise order convergence at the selected finite scale, not equality
of the series sum with the physical energy-density readout. -/
def gradientExpansionStrictlyConvergesAtFiniteScale
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  ∀ position, (framework.gradientSeriesAt density position).ConvergesAt
    (framework.gradientExpansionScale density)

/-- Pointwise fixed-order asymptotics along the scale family. Neither the
position nor the truncation order is covered by a uniform error bound. -/
def gradientExpansionAsymptoticallyUseful
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  ∀ position, (framework.gradientSeriesAt density position).AsymptoticAtLargeScale

/-- Equations (59)-(64) identify the same shape, scaled observation point,
physical partial-energy density, and fourth-order truncation at every scale.
This identity carries no small-remainder or convergence assertion. -/
def ScaledGradientSeriesIdentificationAt
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  0 < framework.gradientExpansionScale density ∧
    framework.gradientDensityFamily density (framework.gradientExpansionScale density) = density ∧
      ∀ scale : Real, 0 < scale -> ∀ position : ElectronGasPosition,
        framework.equationSixtyThree.densityValueAt
            (framework.gradientDensityFamily density scale) (fun i => scale * position i) =
          framework.equationSixtyThree.densityValueAt density
            (fun i => framework.gradientExpansionScale density * position i) ∧
        (framework.gradientSeriesAt density position).valueAtScale scale =
          framework.equationSixtyThree.reducedGradientEnergyDensityAt
            (framework.gradientDensityFamily density scale) (fun i => scale * position i) ∧
        (framework.gradientSeriesAt density position).partialSum 4 scale =
          framework.equationSixtyThree.reducedGradientEnergyDensityAt
            (framework.gradientDensityFamily density scale) (fun i => scale * position i) -
          framework.equationSixtyThree.sixthOrderRemainderAt
            (framework.gradientDensityFamily density scale) (fun i => scale * position i) ∧
        (framework.gradientSeriesAt density position).coefficient 5 = 0

/-- The existing multi-paper truncation interface applied to actual local
gradient errors. Empirical assessment is caller-supplied and is not inferred
from the theoretical source calculation or its asymptotic expectation. -/
def gradientTruncationAssessmentContext
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) (position : ElectronGasPosition) (tolerance : Real)
    (empiricalAssessment : Nat -> Real -> Prop) :
    PhysicsLogic.Paradigm.EffectiveTheory.TruncationAssessmentContext Nat Real where
  calculationCompleteAt := fun order scale => order = 4 ∧
    framework.ScaledGradientSeriesIdentificationAt density ∧ 0 < scale
  remainderControlledAt := fun order scale => 0 < tolerance ∧
    |framework.equationSixtyThree.reducedGradientEnergyDensityAt
        (framework.gradientDensityFamily density scale) (fun i => scale * position i) -
      (framework.gradientSeriesAt density position).partialSum order scale| <
        tolerance / scale ^ order
  empiricallyAdequateAt := empiricalAssessment

theorem gradient_control_does_not_depend_on_the_empirical_assessment
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) (position : ElectronGasPosition) (tolerance scale : Real) (order : Nat)
    (first second : Nat -> Real -> Prop) :
    (framework.gradientTruncationAssessmentContext density position tolerance first).ControlledAt order scale ↔
      (framework.gradientTruncationAssessmentContext density position tolerance second).ControlledAt order scale :=
  Iff.rfl

/-!
Hohenberg and Kohn 1964, Part I, Sections 1-2: the density function is used as
the basic mathematical representative of a nondegenerate ground state. The
paper's footnote after equation (12) explicitly declines to claim that every
positive integer-normalized density is realized by an external potential.
The adapter therefore separates admissibility, actual representation, and
physical ground-state possibility.
-/

def toGroundStateRepresentationContext
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) :
    PhysicsLogic.Philosophy.Representation.MathematicalRepresentationContext
      Potential GroundState Density Nat where
  physicallyPossibleAt := fun state potential particleNumber =>
    framework.groundStateFor state potential ∧
      framework.positiveNormalizedDensity
        (framework.densityOf state) particleNumber
  mathematicallyAdmissibleAt :=
    framework.positiveNormalizedDensity
  representsAt := fun density state potential _particleNumber =>
    framework.groundStateFor state potential ∧
      density = framework.densityOf state

theorem ground_density_representation_is_sound
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (potential : Potential) (particleNumber : Nat) :
    framework.toGroundStateRepresentationContext.RepresentationSoundAt
      potential particleNumber := by
  intro density state admissible represents
  refine ⟨represents.1, ?_⟩
  simpa [represents.2] using admissible

theorem actual_ground_density_is_physically_sound_representation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential) (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (normalized :
      framework.positiveNormalizedDensity
        (framework.densityOf state) particleNumber) :
    framework.toGroundStateRepresentationContext
      |>.PhysicallySoundRepresentationAt
        (framework.densityOf state) state potential particleNumber :=
  PhysicsLogic.Philosophy.Representation.admissible_representation_yields_physical_possibility
    framework.toGroundStateRepresentationContext
      (framework.densityOf state) state potential particleNumber
        normalized ⟨ground, rfl⟩
          (framework.ground_density_representation_is_sound
            potential particleNumber)

def twoFermiMomentum
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Real :=
  2 * framework.fermiMomentum density

/--
Physical Review B869-B870, equation (81): the wave number carried by the
relative density gradient is parametrically smaller than the local Fermi
wave number. The qualitative << relation remains paper-local because the
paper states a scale hierarchy rather than a numerical cutoff.
-/
def firstGradientValidityConditionAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.parametricallySmallerThan
    (framework.densityGradientOverDensityWavenumber density)
    (framework.fermiMomentum density)

/--
Physical Review B869-B870, equation (82): the wave number for variation of
the density gradient is separately parametrically smaller than the local
Fermi wave number.
-/
def secondGradientValidityConditionAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.parametricallySmallerThan
    (framework.densityCurvatureOverGradientWavenumber density)
    (framework.fermiMomentum density)

/--
The two necessary gradient-expansion conditions in equations (81)-(82).
Neither one is folded into the phrase "slowly varying": the paper explicitly
requires both relative-gradient and gradient-curvature scale separation.
-/
def gradientValidityConditions
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.firstGradientValidityConditionAt density ∧
    framework.secondGradientValidityConditionAt density

theorem gradient_validity_retains_both_necessary_scale_conditions
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (validity : framework.gradientValidityConditions density) :
    framework.firstGradientValidityConditionAt density ∧
      framework.secondGradientValidityConditionAt density ∧
        framework.densityGradientOverDensityWavenumber density <
          framework.fermiMomentum density ∧
        framework.densityCurvatureOverGradientWavenumber density <
          framework.fermiMomentum density := by
  rcases validity with ⟨first, second⟩
  exact
    ⟨first, second,
      framework.parametricallySmallerThanImpliesStrictOrder
        _ _ first,
      framework.parametricallySmallerThanImpliesStrictOrder
        _ _ second⟩

/--
The dielectric constant introduced in equation (36). The paper defines this
readout from the dimensionless electronic polarizability rather than taking it
as an independent response datum.
-/
def electronicDielectricConstant
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (momentum : Real) : Real :=
  1 / (1 - framework.electronicPolarizability density momentum)

/--
Equation (35):
K(q) = (2 pi / q^2) (1 / alpha(q) - 1).

The two denominator obligations make the displayed source formula meaningful
without treating Lean's totalized division at zero as physical content.
-/
def kernelDeterminedByPolarizability
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  ∀ momentum,
    momentum ^ 2 ≠ 0 →
      framework.electronicPolarizability density momentum ≠ 0 →
        framework.exactMomentumKernel density momentum =
          (2 * Real.pi / momentum ^ 2) *
            (1 / framework.electronicPolarizability density momentum - 1)

/--
Equation (36):
epsilon(q) = 1 / (1 - alpha(q)).
-/
def EquationThirtySixDielectricFormulaAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  ∀ momentum,
    1 - framework.electronicPolarizability density momentum ≠ 0 →
      framework.electronicDielectricConstant density momentum =
        1 / (1 - framework.electronicPolarizability density momentum)

/--
Equation (37), obtained by rewriting equation (35) through equation (36):
K(q) = (2 pi / q^2) (1 / (epsilon(q) - 1)).

Besides the displayed equation-(37) denominators, the common-domain form
retains the equation-(35)/(36) denominator obligations needed for the
source's "equivalently" step.
-/
def EquationThirtySevenKernelFormulaAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  ∀ momentum,
    momentum ^ 2 ≠ 0 →
      framework.electronicPolarizability density momentum ≠ 0 →
        1 - framework.electronicPolarizability density momentum ≠ 0 →
          framework.electronicDielectricConstant density momentum - 1 ≠ 0 →
            framework.exactMomentumKernel density momentum =
              (2 * Real.pi / momentum ^ 2) *
                (1 /
                  (framework.electronicDielectricConstant density momentum -
                    1))

theorem dielectric_constant_obeys_equation_36
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) :
    framework.EquationThirtySixDielectricFormulaAt density := by
  intro momentum _
  rfl

theorem equations_35_and_36_yield_equation_37
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (equationThirtyFive :
      framework.kernelDeterminedByPolarizability density)
    (equationThirtySix :
      framework.EquationThirtySixDielectricFormulaAt density) :
    framework.EquationThirtySevenKernelFormulaAt density := by
  intro momentum momentumSquaredNonzero polarizabilityNonzero
    dielectricDefinitionDenominatorNonzero dielectricDenominatorNonzero
  rw [equationThirtyFive momentum momentumSquaredNonzero
    polarizabilityNonzero]
  rw [equationThirtySix momentum dielectricDefinitionDenominatorNonzero]
  rw [equationThirtySix momentum dielectricDefinitionDenominatorNonzero]
    at dielectricDenominatorNonzero
  field_simp [momentumSquaredNonzero, polarizabilityNonzero,
    dielectricDefinitionDenominatorNonzero]
  ring

/-- Positive momenta approaching zero, as in the q -> 0 source limits. -/
def positiveSmallMomentumFilter : Filter Real :=
  nhdsWithin 0 (Set.Ioi 0)

/-- A punctured momentum neighborhood for the q -> 2 k_F singularities. -/
def puncturedMomentumFilter (momentum : Real) : Filter Real :=
  nhdsWithin momentum ({momentum}ᶜ : Set Real)

/--
Equation (38):
alpha(q) = 1 + c2 q^2 + c4 q^4 + o(q^4) as q -> 0.
-/
def EquationThirtyEightPolarizabilitySmallMomentumExpansionAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  (∀ momentum,
    framework.electronicPolarizability density momentum =
      1 +
        framework.responseAsymptotics.secondPolarizabilityCoefficient
            density * momentum ^ 2 +
          framework.responseAsymptotics.fourthPolarizabilityCoefficient
              density * momentum ^ 4 +
            NearlyUniformResponseAsymptoticData.polarizabilitySmallMomentumRemainderAt
                framework.responseAsymptotics density momentum) ∧
    Filter.Tendsto
      (fun momentum =>
        NearlyUniformResponseAsymptoticData.polarizabilitySmallMomentumRemainderAt
              framework.responseAsymptotics density momentum /
          momentum ^ 4)
      positiveSmallMomentumFilter
      (nhds 0)

/--
Equation (39): the derivative of alpha(q) diverges to negative infinity at
q = 2 k_F. The punctured neighborhood retains the two-sided source limit.
-/
def EquationThirtyNinePolarizabilityDerivativeSingularityAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  Filter.Tendsto
    (fun momentum =>
      deriv (framework.electronicPolarizability density) momentum)
    (puncturedMomentumFilter (framework.twoFermiMomentum density))
    Filter.atBot

/--
Equation (40): alpha(q) is asymptotic to a nonzero constant divided by q^4
at large momentum.
-/
def EquationFortyPolarizabilityLargeMomentumAsymptoticAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.responseAsymptotics.polarizabilityLargeMomentumCoefficient
      density ≠ 0 ∧
    Filter.Tendsto
      (fun momentum =>
        momentum ^ 4 *
          framework.electronicPolarizability density momentum)
      Filter.atTop
      (nhds
        (NearlyUniformResponseAsymptoticData.polarizabilityLargeMomentumCoefficient
            framework.responseAsymptotics density))

/--
Equation (44), obtained from equation (35) and equation (38):
K(q) = 2 pi [-c2 + (c2^2 - c4) q^2 + o(q^2)] as q -> 0.
-/
def EquationFortyFourKernelSmallMomentumExpansionAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  (∀ momentum,
    framework.exactMomentumKernel density momentum =
      2 * Real.pi *
        (-framework.responseAsymptotics.secondPolarizabilityCoefficient
            density +
          (framework.responseAsymptotics.secondPolarizabilityCoefficient
                density ^ 2 -
              framework.responseAsymptotics.fourthPolarizabilityCoefficient
                density) * momentum ^ 2 +
            NearlyUniformResponseAsymptoticData.kernelSmallMomentumRemainderAt
                framework.responseAsymptotics density momentum)) ∧
    Filter.Tendsto
      (fun momentum =>
        NearlyUniformResponseAsymptoticData.kernelSmallMomentumRemainderAt
              framework.responseAsymptotics density momentum /
          momentum ^ 2)
      positiveSmallMomentumFilter
      (nhds 0)

/--
Equation (45): the exact kernel derivative diverges to positive infinity at
q = 2 k_F.
-/
def EquationFortyFiveKernelDerivativeSingularityAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  Filter.Tendsto
    (fun momentum =>
      deriv (framework.exactMomentumKernel density) momentum)
    (puncturedMomentumFilter (framework.twoFermiMomentum density))
    Filter.atTop

/--
Equation (46): K(q) is asymptotic to a nonzero constant times q^2 at large
momentum.
-/
def EquationFortySixKernelLargeMomentumAsymptoticAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.responseAsymptotics.kernelLargeMomentumCoefficient density ≠ 0 ∧
    Filter.Tendsto
      (fun momentum =>
        framework.exactMomentumKernel density momentum / momentum ^ 2)
      Filter.atTop
      (nhds
        (NearlyUniformResponseAsymptoticData.kernelLargeMomentumCoefficient
            framework.responseAsymptotics density))

/--
The perturbation n~(r) = n(r) - n0 used in equation (48). The uniform
reference value is kept separate from the reference density object so the
formula cannot replace n0 by an unrelated scalar.
-/
def EquationFortyEightDensityPerturbationAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (position : ElectronGasPosition) : Real :=
  framework.responseAsymptotics.densityValueAt density position -
    framework.responseAsymptotics.uniformReferenceDensityValueAt density

/-- The |grad n~(r)|^2 integrand displayed in equation (48). -/
def EquationFortyEightPerturbationGradientSquaredAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (position : ElectronGasPosition) : Real :=
  electronGasDotProduct
    (framework.responseAsymptotics.gradientAt
      (fun point =>
        framework.EquationFortyEightDensityPerturbationAt density point)
      position)
    (framework.responseAsymptotics.gradientAt
      (fun point =>
        framework.EquationFortyEightDensityPerturbationAt density point)
      position)

/--
Equation (47), read distributionally on every test function:
K(r) = 2 pi [-c2 + (c2^2 - c4) nabla^2 + ...] delta(r).
The radial kernel is the same exactPositionKernel later used by equation
(49); the embedding into distributions and the distributional Laplacian are
explicit imported mathematics.
-/
def EquationFortySevenPositionKernelDistributionFormulaAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  ∀ testFunction : ElectronGasTestFunction,
    framework.responseAsymptotics.radialKernelDistributionAt
        (framework.exactPositionKernel density) testFunction =
      2 * Real.pi *
        (-framework.responseAsymptotics.secondPolarizabilityCoefficient
              density *
            electronGasDiracDeltaAtOrigin testFunction +
          (framework.responseAsymptotics.secondPolarizabilityCoefficient
                density ^ 2 -
              framework.responseAsymptotics.fourthPolarizabilityCoefficient
                density) *
              framework.responseAsymptotics.distributionalLaplacian
                electronGasDiracDeltaAtOrigin testFunction +
            NearlyUniformResponseAsymptoticData.kernelDistributionHigherGradientRemainderAt
              framework.responseAsymptotics density testFunction)

/--
Equation (48):
G[n] = G[n0] + 2 pi [-c2 integral n~^2
  + (c2^2 - c4) integral |grad n~|^2 + ...].
The first conjunct retains that the selected reference density really has
the uniform value n0 at every position.
-/
def EquationFortyEightNearlyUniformGradientFunctionalFormulaAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  (∀ position,
    framework.responseAsymptotics.densityValueAt
        (framework.responseAsymptotics.uniformReferenceDensityAt density)
        position =
      framework.responseAsymptotics.uniformReferenceDensityValueAt density) ∧
    framework.residualFunctional density =
      framework.residualFunctional
          (framework.responseAsymptotics.uniformReferenceDensityAt density) +
        2 * Real.pi *
          (-framework.responseAsymptotics.secondPolarizabilityCoefficient
                density *
              framework.responseAsymptotics.spatialIntegral
                (fun position =>
                  framework.EquationFortyEightDensityPerturbationAt
                      density position ^ 2) +
            (framework.responseAsymptotics.secondPolarizabilityCoefficient
                  density ^ 2 -
                framework.responseAsymptotics.fourthPolarizabilityCoefficient
                  density) *
                framework.responseAsymptotics.spatialIntegral
                  (fun position =>
                    framework.EquationFortyEightPerturbationGradientSquaredAt
                      density position) +
              framework.responseAsymptotics.functionalHigherGradientRemainderAt
                density)

def polarizabilityNonanalyticAtTwoFermiMomentum
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.EquationThirtyNinePolarizabilityDerivativeSingularityAt density ∧
    ¬framework.kernelAnalyticAt
      (framework.electronicPolarizability density)
      (framework.twoFermiMomentum density)

theorem polarizability_derivative_singularity_derives_actual_nonanalyticity
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density)
    (singular : framework.EquationThirtyNinePolarizabilityDerivativeSingularityAt density) :
    framework.polarizabilityNonanalyticAtTwoFermiMomentum density :=
  ⟨singular, ResponseKernel.negative_derivative_divergence_excludes_analyticity
    (framework.electronicPolarizability density) (framework.twoFermiMomentum density) singular⟩

/--
Equations (38)-(40) retain the small-momentum series, the 2 k_F derivative
singularity, and the large-momentum decay as one source block.
-/
def PolarizabilityResponseAsymptoticStructureAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.EquationThirtyEightPolarizabilitySmallMomentumExpansionAt
      density ∧
    framework.EquationThirtyNinePolarizabilityDerivativeSingularityAt density ∧
      framework.EquationFortyPolarizabilityLargeMomentumAsymptoticAt density


/--
The position-space profile displayed in equation (49). Its Fourier derivation
remains an explicit input; its asymptotic meaning is the scaled additive
condition in ResponseKernel.FriedelTailAt.
-/
def friedelProfile
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (amplitude phase radius : Real) : Real :=
  ResponseKernel.friedelProfile (framework.twoFermiMomentum density) amplitude phase radius

def HasFriedelTail
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (positionKernel : Real → Real) : Prop :=
  ∃ amplitude phase,
    ResponseKernel.FriedelTailAt positionKernel (framework.twoFermiMomentum density) amplitude phase

def kernelHasTwoFermiMomentumNonanalyticity
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.EquationFortyFiveKernelDerivativeSingularityAt density ∧
    ¬framework.kernelAnalyticAt
      (framework.exactMomentumKernel density)
      (framework.twoFermiMomentum density)

theorem kernel_derivative_singularity_derives_actual_nonanalyticity
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density)
    (singular : framework.EquationFortyFiveKernelDerivativeSingularityAt density) :
    framework.kernelHasTwoFermiMomentumNonanalyticity density :=
  ⟨singular, ResponseKernel.positive_derivative_divergence_excludes_analyticity
    (framework.exactMomentumKernel density) (framework.twoFermiMomentum density) singular⟩

/--
Equations (44)-(46) retain the small-momentum kernel series, the inherited
2 k_F singularity, and the large-momentum growth as one source block.
-/
def KernelResponseAsymptoticStructureAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.EquationFortyFourKernelSmallMomentumExpansionAt density ∧
    framework.EquationFortyFiveKernelDerivativeSingularityAt density ∧
      framework.EquationFortySixKernelLargeMomentumAsymptoticAt density

def producesFriedelOscillations
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.HasFriedelTail density
    (framework.exactPositionKernel density)

def analyticMomentumKernel
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density) : Prop :=
  framework.kernelAnalyticAt
    (framework.finiteGradientMomentumKernel approximation density)
    (framework.twoFermiMomentum density)

/--
To capture the Friedel structure, an approximation must retain both the
nonanalytic momentum-space feature at `2 k_F` and an oscillatory inverse-cube
position-space tail.
-/
def capturesFriedelOscillations
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density) : Prop :=
  (¬framework.analyticMomentumKernel approximation density) ∧
    framework.HasFriedelTail density
      (framework.finiteGradientPositionKernel approximation density)

def FiniteGradientMissesFriedelOscillations
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density) : Prop :=
  framework.kernelHasTwoFermiMomentumNonanalyticity density ∧
    framework.producesFriedelOscillations density ∧
      ¬framework.capturesFriedelOscillations approximation density

def InternalEnergy
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) : Real :=
  framework.kineticEnergy state +
    framework.coulombRepulsionEnergy state

def StateEnergyUnder
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (potential : Potential) (state : GroundState) : Real :=
  framework.potentialEnergy potential (framework.densityOf state) +
    framework.InternalEnergy state

def GroundStateEnergyAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential) : Prop :=
  framework.StateEnergyUnder potential state =
    framework.groundEnergy potential

def TotalEnergyFunctional
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (potential : Potential) (density : Density) : Real :=
  framework.potentialEnergy potential density +
    framework.universalFunctional density

/--
The Part II response expansion gives the value of the residual universal
functional `G[n]` for a density in the nearly uniform regime.
-/
def exactNearlyUniformFunctionalExpansion
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.residualFunctional density =
    framework.nearlyUniformExpansionValue density

/--
The Part III gradient construction gives the value of `G[n]` in the slowly
varying regime. Its existence remains an explicit paper assumption.
-/
def gradientExpansionObtained
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.residualFunctional density =
    framework.slowlyVaryingGradientExpansionValue density

/--
Equation (63), together with equation (64)'s integration of the
divergence-reduced local energy density. The local formula retains the four
independent second- and fourth-order scalar structures before the global
slowlyVaryingGradientExpansionValue can be used.
-/
def EquationSixtyThreeGradientExpansionFormulaAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  EquationSixtyThreeLocalGradientEnergyDensityFormulaAt
      framework.equationSixtyThree density ∧
    framework.slowlyVaryingGradientExpansionValue density =
      framework.equationSixtyThree.spatialIntegral
        (fun position =>
          framework.equationSixtyThree.reducedGradientEnergyDensityAt
            density position)

/--
Equation (83), together with equation (64)'s passage from a local residual
energy density to G[n]. The local equality exposes the symmetric
half-displacements; the second conjunct prevents the global
partialSummationValue from floating free of that local formula.
-/
def EquationEightyThreePartialSummationFormulaAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density) : Prop :=
  EquationEightyThreeLocalEnergyDensityFormulaAt
      framework.equationEightyThree approximation density ∧
    framework.partialSummationValue approximation density =
      framework.equationEightyThree.spatialIntegral
        (fun position =>
          framework.equationEightyThree.resummedResidualEnergyDensityAt
            approximation density position)

/--
Equation (83) as the paper's proposed partial-summation formula for every
density. Keeping this proposition separate lets the route derive the formula
before specializing it to the two limits used for the exactness comparison.
-/
def EquationEightyThreePartialSummationFormula
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) : Prop :=
  ∀ density,
    framework.EquationEightyThreePartialSummationFormulaAt
      approximation density

/--
The two displayed formulas in the proposed partial summation: equation (84)
fixes the kernel used inside equation (83), while equation (83) fixes the
local and integrated residual-energy readouts for every density.
-/
def EquationsEightyThreeAndEightyFourPartialSummationFormula
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) : Prop :=
  EquationEightyFourLocalDensityKernelFormula
      framework.equationEightyThree ∧
    framework.EquationEightyThreePartialSummationFormula approximation

/--
Equation (83) is exact in the nearly uniform limit when its value equals the
same residual universal functional `G[n]`.
-/
def partialSummationExactForNearlyUniformLimit
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density) : Prop :=
  framework.partialSummationValue approximation density =
    framework.residualFunctional density

/--
Equation (83) is exact in the slowly varying limit by the same value-level
criterion. The separate predicates preserve the two distinct regimes.
-/
def partialSummationExactForSlowlyVaryingLimit
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density) : Prop :=
  framework.partialSummationValue approximation density =
    framework.residualFunctional density

def DensityRepresentableAtParticleNumber
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (particleNumber : Nat) : Prop :=
  ∃ state potential,
    framework.groundStateFor state potential ∧
      framework.nondegenerateGroundStateFor state potential ∧
      framework.densityOf state = density ∧
      framework.particleNumber density = particleNumber

/--
The stronger representability statement left unresolved in footnote 12:
positivity and normalization at an integer particle number would suffice to
realize every candidate density as a ground-state density.
-/
def PositiveNormalizationEntailsGroundStateRepresentability
    {CandidateDensity : Type uDensity}
    (positiveNormalized : CandidateDensity → Nat → Prop)
    (representableAtParticleNumber :
      CandidateDensity → Nat → Prop) : Prop :=
  ∀ density particleNumber,
    positiveNormalized density particleNumber →
      representableAtParticleNumber density particleNumber

/--
The positive local statement in footnote 12: densities in the declared
first-order perturbative neighborhood of a normalized uniform density can be
realized by an external potential to that same perturbative order.
-/
def FirstOrderPerturbativeRealizabilityAt
    {CandidateDensity : Type uDensity}
    (firstOrderPerturbationAt : CandidateDensity → Nat → Prop)
    (realizableToFirstOrderAt : CandidateDensity → Nat → Prop)
    (particleNumber : Nat) : Prop :=
  ∀ density,
    firstOrderPerturbationAt density particleNumber →
      realizableToFirstOrderAt density particleNumber

/--
The stronger generic claim that the authors say they believe, while excluding
pathological densities. It is exact ground-state representability, not merely
first-order external realizability.
-/
def GenericNonpathologicalRepresentabilityAt
    {CandidateDensity : Type uDensity}
    (positiveNormalized : CandidateDensity → Nat → Prop)
    (nonpathological : CandidateDensity → Prop)
    (representableAtParticleNumber :
      CandidateDensity → Nat → Prop)
    (particleNumber : Nat) : Prop :=
  ∀ density,
    positiveNormalized density particleNumber →
      nonpathological density →
        representableAtParticleNumber density particleNumber

def FirstOrderUniformPerturbationRealizabilityAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) : Prop :=
  FirstOrderPerturbativeRealizabilityAt
    framework.firstOrderPerturbationOfNormalizedUniformDensityAt
    framework.externallyRealizableToFirstOrderAt particleNumber

def GenericNonpathologicalGroundStateRepresentabilityAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) : Prop :=
  GenericNonpathologicalRepresentabilityAt
    framework.positiveNormalizedDensity
    framework.nonpathologicalDensity
    framework.DensityRepresentableAtParticleNumber particleNumber

/--
The first-order statement is deliberately scoped to the perturbative
neighborhood named in footnote 12.
-/
theorem first_order_uniform_perturbation_realizability_retains_scope
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat)
    (firstOrder :
      framework.FirstOrderUniformPerturbationRealizabilityAt
        particleNumber)
    (density : Density)
    (perturbative :
      framework.firstOrderPerturbationOfNormalizedUniformDensityAt
        density particleNumber) :
    framework.externallyRealizableToFirstOrderAt
      density particleNumber :=
  firstOrder density perturbative

/--
The broader expectation retains both qualifications: positive normalization
and exclusion of pathological densities.
-/
theorem generic_nonpathological_representability_retains_scope
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat)
    (generic :
      framework.GenericNonpathologicalGroundStateRepresentabilityAt
        particleNumber)
    (density : Density)
    (positive :
      framework.positiveNormalizedDensity density particleNumber)
    (nonpathological : framework.nonpathologicalDensity density) :
    framework.DensityRepresentableAtParticleNumber
      density particleNumber :=
  generic density positive nonpathological

/--
The exact conclusion of the paper's density variational principle: the
correct density attains the physical ground-state energy, and no density in
the paper's representable fixed-particle-number domain has lower energy.
-/
def GroundDensityVariationalPrinciple
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat) : Prop :=
  framework.TotalEnergyFunctional
      potential (framework.densityOf correct) =
      framework.groundEnergy potential ∧
    ∀ candidateDensity,
      framework.DensityRepresentableAtParticleNumber
          candidateDensity particleNumber →
        framework.TotalEnergyFunctional
            potential (framework.densityOf correct) ≤
          framework.TotalEnergyFunctional potential candidateDensity

def NondegenerateGroundStateAtParticleNumber
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (particleNumber : Nat) : Prop :=
  ∃ potential,
    framework.groundStateFor state potential ∧
      framework.nondegenerateGroundStateFor state potential ∧
      framework.particleNumber (framework.densityOf state) =
        particleNumber

def GroundStateEnergyEquation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ state potential,
    framework.groundStateFor state potential →
      framework.StateEnergyUnder potential state =
        framework.groundEnergy potential

def PotentialEnergyDifferenceEquation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ first second density,
    framework.potentialEnergy first density =
      framework.potentialEnergy second density +
        framework.potentialDifferenceIntegral first second density

/--
The strict ground-state variational principle used in equations (6)-(7).
Nondegeneracy and a distinct physical-state label make the ordinary variational
bound strict within the fixed-particle-number sector. Literal inequality of
unrestricted wavefunction representatives is insufficient because of phase.
-/
def StrictNondegenerateVariationalPrinciple
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ correct candidate potential,
    framework.groundStateFor correct potential →
      framework.nondegenerateGroundStateFor correct potential →
        framework.particleNumber (framework.densityOf correct) =
            framework.particleNumber (framework.densityOf candidate) →
          correct ≠ candidate →
            framework.groundEnergy potential <
              framework.StateEnergyUnder potential candidate

def PotentialDifferenceAntisymmetry
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ first second density,
    framework.potentialDifferenceIntegral first second density =
      -framework.potentialDifferenceIntegral second first density

def NonconstantPotentialsGiveDistinctGroundStates
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ left right leftPotential rightPotential,
    framework.groundStateFor left leftPotential →
      framework.groundStateFor right rightPotential →
        ¬framework.potentialsDifferOnlyByConstant
          leftPotential rightPotential →
          left ≠ right

def ConstantShiftPreservesGroundStates
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ state first second,
    framework.groundStateFor state first →
      framework.potentialsDifferOnlyByConstant first second →
        framework.groundStateFor state second

/-- Exact equality of the chosen state labels, not a claim that all normalized
wavefunctions in a one-dimensional eigenspace are equal. The finite consumer's
global-phase orbit and sign-change control test this representation boundary. -/
def NondegenerateGroundStateUniqueness
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ correct candidate potential,
    framework.groundStateFor correct potential →
      framework.nondegenerateGroundStateFor correct potential →
        framework.groundStateFor candidate potential →
          correct = candidate

/--
The universal functional is the expectation of the fixed kinetic operator
plus the mutual Coulomb-repulsion operator. Neither term takes the external
potential as an argument; only the ground state selected by that potential
changes.
-/
def UniversalFunctionalConstruction
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ state potential,
    framework.groundStateFor state potential →
      framework.nondegenerateGroundStateFor state potential →
        framework.universalFunctional (framework.densityOf state) =
          framework.InternalEnergy state

/--
The selected fixed-particle-number form used by theorem II. The paper later
notes that particle number is itself a functional of the density; this route
does not silently promote one selected sector to every sector.
-/
def UniversalFunctionalConstructionAtParticleNumber
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) : Prop :=
  ∀ state potential,
    framework.groundStateFor state potential →
      framework.nondegenerateGroundStateFor state potential →
        framework.particleNumber (framework.densityOf state) =
            particleNumber →
          framework.universalFunctional (framework.densityOf state) =
            framework.InternalEnergy state

/-- Ordinary wavefunction variational principle at fixed particle number. -/
def WavefunctionVariationalPrinciple
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ correct candidate potential,
    framework.groundStateFor correct potential →
      framework.particleNumber (framework.densityOf correct) =
        framework.particleNumber (framework.densityOf candidate) →
      framework.StateEnergyUnder potential correct ≤
        framework.StateEnergyUnder potential candidate

def UniversalHartreeDecomposition
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ density,
    framework.universalFunctional density =
      framework.hartreeEnergy density +
        framework.residualFunctional density

/-- Exact output of the almost-constant-density expansion, equations (24)-(35). -/
def NearlyUniformResponseCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.nearlyUniformDensity density →
    framework.zeroMeanDensityPerturbation density →
      framework.exactUniformGasResponseData density →
        framework.exactNearlyUniformFunctionalExpansion density ∧
          framework.kernelDeterminedByPolarizability density

/--
The paper's equation-(35) comparison transfers equations (38)-(40) to the
kernel behavior displayed in equations (44)-(46). The Fourier and asymptotic
analysis is retained as an explicit paper-local calculation contract.
-/
def KernelResponseAsymptoticCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.kernelDeterminedByPolarizability density →
    framework.PolarizabilityResponseAsymptoticStructureAt density →
      framework.KernelResponseAsymptoticStructureAt density

/--
The power-series kernel block produces equations (47)-(48): a distributional
position-space kernel and the corresponding nearly uniform gradient
functional. The Fourier/distributional manipulation and integration by parts
remain an explicit paper-local calculation contract.
-/
def PositionSpaceGradientExpansionCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.KernelResponseAsymptoticStructureAt density →
    framework.EquationFortySevenPositionKernelDistributionFormulaAt density ∧
      framework.EquationFortyEightNearlyUniformGradientFunctionalFormulaAt
        density

/-- Exact relation from polarizability singularity to the Friedel tail. -/
def FriedelOscillationCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.kernelDeterminedByPolarizability density →
    framework.polarizabilityNonanalyticAtTwoFermiMomentum density →
      framework.KernelResponseAsymptoticStructureAt density →
        framework.producesFriedelOscillations density

/-- The finite gradient construction supplies a polynomial in q^2;
its actual analyticity is derived rather than supplied as a label. -/
def FiniteGradientAnalyticityCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) : Prop :=
  ∀ approximation density,
    framework.finiteGradientApproximation approximation →
      ResponseKernel.FiniteIsotropicGradientKernelAt
        (framework.finiteGradientMomentumKernel approximation density)

/--
The paper assumes, rather than generally proves, the slowly varying gradient
expansion and reduces it using rotational invariance and divergence freedom.
-/
def SlowlyVaryingGradientCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.slowlyVaryingDensity density →
    framework.gradientExpansionAssumed density →
      framework.rotationallyInvariantEnergyDensity density →
        framework.divergenceEquivalentEnergyDensities density →
          framework.EquationSixtyThreeGradientExpansionFormulaAt density ∧
            (framework.EquationSixtyThreeGradientExpansionFormulaAt density →
              framework.gradientExpansionObtained density) ∧
            framework.ScaledGradientSeriesIdentificationAt density

/-- Matching to uniform-gas response functions fixes the gradient coefficients. -/
def GradientResponseMatchingCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.gradientExpansionObtained density →
    framework.uniformLinearAndNonlinearResponseData density →
      framework.gradientValidityConditions density →
        framework.gradientCoefficientsDeterminedByResponses density

/-- Author-qualified expectation that the nonconvergent series is asymptotic. -/
def GradientAsymptoticExpectation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) : Prop :=
  framework.slowlyVaryingDensity density →
    framework.gradientExpansionAssumed density →
      framework.gradientValidityConditions density →
        framework.gradientExpansionAsymptoticallyUseful density

/-- Deferred calculation contract for the partial summation in equation (83). -/
def PartialSummationCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (nearlyUniform slowlyVarying : Density) : Prop :=
  framework.partialSummation approximation →
    framework.exactNearlyUniformFunctionalExpansion nearlyUniform →
      framework.gradientExpansionObtained slowlyVarying →
        framework.EquationsEightyThreeAndEightyFourPartialSummationFormula
            approximation ∧
          (framework.EquationsEightyThreeAndEightyFourPartialSummationFormula
              approximation →
            framework.partialSummationExactForNearlyUniformLimit
                approximation nearlyUniform ∧
              framework.partialSummationExactForSlowlyVaryingLimit
                approximation slowlyVarying)

/-- Paper calculation behind the two stated atomic predictions. -/
def PartialSummationAtomicPredictionCalculation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) : Prop :=
  framework.partialSummation approximation →
    framework.predictsFiniteNuclearDensity approximation ∧
      framework.predictsAtomicShellOscillations approximation

/-- Only the physical data used in the exact density-determination argument.
This projection does not invent values for the omitted approximation fields. -/
def toGroundStateComparison
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation) :
    GroundStateComparison Potential GroundState Density where
  densityOf := framework.densityOf
  particleNumber := framework.particleNumber
  groundEnergy := framework.groundEnergy
  kineticEnergy := framework.kineticEnergy
  coulombRepulsionEnergy := framework.coulombRepulsionEnergy
  potentialEnergy := framework.potentialEnergy
  potentialDifferenceIntegral := framework.potentialDifferenceIntegral
  groundStateFor := framework.groundStateFor
  nondegenerateGroundStateFor := framework.nondegenerateGroundStateFor
  potentialsDifferOnlyByConstant := framework.potentialsDifferOnlyByConstant

/-- The smaller argument has exactly the original energy, domain and source
premises; the public paper definitions are retained for existing clients. -/
theorem comparison_core_preserves_exact_source_conditions
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation) :
    (∀ potential state, framework.toGroundStateComparison.StateEnergyUnder potential state =
      framework.StateEnergyUnder potential state) ∧
    (framework.toGroundStateComparison.GroundStateEnergyEquation ↔ framework.GroundStateEnergyEquation) ∧
    (framework.toGroundStateComparison.PotentialEnergyDifferenceEquation ↔ framework.PotentialEnergyDifferenceEquation) ∧
    (framework.toGroundStateComparison.StrictNondegenerateVariationalPrinciple ↔ framework.StrictNondegenerateVariationalPrinciple) ∧
    (framework.toGroundStateComparison.NonconstantPotentialsGiveDistinctGroundStates ↔ framework.NonconstantPotentialsGiveDistinctGroundStates) ∧
    (framework.toGroundStateComparison.ConstantShiftPreservesGroundStates ↔ framework.ConstantShiftPreservesGroundStates) ∧
    (framework.toGroundStateComparison.NondegenerateGroundStateUniqueness ↔ framework.NondegenerateGroundStateUniqueness) ∧
    (∀ state number, framework.toGroundStateComparison.NondegenerateGroundStateAtParticleNumber state number ↔
      framework.NondegenerateGroundStateAtParticleNumber state number) :=
  ⟨fun _ _ => rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Hohenberg-Kohn theorem I in the paper's nondegenerate scope. -/
theorem potential_difference_integral_is_antisymmetric
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation) :
    framework.PotentialDifferenceAntisymmetry :=
  framework.toGroundStateComparison.potential_difference_integral_is_antisymmetric differenceEquation

theorem strict_variational_inequalities_for_common_density
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (left right : GroundState)
    (leftPotential rightPotential : Potential)
    (leftGround : framework.groundStateFor left leftPotential)
    (leftNondegenerate :
      framework.nondegenerateGroundStateFor left leftPotential)
    (rightGround : framework.groundStateFor right rightPotential)
    (rightNondegenerate :
      framework.nondegenerateGroundStateFor right rightPotential)
    (distinct : left ≠ right)
    (sameDensity : framework.densityOf left = framework.densityOf right)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation)
    (strictVariational :
      framework.StrictNondegenerateVariationalPrinciple) :
    framework.groundEnergy rightPotential <
        framework.groundEnergy leftPotential +
          framework.potentialDifferenceIntegral
            rightPotential leftPotential (framework.densityOf left) ∧
      framework.groundEnergy leftPotential <
        framework.groundEnergy rightPotential +
          framework.potentialDifferenceIntegral
            leftPotential rightPotential (framework.densityOf right) :=
  framework.toGroundStateComparison.strict_variational_inequalities_for_common_density
    left right leftPotential rightPotential leftGround leftNondegenerate rightGround rightNondegenerate
    distinct sameDensity groundEnergyEquation differenceEquation strictVariational

theorem same_density_forces_potentials_to_differ_only_by_constant
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (left right : GroundState)
    (leftPotential rightPotential : Potential)
    (leftGround : framework.groundStateFor left leftPotential)
    (leftNondegenerate :
      framework.nondegenerateGroundStateFor left leftPotential)
    (rightGround : framework.groundStateFor right rightPotential)
    (rightNondegenerate :
      framework.nondegenerateGroundStateFor right rightPotential)
    (sameDensity : framework.densityOf left = framework.densityOf right)
    (distinctForNonconstant :
      framework.NonconstantPotentialsGiveDistinctGroundStates)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation)
    (strictVariational :
      framework.StrictNondegenerateVariationalPrinciple) :
    framework.potentialsDifferOnlyByConstant
      leftPotential rightPotential :=
  framework.toGroundStateComparison.same_density_forces_potentials_to_differ_only_by_constant
    left right leftPotential rightPotential leftGround leftNondegenerate rightGround rightNondegenerate
    sameDensity distinctForNonconstant groundEnergyEquation differenceEquation strictVariational

theorem same_density_determines_nondegenerate_ground_state
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (left right : GroundState) (particleNumber : Nat)
    (leftAdmissible :
      framework.NondegenerateGroundStateAtParticleNumber
        left particleNumber)
    (rightAdmissible :
      framework.NondegenerateGroundStateAtParticleNumber
        right particleNumber)
    (sameDensity : framework.densityOf left = framework.densityOf right)
    (distinctForNonconstant :
      framework.NonconstantPotentialsGiveDistinctGroundStates)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation)
    (strictVariational :
      framework.StrictNondegenerateVariationalPrinciple)
    (constantShiftPreserves :
      framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique :
      framework.NondegenerateGroundStateUniqueness) :
    left = right :=
  framework.toGroundStateComparison.same_density_determines_nondegenerate_ground_state
    left right particleNumber leftAdmissible rightAdmissible sameDensity distinctForNonconstant
    groundEnergyEquation differenceEquation strictVariational constantShiftPreserves nondegenerateUnique

def toGroundDensityReductionContext
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) :
    RealizationContext GroundState Density GroundState where
  realizes := fun state density =>
    framework.NondegenerateGroundStateAtParticleNumber
        state particleNumber ∧
      framework.densityOf state = density
  microSupports := fun state behavior => state = behavior
  macroExhibits := fun density state =>
    framework.NondegenerateGroundStateAtParticleNumber
        state particleNumber ∧
      framework.densityOf state = density

theorem ground_density_realization_has_derivation_bridge
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) :
    (framework.toGroundDensityReductionContext particleNumber).DerivationBridge := by
  intro state density behavior realizes supports
  rcases supports with rfl
  exact realizes

theorem nondegenerate_density_uniqueness_realizes_strict_microreduction
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState) (particleNumber : Nat)
    (selectedAdmissible :
      framework.NondegenerateGroundStateAtParticleNumber
        selectedState particleNumber)
    (distinctForNonconstant :
      framework.NonconstantPotentialsGiveDistinctGroundStates)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation)
    (strictVariational :
      framework.StrictNondegenerateVariationalPrinciple)
    (constantShiftPreserves :
      framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique :
      framework.NondegenerateGroundStateUniqueness) :
    StrictMicroreductionAt
      (framework.toGroundDensityReductionContext particleNumber)
      (framework.densityOf selectedState) selectedState := by
  let context := framework.toGroundDensityReductionContext particleNumber
  have selectedRealizes :
      context.realizes selectedState (framework.densityOf selectedState) :=
    ⟨selectedAdmissible, rfl⟩
  have onlySelected :
      ∀ candidate,
        context.realizes candidate (framework.densityOf selectedState) →
          candidate = selectedState := by
    intro candidate candidateRealizes
    exact
      framework.same_density_determines_nondegenerate_ground_state
        candidate selectedState particleNumber candidateRealizes.1
          selectedAdmissible candidateRealizes.2 distinctForNonconstant
            groundEnergyEquation differenceEquation strictVariational
              constantShiftPreserves nondegenerateUnique
  have derivation : context.DerivationBridge :=
    framework.ground_density_realization_has_derivation_bridge particleNumber
  exact
    ⟨⟨derivation, ⟨selectedState, selectedRealizes⟩,
        fun candidate realizes => onlySelected candidate realizes⟩,
      ⟨selectedState, selectedRealizes, onlySelected⟩⟩

/--
Raw source premises interpreting the 1964 density-minimum token. The selected
nondegenerate ground-state setup, ground-energy identity, universal-functional
construction, and wavefunction variational principle remain separate
contracts; no established shared minimum is stored here.
-/
def HohenbergKohnGroundDensityDerivationObtains
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    HohenbergKohnGroundDensityDerivation -> Prop
  | .universalFunctionalAndWavefunctionVariationalPrinciple =>
      framework.groundStateFor correct potential ∧
        framework.nondegenerateGroundStateFor correct potential ∧
          framework.particleNumber (framework.densityOf correct) =
              particleNumber ∧
            framework.GroundStateEnergyEquation ∧
              framework.UniversalFunctionalConstruction ∧
                framework.WavefunctionVariationalPrinciple

def toSharedDensityFunctionalContext
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat) :
    PhysicsLogic.Framework.DensityFunctionalContext
      Potential GroundState Density where
  selectedState := selectedState
  selectedPotential := selectedPotential
  selectedParticleNumber := selectedParticleNumber
  densityOf := framework.densityOf
  particleNumber := framework.particleNumber
  groundStateAt := fun state potential particleNumber =>
    framework.groundStateFor state potential ∧
      framework.nondegenerateGroundStateFor state potential ∧
        framework.particleNumber (framework.densityOf state) =
          particleNumber
  admissibleDensityAt :=
    framework.DensityRepresentableAtParticleNumber
  externalPotentialEnergy := framework.potentialEnergy
  universalInternalEnergy := framework.universalFunctional
  physicalGroundEnergy := framework.groundEnergy

/-- The exact shared model selected by the 1964 variational route. -/
def sharedGroundDensityModel
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    PhysicsLogic.Framework.GroundDensityModel
      Potential GroundState Density :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber).selectedModel

/-- The named paper model retains every shared route-used semantic component. -/
theorem shared_ground_density_model_retains_exact_semantics
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.SelectedGroundDensitySemanticsAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) :=
  rfl

/--
The paper-local premises needed to ground the shared model before using the
energy-attainment or minimum conclusion of the 1964 variational theorem.
-/
def SharedGroundDensityGroundingSetup
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) : Prop :=
  framework.groundStateFor state potential ∧
    framework.nondegenerateGroundStateFor state potential ∧
      framework.particleNumber (framework.densityOf state) = particleNumber ∧
        framework.DensityRepresentableAtParticleNumber
          (framework.densityOf state) particleNumber

theorem paper_setup_realizes_shared_selected_ground_density_setup
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        state potential particleNumber) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.SelectedGroundDensitySetupAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) := by
  rcases groundingSetup with
    ⟨ground, nondegenerate, fixedParticleNumber, admissible⟩
  exact
    ⟨framework.shared_ground_density_model_retains_exact_semantics
        state potential particleNumber,
      ⟨⟨ground, nondegenerate, fixedParticleNumber⟩,
        rfl, fixedParticleNumber, admissible⟩⟩

/-- Paper-local realization of every shared variational claim. -/
def SharedVariationalClaimAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (model :
      PhysicsLogic.Framework.GroundDensityModel
        Potential GroundState Density) :
    PhysicsLogic.Framework.GroundDensityVariationalClaim → Prop
  | claim =>
      (framework.toSharedDensityFunctionalContext
        selectedState selectedPotential selectedParticleNumber)
        |>.ClaimHoldsAt model claim

/--
The 1964 framework is the theory object, while the represented world records
the nondegenerate ground state, external potential, and fixed particle number.
-/
def toGroundDensityInterpretation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat) :
    PhysicsLogic.Framework.GroundDensityInterpretation
      (DensityFunctionalFramework
        Potential GroundState Density Approximation)
      (HohenbergKohnGroundSystem Potential GroundState)
      Potential GroundState Density where
  theoryUsesGroundDensityModel := fun theory _model =>
    theory = framework
  groundDensityModelRepresentsWorld := fun model world =>
    model.state = world.state ∧
      model.potential = world.potential ∧
        model.particleNumber = world.particleNumber ∧
          ((framework.toSharedDensityFunctionalContext
            selectedState selectedPotential selectedParticleNumber)
            |>.GroundDensitySetupAt model)
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.SharedVariationalClaimAt
        selectedState selectedPotential selectedParticleNumber model claim
  physicalClaim := fun world model claim =>
    model.state = world.state ∧
      model.potential = world.potential ∧
        model.particleNumber = world.particleNumber ∧
          framework.SharedVariationalClaimAt
            selectedState selectedPotential selectedParticleNumber model claim

def toDeterminationContext
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) :
    PhysicsLogic.Philosophy.Determination.DeterminationContext
      GroundState Density Nat where
  reduce := framework.densityOf
  admissible :=
    framework.NondegenerateGroundStateAtParticleNumber

theorem nondegenerate_density_uniqueness_realizes_restricted_determination
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat)
    (selectedState : GroundState)
    (selectedAdmissible :
      framework.NondegenerateGroundStateAtParticleNumber
        selectedState particleNumber)
    (distinctForNonconstant :
      framework.NonconstantPotentialsGiveDistinctGroundStates)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation)
    (strictVariational :
      framework.StrictNondegenerateVariationalPrinciple)
    (constantShiftPreserves :
      framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique :
      framework.NondegenerateGroundStateUniqueness) :
    PhysicsLogic.Philosophy.Determination.DeterminationContext.ReducedDeterminesFullAt
      framework.toDeterminationContext particleNumber := by
  constructor
  · exact ⟨selectedState, selectedAdmissible⟩
  · intro left right leftAdmissible rightAdmissible sameDensity
    exact
      framework.same_density_determines_nondegenerate_ground_state
        left right particleNumber leftAdmissible rightAdmissible sameDensity
          distinctForNonconstant groundEnergyEquation differenceEquation
            strictVariational constantShiftPreserves nondegenerateUnique

/--
The exact ground-state theorem is the equality special case of determination
up to equivalence. The paper's separate potential conclusion remains
uniqueness only modulo an additive constant.
-/
def toEqualityQualifiedDeterminationContext
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation) :
    PhysicsLogic.Philosophy.Determination.EquivalenceQualifiedDeterminationContext
      GroundState Density Nat :=
  framework.toDeterminationContext.toEqualityQualifiedContext

theorem nondegenerate_density_uniqueness_realizes_equality_qualified_determination
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat)
    (selectedState : GroundState)
    (selectedAdmissible :
      framework.NondegenerateGroundStateAtParticleNumber
        selectedState particleNumber)
    (distinctForNonconstant :
      framework.NonconstantPotentialsGiveDistinctGroundStates)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation :
      framework.PotentialEnergyDifferenceEquation)
    (strictVariational :
      framework.StrictNondegenerateVariationalPrinciple)
    (constantShiftPreserves :
      framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique :
      framework.NondegenerateGroundStateUniqueness) :
    framework.toEqualityQualifiedDeterminationContext
      |>.ReducedClassifiesFullUpToAt particleNumber := by
  apply
    PhysicsLogic.Philosophy.Determination.exact_determination_realizes_equality_qualified_classification
        framework.toDeterminationContext particleNumber
  exact
    framework.nondegenerate_density_uniqueness_realizes_restricted_determination
      particleNumber selectedState selectedAdmissible distinctForNonconstant
        groundEnergyEquation differenceEquation strictVariational
          constantShiftPreserves nondegenerateUnique

/--
The external-potential theorem needs both a physical state and its external
potential. Keeping them paired prevents the static source from being
mistaken for the fixed-initial-state time-dependent map.
-/
def toDensityPotentialGaugeContext
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState)
    (selectedPotential : Potential)
    (selectedParticleNumber : Nat) :
    PhysicsLogic.Framework.DensityPotentialGaugeContext
      (GroundState × Potential) Potential Density Nat
        (HohenbergKohnGroundSystem Potential GroundState) Nat where
  selectedDescription := (selectedState, selectedPotential)
  selectedPotential := selectedPotential
  selectedDensity := framework.densityOf selectedState
  selectedCondition := selectedParticleNumber
  selectedSystem :=
    { state := selectedState
      potential := selectedPotential
      particleNumber := selectedParticleNumber }
  selectedRegime := selectedParticleNumber
  selectedBranch := .staticGroundStateAdditiveConstant
  potentialOf := Prod.snd
  densityOf := fun description => framework.densityOf description.1
  validity.validAt := fun system particleNumber =>
    system.state = selectedState /\
      system.potential = selectedPotential /\
        system.particleNumber = selectedParticleNumber /\
          particleNumber = selectedParticleNumber /\
            framework.groundStateFor system.state system.potential /\
              framework.nondegenerateGroundStateFor
                system.state system.potential
  conditionFixedAt := fun particleNumber system regime =>
    particleNumber = selectedParticleNumber /\
      system.state = selectedState /\
        system.potential = selectedPotential /\
          system.particleNumber = particleNumber /\
            regime = particleNumber /\
              framework.particleNumber (framework.densityOf system.state) =
                particleNumber
  gaugeBranchAppliesAt := fun branch particleNumber system regime =>
    branch = .staticGroundStateAdditiveConstant /\
      particleNumber = selectedParticleNumber /\
        system.state = selectedState /\
          regime = selectedParticleNumber /\
            framework.nondegenerateGroundStateFor system.state system.potential
  descriptionAdmissibleAt := fun description particleNumber system regime =>
    system.state = selectedState /\
      system.potential = selectedPotential /\
        particleNumber = selectedParticleNumber /\
          regime = selectedParticleNumber /\
            framework.groundStateFor description.1 description.2 /\
              framework.nondegenerateGroundStateFor
                  description.1 description.2 /\
                framework.particleNumber (framework.densityOf description.1) =
                  particleNumber
  gaugeEquivalentAt := fun first second particleNumber system regime =>
    particleNumber = selectedParticleNumber /\
      system.state = selectedState /\
        regime = selectedParticleNumber /\
          framework.potentialsDifferOnlyByConstant first second
  sourceSeparationCalculationCompletedAt :=
    fun branch description potential density particleNumber system regime =>
      branch = .staticGroundStateAdditiveConstant /\
        description = (selectedState, selectedPotential) /\
          potential = selectedPotential /\
            density = framework.densityOf selectedState /\
              particleNumber = selectedParticleNumber /\
                system.state = selectedState /\
                  regime = selectedParticleNumber /\
                    framework.NonconstantPotentialsGiveDistinctGroundStates /\
                      framework.GroundStateEnergyEquation /\
                        framework.PotentialEnergyDifferenceEquation /\
                          framework.StrictNondegenerateVariationalPrinciple /\
                            framework.ConstantShiftPreservesGroundStates /\
                              framework.NondegenerateGroundStateUniqueness

/-- The strict-variational theorem classifies actual potential/state pairs. -/
theorem
    nondegenerate_ground_state_inputs_realize_nonvacuous_static_density_potential_determination
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState)
    (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (selectedGround : framework.groundStateFor selectedState selectedPotential)
    (selectedNondegenerate :
      framework.nondegenerateGroundStateFor selectedState selectedPotential)
    (selectedNumber :
      framework.particleNumber (framework.densityOf selectedState) =
        selectedParticleNumber)
    (distinctForNonconstant :
      framework.NonconstantPotentialsGiveDistinctGroundStates)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation : framework.PotentialEnergyDifferenceEquation)
    (strictVariational : framework.StrictNondegenerateVariationalPrinciple)
    (constantShiftPreserves : framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique : framework.NondegenerateGroundStateUniqueness) :
    (framework.toDensityPotentialGaugeContext
      selectedState selectedPotential selectedParticleNumber)
        |>.NonvacuousDensityPotentialGaugeDeterminationAt := by
  let context :=
    framework.toDensityPotentialGaugeContext
      selectedState selectedPotential selectedParticleNumber
  have classification :
      context.toGaugeDeterminationContext.ReducedClassificationLawUpToAt
        selectedParticleNumber := by
    intro left right leftAdmissible rightAdmissible
    have leftGround : framework.groundStateFor left.1 left.2 :=
      leftAdmissible.2.2.2.2.1
    have leftNondegenerate :
        framework.nondegenerateGroundStateFor left.1 left.2 :=
      leftAdmissible.2.2.2.2.2.1
    have rightGround : framework.groundStateFor right.1 right.2 :=
      rightAdmissible.2.2.2.2.1
    have rightNondegenerate :
        framework.nondegenerateGroundStateFor right.1 right.2 :=
      rightAdmissible.2.2.2.2.2.1
    change
      framework.densityOf left.1 = framework.densityOf right.1 ↔
        selectedParticleNumber = selectedParticleNumber /\
          selectedState = selectedState /\
            selectedParticleNumber = selectedParticleNumber /\
              framework.potentialsDifferOnlyByConstant left.2 right.2
    constructor
    · intro sameDensity
      exact
        ⟨rfl, rfl, rfl,
          framework.same_density_forces_potentials_to_differ_only_by_constant
            left.1 right.1 left.2 right.2 leftGround leftNondegenerate
              rightGround rightNondegenerate sameDensity
                distinctForNonconstant groundEnergyEquation differenceEquation
                  strictVariational⟩
    · intro equivalent
      have transported :=
        constantShiftPreserves left.1 left.2 right.2
          leftGround equivalent.2.2.2
      have sameState :=
        nondegenerateUnique right.1 left.1 right.2
          rightGround rightNondegenerate transported
      exact congrArg framework.densityOf sameState.symm
  refine ⟨?_, ?_, ?_⟩
  · simp [PhysicsLogic.Framework.DensityPotentialGaugeContext.SelectedDensityPotentialGaugeSetupAt,
      toDensityPotentialGaugeContext,
      selectedGround, selectedNondegenerate, selectedNumber]
  · simp [toDensityPotentialGaugeContext,
      distinctForNonconstant, groundEnergyEquation, differenceEquation,
      strictVariational, constantShiftPreserves, nondegenerateUnique]
  · exact
      ⟨⟨(selectedState, selectedPotential), by
          simp [PhysicsLogic.Framework.DensityPotentialGaugeContext.toGaugeDeterminationContext,
            toDensityPotentialGaugeContext,
            selectedGround, selectedNondegenerate, selectedNumber]⟩,
        classification⟩

/-- The original theorem-I source retains the strict double-variational route. -/
def HohenbergKohnDensityPotentialDerivationObtains
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState)
    (selectedPotential : Potential)
    (selectedParticleNumber : Nat) :
    HohenbergKohnDensityPotentialDerivation -> Prop
  | .nondegenerateStrictVariationalReductioAndConstantPotentialShift =>
      framework.groundStateFor selectedState selectedPotential /\
        framework.nondegenerateGroundStateFor
            selectedState selectedPotential /\
          framework.particleNumber (framework.densityOf selectedState) =
              selectedParticleNumber /\
            framework.NonconstantPotentialsGiveDistinctGroundStates /\
              framework.GroundStateEnergyEquation /\
                framework.PotentialEnergyDifferenceEquation /\
                  framework.StrictNondegenerateVariationalPrinciple /\
                    framework.ConstantShiftPreservesGroundStates /\
                      framework.NondegenerateGroundStateUniqueness

theorem
    hohenberg_kohn_strict_variational_source_realizes_density_potential_explanation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState)
    (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (source :
      framework.HohenbergKohnDensityPotentialDerivationObtains
        selectedState selectedPotential selectedParticleNumber
          .nondegenerateStrictVariationalReductioAndConstantPotentialShift) :
    (framework.toDensityPotentialGaugeContext
      selectedState selectedPotential selectedParticleNumber)
        |>.SourceStructuralDensityPotentialGaugeExplanationAt
          .nondegenerateStrictVariationalReductioAndConstantPotentialShift
            (framework.HohenbergKohnDensityPotentialDerivationObtains
              selectedState selectedPotential selectedParticleNumber) := by
  obtain ⟨ground, nondegenerate, number, distinct, energy,
      difference, strict, transport, uniqueness⟩ := source
  exact
    (framework.toDensityPotentialGaugeContext
      selectedState selectedPotential selectedParticleNumber)
      |>.source_derivation_and_nonvacuous_density_potential_gauge_realize_source_explanation
        .nondegenerateStrictVariationalReductioAndConstantPotentialShift
          (framework.HohenbergKohnDensityPotentialDerivationObtains
            selectedState selectedPotential selectedParticleNumber)
          ⟨ground, nondegenerate, number, distinct, energy,
            difference, strict, transport, uniqueness⟩
          (framework
            |>.nondegenerate_ground_state_inputs_realize_nonvacuous_static_density_potential_determination
              selectedState selectedPotential selectedParticleNumber
                ground nondegenerate number distinct energy difference strict
                  transport uniqueness)

theorem shared_source_hohenberg_kohn_density_route_retains_original_derivation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState)
    (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (explanation :
      (framework.toDensityPotentialGaugeContext
        selectedState selectedPotential selectedParticleNumber)
          |>.SourceStructuralDensityPotentialGaugeExplanationAt
            .nondegenerateStrictVariationalReductioAndConstantPotentialShift
              (framework.HohenbergKohnDensityPotentialDerivationObtains
                selectedState selectedPotential selectedParticleNumber)) :
    framework.groundStateFor selectedState selectedPotential /\
      framework.nondegenerateGroundStateFor selectedState selectedPotential /\
        framework.NonconstantPotentialsGiveDistinctGroundStates /\
          framework.GroundStateEnergyEquation /\
            framework.PotentialEnergyDifferenceEquation /\
              framework.StrictNondegenerateVariationalPrinciple /\
                framework.ConstantShiftPreservesGroundStates /\
                  framework.NondegenerateGroundStateUniqueness := by
  have source :=
    (framework.toDensityPotentialGaugeContext
      selectedState selectedPotential selectedParticleNumber)
      |>.source_structural_density_potential_gauge_explanation_exposes_derivation
        (sourceDerivation :=
          .nondegenerateStrictVariationalReductioAndConstantPotentialShift)
        (derivationObtains :=
          framework.HohenbergKohnDensityPotentialDerivationObtains
            selectedState selectedPotential selectedParticleNumber)
        explanation
  exact
    ⟨source.1, source.2.1, source.2.2.2.1,
      source.2.2.2.2.1, source.2.2.2.2.2.1,
      source.2.2.2.2.2.2.1, source.2.2.2.2.2.2.2.1,
      source.2.2.2.2.2.2.2.2⟩

/--
The two checked theorem-I outputs used by the paper's theorem-II transition:
density determines the nondegenerate ground state on the declared admissible
class, both directly and as the equality-qualified special case.
-/
def DensityDeterminationConclusionAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) : Prop :=
  PhysicsLogic.Philosophy.Determination.DeterminationContext.ReducedDeterminesFullAt
      framework.toDeterminationContext particleNumber ∧
    (framework.toEqualityQualifiedDeterminationContext
      |>.ReducedClassifiesFullUpToAt particleNumber)

/--
The paper's B865 move "since Ψ is a functional of n" is retained as an
explicit bridge. It is not silently folded into the definition of the
universal functional.
-/
def DensityDeterminationSuppliesUniversalFunctionalAt
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat) : Prop :=
  framework.DensityDeterminationConclusionAt particleNumber ->
    framework.UniversalFunctionalConstructionAtParticleNumber particleNumber

theorem density_determination_and_bridge_construct_universal_functional
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat)
    (determination :
      framework.DensityDeterminationConclusionAt particleNumber)
    (bridge :
      framework.DensityDeterminationSuppliesUniversalFunctionalAt
        particleNumber) :
    framework.UniversalFunctionalConstructionAtParticleNumber
      particleNumber :=
  bridge determination

theorem global_universal_functional_construction_restricts_to_particle_number
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (particleNumber : Nat)
    (universal : framework.UniversalFunctionalConstruction) :
    framework.UniversalFunctionalConstructionAtParticleNumber
      particleNumber := by
  intro state potential ground nondegenerate _fixedParticleNumber
  exact universal state potential ground nondegenerate

theorem universal_functional_has_fixed_kinetic_coulomb_content
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (particleNumber : Nat)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (universal :
      framework.UniversalFunctionalConstructionAtParticleNumber
        particleNumber) :
    framework.universalFunctional (framework.densityOf state) =
      framework.kineticEnergy state +
        framework.coulombRepulsionEnergy state :=
  universal state potential ground nondegenerate fixedParticleNumber

theorem ground_density_minimizes_energy_over_representable_densities
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (universal :
      framework.UniversalFunctionalConstructionAtParticleNumber
        particleNumber)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    ∀ candidateDensity,
      framework.DensityRepresentableAtParticleNumber
          candidateDensity particleNumber →
        framework.TotalEnergyFunctional
            potential (framework.densityOf correct) ≤
          framework.TotalEnergyFunctional potential candidateDensity := by
  intro candidateDensity representable
  rcases representable with
    ⟨candidate, candidatePotential, candidateGround,
      candidateNondegenerate, candidateDensityEq,
      candidateParticleNumber⟩
  have correctUniversal :=
    framework.universal_functional_has_fixed_kinetic_coulomb_content
      correct potential correctGround correctNondegenerate particleNumber
        correctParticleNumber universal
  have candidateFixedParticleNumber :
      framework.particleNumber (framework.densityOf candidate) =
        particleNumber := by
    rw [candidateDensityEq]
    exact candidateParticleNumber
  have candidateUniversal :=
    framework.universal_functional_has_fixed_kinetic_coulomb_content
      candidate candidatePotential candidateGround candidateNondegenerate
        particleNumber candidateFixedParticleNumber universal
  have sameParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        framework.particleNumber (framework.densityOf candidate) := by
    rw [correctParticleNumber, candidateDensityEq, candidateParticleNumber]
  have bound :=
    wavefunctionVariational
      correct candidate potential correctGround sameParticleNumber
  calc
    framework.TotalEnergyFunctional
        potential (framework.densityOf correct) =
      framework.StateEnergyUnder potential correct := by
        simp [
          TotalEnergyFunctional, StateEnergyUnder, InternalEnergy,
          correctUniversal]
    _ ≤ framework.StateEnergyUnder potential candidate := bound
    _ = framework.TotalEnergyFunctional potential candidateDensity := by
      unfold TotalEnergyFunctional StateEnergyUnder
      rw [candidateDensityEq]
      exact
        congrArg
          (fun value =>
            framework.potentialEnergy potential candidateDensity + value)
          (by
            simpa [InternalEnergy, candidateDensityEq] using
              candidateUniversal.symm)

theorem ground_density_attains_ground_energy
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (particleNumber : Nat)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyAtCorrect :
      framework.GroundStateEnergyAt correct potential)
    (universal :
      framework.UniversalFunctionalConstructionAtParticleNumber
        particleNumber) :
    framework.TotalEnergyFunctional
        potential (framework.densityOf correct) =
      framework.groundEnergy potential := by
  have universalAtGround :=
    framework.universal_functional_has_fixed_kinetic_coulomb_content
      correct potential correctGround correctNondegenerate particleNumber
        correctParticleNumber universal
  simpa [
    TotalEnergyFunctional, StateEnergyUnder, InternalEnergy,
    universalAtGround] using groundEnergyAtCorrect

theorem ground_density_realizes_variational_principle
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyAtCorrect :
      framework.GroundStateEnergyAt correct potential)
    (universal :
      framework.UniversalFunctionalConstructionAtParticleNumber
        particleNumber)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    framework.GroundDensityVariationalPrinciple
      correct potential particleNumber := by
  constructor
  · exact
      framework.ground_density_attains_ground_energy
        correct potential correctGround correctNondegenerate particleNumber
          correctParticleNumber groundEnergyAtCorrect universal
  · exact
      framework.ground_density_minimizes_energy_over_representable_densities
        correct potential particleNumber correctGround correctNondegenerate
          correctParticleNumber universal wavefunctionVariational

theorem density_variational_bridge_realized
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    PhysicsLogic.Framework.DensityFunctionalContext.GroundDensityVariationalBridge
      (framework.toSharedDensityFunctionalContext
        selectedState selectedPotential selectedParticleNumber) := by
  intro state potential particleNumber
  dsimp
  intro setup
  rcases setup with
    ⟨⟨ground, nondegenerate, fixedParticleNumber⟩,
      _selectedDensity, _selectedParticleNumber, _selectedAdmissible⟩
  have groundEnergyAtCorrect :
      framework.GroundStateEnergyAt state potential :=
    groundEnergyEquation state potential ground
  have scopedUniversal :=
    framework.global_universal_functional_construction_restricts_to_particle_number
      particleNumber universal
  have localPrinciple :=
    framework.ground_density_realizes_variational_principle
      state potential particleNumber ground nondegenerate
        fixedParticleNumber groundEnergyAtCorrect scopedUniversal
          wavefunctionVariational
  exact localPrinciple

/--
The global 1964 derivation is instantiated only at the exact selected model
consumed by the shared route.
-/
theorem density_variational_calculation_realized
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.VariationalCalculationAt
        (framework.sharedGroundDensityModel
          correct potential particleNumber) :=
  (framework.toSharedDensityFunctionalContext
    correct potential particleNumber)
    |>.variational_bridge_realizes_calculation_at
      (framework.density_variational_bridge_realized
        correct potential particleNumber groundEnergyEquation universal
          wavefunctionVariational)
      correct potential particleNumber

theorem ground_density_inputs_make_shared_variational_route_applicable
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.GroundDensityVariationalRouteApplicableAt
        (framework.sharedGroundDensityModel
          correct potential particleNumber) := by
  let shared :=
    framework.toSharedDensityFunctionalContext
      correct potential particleNumber
  have correctDensityRepresentable :
      framework.DensityRepresentableAtParticleNumber
        (framework.densityOf correct) particleNumber :=
    ⟨correct, potential, correctGround, correctNondegenerate, rfl,
      correctParticleNumber⟩
  exact
    shared.setup_and_calculation_make_ground_density_route_applicable
      (framework.shared_ground_density_model_retains_exact_semantics
        correct potential particleNumber)
      ⟨⟨correctGround, correctNondegenerate, correctParticleNumber⟩,
        rfl, correctParticleNumber,
        correctDensityRepresentable⟩
      (framework.density_variational_calculation_realized
        correct potential particleNumber groundEnergyEquation
          universal wavefunctionVariational)

/--
Physical Review B865, equations (9)-(13): the source inputs execute the
fixed-particle-number variational route and thereby structurally explain why
the selected density attains the physical ground energy and minimizes the
exact functional over the declared representable domain. The theorem uses the
route directly rather than a packaged established endpoint.
-/
theorem
    ground_density_inputs_realize_structural_ground_density_variational_explanation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.DirectStructuralGroundDensityVariationalExplanationAt
        (framework.sharedGroundDensityModel
          correct potential particleNumber) :=
  (framework.toSharedDensityFunctionalContext
    correct potential particleNumber)
    |>.applicable_route_realizes_structural_ground_density_variational_explanation
      (framework
        |>.ground_density_inputs_make_shared_variational_route_applicable
          correct potential particleNumber correctGround
            correctNondegenerate correctParticleNumber
              groundEnergyEquation universal wavefunctionVariational)

/-
Source: original Physical Review 136 B865, equations (9)-(13). The universal
functional is constructed from the ground state selected by the density and
the wavefunction variational principle then yields both exact energy
attainment and minimization over the declared fixed-particle-number domain.
-/
theorem
    hohenberg_kohn_source_inputs_realize_source_structural_ground_density_variational_explanation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.SourceStructuralGroundDensityVariationalExplanationAt
        (framework.sharedGroundDensityModel
          correct potential particleNumber)
        .universalFunctionalAndWavefunctionVariationalPrinciple
        (framework.HohenbergKohnGroundDensityDerivationObtains
          correct potential particleNumber) := by
  have applicable :=
    framework.ground_density_inputs_make_shared_variational_route_applicable
      correct potential particleNumber correctGround correctNondegenerate
        correctParticleNumber groundEnergyEquation universal
          wavefunctionVariational
  exact
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.source_derivation_and_applicable_route_realize_source_structural_ground_density_variational_explanation
        .universalFunctionalAndWavefunctionVariationalPrinciple
        (framework.HohenbergKohnGroundDensityDerivationObtains
          correct potential particleNumber)
        ⟨correctGround, correctNondegenerate, correctParticleNumber,
          groundEnergyEquation, universal, wavefunctionVariational⟩
        applicable

theorem ground_density_variational_route_establishes_shared_context
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.EstablishedGroundDensityVariationalAt
        (framework.sharedGroundDensityModel
          correct potential particleNumber) :=
  (framework.toSharedDensityFunctionalContext
    correct potential particleNumber)
    |>.applicable_route_establishes_ground_density_variational_principle
      (framework
        |>.ground_density_inputs_make_shared_variational_route_applicable
          correct potential particleNumber correctGround
            correctNondegenerate correctParticleNumber
              groundEnergyEquation universal wavefunctionVariational)

/--
Physical Review B865, equations (9)-(13): the correct fixed-particle-number
density is itself admissible, attains the ground energy, and minimizes the
selected functional over the declared density domain.
-/
theorem
    ground_density_route_exhibits_nonvacuous_shared_variational_principle
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    framework.sharedGroundDensityModel correct potential particleNumber
      |>.NonvacuousGroundDensityVariationalAt :=
  (framework.toSharedDensityFunctionalContext
    correct potential particleNumber)
    |>.established_variational_principle_exhibits_nonvacuous_ground_density_variational
      (framework.ground_density_variational_route_establishes_shared_context
        correct potential particleNumber correctGround correctNondegenerate
          correctParticleNumber groundEnergyEquation universal
            wavefunctionVariational)

/-- The selected exact ground density is a physically sound representation. -/
theorem ground_density_setup_realizes_physically_sound_shared_representation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        correct potential particleNumber) :
    framework.sharedGroundDensityModel correct potential particleNumber
      |>.DirectPhysicallySoundGroundDensityRepresentationAt :=
  (framework.toSharedDensityFunctionalContext
    correct potential particleNumber)
    |>.selected_context_ground_density_setup_realizes_physically_sound_representation
      (framework.paper_setup_realizes_shared_selected_ground_density_setup
        correct potential particleNumber groundingSetup)

/--
The exact ground-state functional is descriptively complete only on the
paper's representable fixed-particle-number density domain. The selected
ground density supplies the required inhabitedness witness; no claim about
all positive normalized densities is introduced.
-/
theorem ground_density_setup_realizes_scoped_descriptive_completeness
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        correct potential particleNumber) :
    (framework.sharedGroundDensityModel correct potential particleNumber)
      |>.toAdmissibleDensityCompletenessContext.CompleteAt
        (framework.sharedGroundDensityModel correct potential particleNumber)
          particleNumber :=
  (framework.sharedGroundDensityModel correct potential particleNumber)
    |>.selected_ground_density_setup_establishes_scoped_descriptive_completeness
      (framework.paper_setup_realizes_shared_selected_ground_density_setup
        correct potential particleNumber groundingSetup).2

theorem ground_density_model_inputs_establish_theory_model_grounding
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        correct potential particleNumber) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.TheoryModelGroundingAt
        (framework.toGroundDensityInterpretation
          correct potential particleNumber)
        framework
        ⟨correct, potential, particleNumber⟩
        (framework.sharedGroundDensityModel
          correct potential particleNumber) := by
  let model :=
    framework.sharedGroundDensityModel
      correct potential particleNumber
  have selectedSetup :
      (framework.toSharedDensityFunctionalContext
        correct potential particleNumber)
        |>.SelectedGroundDensitySetupAt model :=
    framework.paper_setup_realizes_shared_selected_ground_density_setup
      correct potential particleNumber groundingSetup
  have theoryUses :
      (framework.toGroundDensityInterpretation
        correct potential particleNumber)
        |>.theoryUsesGroundDensityModel framework model :=
    rfl
  have represents :
      (framework.toGroundDensityInterpretation
        correct potential particleNumber)
        |>.groundDensityModelRepresentsWorld
          model ⟨correct, potential, particleNumber⟩ :=
    ⟨rfl, rfl, rfl, selectedSetup.2⟩
  apply
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.theory_model_inputs_establish_grounding
        (framework.toGroundDensityInterpretation
          correct potential particleNumber)
  · exact selectedSetup
  · exact theoryUses
  · exact represents
  · intro claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro claim modelConclusion
    exact ⟨rfl, rfl, rfl, modelConclusion⟩

theorem ground_density_variational_route_establishes_theory_model_grounded_shared_context
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.TheoryModelGroundedGroundDensityVariationalAt
        (framework.toGroundDensityInterpretation
          correct potential particleNumber)
        framework
        ⟨correct, potential, particleNumber⟩
        (framework.sharedGroundDensityModel
          correct potential particleNumber) := by
  have established :=
    framework.ground_density_variational_route_establishes_shared_context
      correct potential particleNumber correctGround correctNondegenerate
        correctParticleNumber groundEnergyEquation universal
          wavefunctionVariational
  exact
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.established_variational_and_grounding_establish_theory_model_grounded_variational_principle
        (framework.toGroundDensityInterpretation
          correct potential particleNumber)
        established
        (framework.ground_density_model_inputs_establish_theory_model_grounding
          correct potential particleNumber
          ⟨correctGround, correctNondegenerate, correctParticleNumber,
            ⟨correct, potential, correctGround, correctNondegenerate, rfl,
              correctParticleNumber⟩⟩)

/--
The complete Hohenberg-Kohn variational route transfers every shared claim to
the 1964 theory and represented nondegenerate ground system.
-/
theorem ground_density_variational_route_transfers_every_shared_claim
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple)
    (claim : PhysicsLogic.Framework.GroundDensityVariationalClaim) :
    ((framework.toSharedDensityFunctionalContext
      correct potential particleNumber).toTheoryModelContext
        (framework.toGroundDensityInterpretation
          correct potential particleNumber)).theoryEntails
        (PhysicsLogic.Framework.DensityFunctionalContext.groundDensityTheoryAt
          framework
          (framework.sharedGroundDensityModel
            correct potential particleNumber))
        claim () ∧
      ((framework.toSharedDensityFunctionalContext
        correct potential particleNumber).toTheoryModelContext
          (framework.toGroundDensityInterpretation
            correct potential particleNumber)).trueIn
          (PhysicsLogic.Framework.DensityFunctionalContext.groundDensityWorldAt
            ⟨correct, potential, particleNumber⟩
            (framework.sharedGroundDensityModel
              correct potential particleNumber))
          claim () := by
  have grounded :=
    framework
      |>.ground_density_variational_route_establishes_theory_model_grounded_shared_context
        correct potential particleNumber correctGround correctNondegenerate
          correctParticleNumber groundEnergyEquation universal
            wavefunctionVariational
  exact
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber)
      |>.grounded_variational_principle_transfers_every_shared_claim
        grounded claim

theorem ground_density_variational_principle_realizes_shared_context
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (correct : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (correctGround : framework.groundStateFor correct potential)
    (correctNondegenerate :
      framework.nondegenerateGroundStateFor correct potential)
    (correctParticleNumber :
      framework.particleNumber (framework.densityOf correct) =
        particleNumber)
    (groundEnergyEquation : framework.GroundStateEnergyEquation)
    (universal : framework.UniversalFunctionalConstruction)
    (wavefunctionVariational :
      framework.WavefunctionVariationalPrinciple) :
    (framework.toSharedDensityFunctionalContext
      correct potential particleNumber).GroundDensityVariationalAt
      (framework.sharedGroundDensityModel
        correct potential particleNumber) := by
  let shared :=
    framework.toSharedDensityFunctionalContext
      correct potential particleNumber
  have established :=
    framework.ground_density_variational_route_establishes_shared_context
      correct potential particleNumber correctGround correctNondegenerate
        correctParticleNumber groundEnergyEquation universal
          wavefunctionVariational
  exact
    ⟨⟨⟨correctGround, correctNondegenerate, correctParticleNumber⟩,
        rfl, correctParticleNumber,
        ⟨correct, potential, correctGround, correctNondegenerate, rfl,
          correctParticleNumber⟩⟩,
      shared.established_ground_density_attains_physical_energy established,
      shared.established_ground_density_minimizes_on_declared_domain
        established⟩

theorem total_energy_uses_hartree_residual_decomposition
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (decomposition : framework.UniversalHartreeDecomposition)
    (potential : Potential) (density : Density) :
    framework.TotalEnergyFunctional potential density =
      framework.potentialEnergy potential density +
        framework.hartreeEnergy density +
        framework.residualFunctional density := by
  unfold TotalEnergyFunctional
  rw [decomposition density]
  ring

theorem nearly_uniform_functional_is_fixed_by_uniform_response
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (nearlyUniform : framework.nearlyUniformDensity density)
    (zeroMean : framework.zeroMeanDensityPerturbation density)
    (response : framework.exactUniformGasResponseData density)
    (calculation : framework.NearlyUniformResponseCalculation density) :
    framework.exactNearlyUniformFunctionalExpansion density ∧
      framework.kernelDeterminedByPolarizability density :=
  calculation nearlyUniform zeroMean response

theorem nearly_uniform_kernel_obeys_equation_35
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density) (momentum : Real)
    (nearlyUniform : framework.nearlyUniformDensity density)
    (zeroMean : framework.zeroMeanDensityPerturbation density)
    (response : framework.exactUniformGasResponseData density)
    (calculation : framework.NearlyUniformResponseCalculation density)
    (nonzeroMomentumSquared : momentum ^ 2 ≠ 0)
    (nonzeroResponse :
      framework.electronicPolarizability density momentum ≠ 0) :
    framework.exactMomentumKernel density momentum =
      (2 * Real.pi / momentum ^ 2) *
        (1 / framework.electronicPolarizability density momentum - 1) :=
  (framework.nearly_uniform_functional_is_fixed_by_uniform_response
    density nearlyUniform zeroMean response calculation).2
      momentum nonzeroMomentumSquared nonzeroResponse

/--
The nearly uniform response route retains the paper's dielectric rewrite only
after equation (35) and the equation-(36) definition are both available.
-/
theorem nearly_uniform_response_obeys_equation_37
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (nearlyUniform : framework.nearlyUniformDensity density)
    (zeroMean : framework.zeroMeanDensityPerturbation density)
    (response : framework.exactUniformGasResponseData density)
    (calculation : framework.NearlyUniformResponseCalculation density) :
    framework.EquationThirtySevenKernelFormulaAt density :=
  framework.equations_35_and_36_yield_equation_37 density
    (framework.nearly_uniform_functional_is_fixed_by_uniform_response
      density nearlyUniform zeroMean response calculation).2
    (framework.dielectric_constant_obeys_equation_36 density)

/--
Equations (44)-(46) are retained only after the equation-(35) kernel formula,
the equations-(38)-(40) response structure, and the paper-local asymptotic
calculation are all supplied.
-/
theorem kernel_response_calculation_retains_equations_44_to_46
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (kernel : framework.kernelDeterminedByPolarizability density)
    (responseAsymptotics :
      framework.PolarizabilityResponseAsymptoticStructureAt density)
    (calculation :
      framework.KernelResponseAsymptoticCalculation density) :
    framework.KernelResponseAsymptoticStructureAt density :=
  calculation kernel responseAsymptotics

/--
Equations (47)-(48) are retained only after the equations-(44)-(46) kernel
block and the paper-local position-space gradient calculation are supplied.
-/
theorem position_space_gradient_calculation_retains_equations_47_and_48
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (kernelAsymptotics :
      framework.KernelResponseAsymptoticStructureAt density)
    (calculation :
      framework.PositionSpaceGradientExpansionCalculation density) :
    framework.EquationFortySevenPositionKernelDistributionFormulaAt density ∧
      framework.EquationFortyEightNearlyUniformGradientFunctionalFormulaAt
        density :=
  calculation kernelAsymptotics

theorem polarizability_nonanalyticity_yields_friedel_oscillations
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (kernel : framework.kernelDeterminedByPolarizability density)
    (nonanalytic :
      framework.polarizabilityNonanalyticAtTwoFermiMomentum density)
    (kernelAsymptotics :
      framework.KernelResponseAsymptoticStructureAt density)
    (calculation : framework.FriedelOscillationCalculation density) :
    framework.kernelHasTwoFermiMomentumNonanalyticity density ∧
    framework.producesFriedelOscillations density :=
  ⟨framework.kernel_derivative_singularity_derives_actual_nonanalyticity density kernelAsymptotics.2.1,
    calculation kernel nonanalytic kernelAsymptotics⟩

theorem friedel_tail_exposes_the_fermi_scale_and_actual_envelope_limit
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) (friedel : framework.producesFriedelOscillations density) :
    0 < framework.fermiMomentum density ∧
      ∃ amplitude phase, amplitude ≠ 0 ∧
        Filter.Tendsto (fun radius => radius ^ 3 * framework.exactPositionKernel density radius -
          amplitude * Real.cos (framework.twoFermiMomentum density * radius + phase))
          Filter.atTop (nhds 0) := by
  rcases friedel with ⟨amplitude, phase, tail⟩
  refine ⟨?_, amplitude, phase, tail.2.1, ?_⟩
  · have positive := tail.1
    change 0 < 2 * framework.fermiMomentum density at positive
    linarith
  · exact ResponseKernel.a_friedel_tail_is_an_actual_scaled_envelope_limit
      (framework.exactPositionKernel density) (framework.twoFermiMomentum density) amplitude phase tail

theorem the_friedel_calculation_retains_its_actual_scaled_envelope
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density)
    (kernel : framework.kernelDeterminedByPolarizability density)
    (nonanalytic : framework.polarizabilityNonanalyticAtTwoFermiMomentum density)
    (kernelAsymptotics : framework.KernelResponseAsymptoticStructureAt density)
    (calculation : framework.FriedelOscillationCalculation density) :
    0 < framework.fermiMomentum density ∧
      ∃ amplitude phase, amplitude ≠ 0 ∧
        Filter.Tendsto (fun radius => radius ^ 3 * framework.exactPositionKernel density radius -
          amplitude * Real.cos (framework.twoFermiMomentum density * radius + phase))
          Filter.atTop (nhds 0) :=
  framework.friedel_tail_exposes_the_fermi_scale_and_actual_envelope_limit density
    (framework.polarizability_nonanalyticity_yields_friedel_oscillations
      density kernel nonanalytic kernelAsymptotics calculation).2

theorem analytic_momentum_kernel_excludes_friedel_capture
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density)
    (analytic :
      framework.analyticMomentumKernel approximation density) :
    ¬framework.capturesFriedelOscillations approximation density :=
  fun captures => captures.1 analytic

/-- The finite-series obstruction concerns actual local kernel agreement;
it does not require the separate Fourier calculation selecting a position tail. -/
theorem finite_gradient_kernel_cannot_agree_near_two_fermi_momentum
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density)
    (finiteGradient : framework.finiteGradientApproximation approximation)
    (singular : framework.EquationFortyFiveKernelDerivativeSingularityAt density)
    (polynomial : framework.FiniteGradientAnalyticityCalculation) :
    ¬Filter.EventuallyEq (nhds (framework.twoFermiMomentum density))
      (framework.finiteGradientMomentumKernel approximation density)
      (framework.exactMomentumKernel density) :=
  ResponseKernel.a_finite_gradient_kernel_cannot_agree_near_a_nonanalytic_kernel
    (framework.finiteGradientMomentumKernel approximation density)
    (framework.exactMomentumKernel density) (framework.twoFermiMomentum density)
    (polynomial approximation density finiteGradient)
    (framework.kernel_derivative_singularity_derives_actual_nonanalyticity density singular).2

theorem finite_gradient_expansion_cannot_capture_friedel_oscillations
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density)
    (finiteGradient :
      framework.finiteGradientApproximation approximation)
    (nonanalytic :
      framework.kernelHasTwoFermiMomentumNonanalyticity density)
    (friedel : framework.producesFriedelOscillations density)
    (analyticity : framework.FiniteGradientAnalyticityCalculation)
    (obstruction :
      ∀ approximation density,
        framework.analyticMomentumKernel approximation density →
          ¬framework.capturesFriedelOscillations
            approximation density) :
    framework.FiniteGradientMissesFriedelOscillations
      approximation density := by
  refine ⟨nonanalytic, friedel, ?_⟩
  exact obstruction approximation density
    (ResponseKernel.a_finite_isotropic_gradient_kernel_is_analytic
      (framework.finiteGradientMomentumKernel approximation density)
      (analyticity approximation density finiteGradient) (framework.twoFermiMomentum density))

theorem friedel_capture_exposes_nonanalytic_kernel_and_inverse_cube_tail
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation) (density : Density)
    (captures :
      framework.capturesFriedelOscillations approximation density) :
    (¬framework.kernelAnalyticAt
        (framework.finiteGradientMomentumKernel approximation density)
        (framework.twoFermiMomentum density)) ∧
      ∃ amplitude phase,
        ResponseKernel.FriedelTailAt
          (framework.finiteGradientPositionKernel approximation density)
          (framework.twoFermiMomentum density) amplitude phase :=
  captures

theorem slowly_varying_density_yields_gradient_expansion_conditionally
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (slow : framework.slowlyVaryingDensity density)
    (assumed : framework.gradientExpansionAssumed density)
    (rotation : framework.rotationallyInvariantEnergyDensity density)
    (divergenceFreedom :
      framework.divergenceEquivalentEnergyDensities density)
    (formula :
      framework.EquationSixtyThreeGradientExpansionFormulaAt density)
    (calculation : framework.SlowlyVaryingGradientCalculation density) :
    framework.gradientExpansionObtained density :=
  (calculation slow assumed rotation divergenceFreedom).2.1 formula

/--
The slowly varying calculation supplies equation (63)'s displayed local
fourth-order structure before the global gradient value is used.
-/
theorem slowly_varying_calculation_retains_equation_sixty_three_formula
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (slow : framework.slowlyVaryingDensity density)
    (assumed : framework.gradientExpansionAssumed density)
    (rotation : framework.rotationallyInvariantEnergyDensity density)
    (divergenceFreedom :
      framework.divergenceEquivalentEnergyDensities density)
    (calculation : framework.SlowlyVaryingGradientCalculation density) :
    framework.EquationSixtyThreeGradientExpansionFormulaAt density :=
  (calculation slow assumed rotation divergenceFreedom).1

/--
At each selected position, equation (63) retains its second-order
gradient-square term, three distinct fourth-order invariants, and sixth-order
remainder after divergences have been removed.
-/
theorem equation_sixty_three_retains_fourth_order_gradient_structure
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (formula :
      framework.EquationSixtyThreeGradientExpansionFormulaAt density)
    (position : ElectronGasPosition) :
    framework.equationSixtyThree.reducedGradientEnergyDensityAt
        density position =
      framework.equationSixtyThree.uniformResidualEnergyDensity
          (framework.equationSixtyThree.densityValueAt density position) +
        framework.equationSixtyThree.secondOrderGradientSquaredCoefficient
            (framework.equationSixtyThree.densityValueAt density position) *
          EquationSixtyThreeGradientSquaredAt
            framework.equationSixtyThree density position +
          (framework.equationSixtyThree.fourthOrderLaplacianSquaredCoefficient
              (framework.equationSixtyThree.densityValueAt
                density position) *
              framework.equationSixtyThree.densityLaplacianAt
                density position ^ 2 +
            framework.equationSixtyThree.fourthOrderLaplacianGradientSquaredCoefficient
                (framework.equationSixtyThree.densityValueAt
                  density position) *
              framework.equationSixtyThree.densityLaplacianAt
                  density position *
                EquationSixtyThreeGradientSquaredAt
                  framework.equationSixtyThree density position +
            framework.equationSixtyThree.fourthOrderGradientQuarticCoefficient
                (framework.equationSixtyThree.densityValueAt
                  density position) *
              EquationSixtyThreeGradientSquaredAt
                  framework.equationSixtyThree density position ^ 2) +
            framework.equationSixtyThree.sixthOrderRemainderAt
              density position :=
  formula.1 position

/--
Equation (63)'s local energy density remains tied to the global slowly
varying gradient value by equation (64)'s spatial integral.
-/
theorem equation_sixty_three_retains_integrated_gradient_functional_bridge
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (formula :
      framework.EquationSixtyThreeGradientExpansionFormulaAt density) :
    framework.slowlyVaryingGradientExpansionValue density =
      framework.equationSixtyThree.spatialIntegral
        (fun position =>
          framework.equationSixtyThree.reducedGradientEnergyDensityAt
            density position) :=
  formula.2

theorem gradient_coefficients_are_fixed_by_uniform_response_functions
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (expansion : framework.gradientExpansionObtained density)
    (responses :
      framework.uniformLinearAndNonlinearResponseData density)
    (validity : framework.gradientValidityConditions density)
    (calculation : framework.GradientResponseMatchingCalculation density) :
    framework.gradientCoefficientsDeterminedByResponses density :=
  calculation expansion responses validity

theorem gradient_expansion_usefulness_retains_asymptotic_expectation
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (slow : framework.slowlyVaryingDensity density)
    (assumed : framework.gradientExpansionAssumed density)
    (validity : framework.gradientValidityConditions density)
    (expectation : framework.GradientAsymptoticExpectation density) :
    framework.gradientExpansionAsymptoticallyUseful density :=
  expectation slow assumed validity

theorem gradient_expansion_retains_nonconvergence_and_expected_asymptotics
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (density : Density)
    (finiteScaleNonconvergence :
      ¬framework.gradientExpansionStrictlyConvergesAtFiniteScale density)
    (slow : framework.slowlyVaryingDensity density)
    (assumed : framework.gradientExpansionAssumed density)
    (validity : framework.gradientValidityConditions density)
    (expectation : framework.GradientAsymptoticExpectation density) :
    (∃ position, ¬(framework.gradientSeriesAt density position).ConvergesAt
        (framework.gradientExpansionScale density)) ∧
      ∀ position order, (framework.gradientSeriesAt density position).AsymptoticThroughOrder order := by
  exact
    ⟨Classical.not_forall.mp finiteScaleNonconvergence,
      framework.gradient_expansion_usefulness_retains_asymptotic_expectation
        density slow assumed validity expectation⟩

theorem slowly_varying_calculation_identifies_the_scaled_gradient_series
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) (slow : framework.slowlyVaryingDensity density)
    (assumed : framework.gradientExpansionAssumed density)
    (rotation : framework.rotationallyInvariantEnergyDensity density)
    (divergenceFreedom : framework.divergenceEquivalentEnergyDensities density)
    (calculation : framework.SlowlyVaryingGradientCalculation density) :
    framework.ScaledGradientSeriesIdentificationAt density :=
  (calculation slow assumed rotation divergenceFreedom).2.2

theorem identified_expected_gradient_asymptotics_control_the_actual_sixth_order_remainder
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density)
    (identified : framework.ScaledGradientSeriesIdentificationAt density)
    (expected : framework.gradientExpansionAsymptoticallyUseful density)
    (position : ElectronGasPosition) :
    Filter.Tendsto (fun scale => scale ^ 4 *
      framework.equationSixtyThree.sixthOrderRemainderAt
        (framework.gradientDensityFamily density scale) (fun i => scale * position i))
      Filter.atTop (nhds 0) := by
  apply (expected position 4).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : Real)] with scale positive
  obtain ⟨_shape, target, truncation, _fifth⟩ := identified.2.2 scale positive position
  rw [target, truncation]
  ring

theorem expected_identified_gradient_series_realizes_shared_controlled_truncation
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) (identified : framework.ScaledGradientSeriesIdentificationAt density)
    (expected : framework.gradientExpansionAsymptoticallyUseful density)
    (position : ElectronGasPosition) (tolerance : Real) (positive : 0 < tolerance)
    (empiricalAssessment : Nat -> Real -> Prop) :
    ∀ᶠ scale in Filter.atTop,
      (framework.gradientTruncationAssessmentContext density position tolerance empiricalAssessment).ControlledAt 4 scale := by
  have budget := GradientSeries.asymptotic_series_has_an_eventual_orderwise_error_budget
    (framework.gradientSeriesAt density position) (expected position) 4 tolerance positive
  filter_upwards [budget] with scale bound
  refine ⟨⟨rfl, identified, bound.1⟩, positive, ?_⟩
  have target := (identified.2.2 scale bound.1 position).2.1
  simpa only [target] using bound.2

theorem expected_identified_gradient_series_has_an_inhabited_controlled_truncation
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density) (identified : framework.ScaledGradientSeriesIdentificationAt density)
    (expected : framework.gradientExpansionAsymptoticallyUseful density)
    (position : ElectronGasPosition) (tolerance : Real) (positive : 0 < tolerance)
    (empiricalAssessment : Nat -> Real -> Prop) :
    ∃ scale, (framework.gradientTruncationAssessmentContext density position tolerance empiricalAssessment).ControlledAt 4 scale :=
  (framework.expected_identified_gradient_series_realizes_shared_controlled_truncation
    density identified expected position tolerance positive empiricalAssessment).exists

theorem identified_expected_gradient_asymptotics_retain_the_sixth_order_coefficient
    (framework : DensityFunctionalFramework Potential GroundState Density Approximation)
    (density : Density)
    (identified : framework.ScaledGradientSeriesIdentificationAt density)
    (expected : framework.gradientExpansionAsymptoticallyUseful density)
    (position : ElectronGasPosition) :
    Filter.Tendsto (fun scale => scale ^ 6 *
      framework.equationSixtyThree.sixthOrderRemainderAt
        (framework.gradientDensityFamily density scale) (fun i => scale * position i) -
      (framework.gradientSeriesAt density position).coefficient 6)
      Filter.atTop (nhds 0) := by
  apply (expected position 6).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : Real)] with scale positive
  obtain ⟨_shape, target, truncation, fifth⟩ := identified.2.2 scale positive position
  have sumSix : (framework.gradientSeriesAt density position).partialSum 6 scale =
      (framework.gradientSeriesAt density position).partialSum 4 scale +
        (framework.gradientSeriesAt density position).coefficient 6 / scale ^ 6 := by
    rw [show (6 : Nat) = 5 + 1 from rfl, GradientSeries.partialSum_succ,
      show (5 : Nat) = 4 + 1 from rfl, GradientSeries.partialSum_succ]
    simp only [show (4 : Nat) + 1 = 5 from rfl, fifth, zero_div, add_zero]
  rw [sumSix, target, truncation]
  field_simp
  ring

theorem partial_summation_is_exact_in_both_declared_limits
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (nearlyUniform slowlyVarying : Density)
    (partialSummation :
      framework.partialSummation approximation)
    (nearExpansion :
      framework.exactNearlyUniformFunctionalExpansion nearlyUniform)
    (slowExpansion :
      framework.gradientExpansionObtained slowlyVarying)
    (formula :
      framework.EquationsEightyThreeAndEightyFourPartialSummationFormula
        approximation)
    (calculation :
      framework.PartialSummationCalculation
        approximation nearlyUniform slowlyVarying) :
    framework.partialSummationExactForNearlyUniformLimit
        approximation nearlyUniform ∧
      framework.partialSummationExactForSlowlyVaryingLimit
        approximation slowlyVarying :=
  (calculation partialSummation nearExpansion slowExpansion).2 formula

/--
The partial-summation calculation supplies equation (84)'s local-density
Fourier kernel before the two-limit comparison is used.
-/
theorem partial_summation_retains_equation_eighty_four_kernel_formula
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (nearlyUniform slowlyVarying : Density)
    (partialSummation :
      framework.partialSummation approximation)
    (nearExpansion :
      framework.exactNearlyUniformFunctionalExpansion nearlyUniform)
    (slowExpansion :
      framework.gradientExpansionObtained slowlyVarying)
    (calculation :
      framework.PartialSummationCalculation
        approximation nearlyUniform slowlyVarying) :
    EquationEightyFourLocalDensityKernelFormula
      framework.equationEightyThree :=
  (calculation partialSummation nearExpansion slowExpansion).1.1

/--
At every local density and displacement, equation (84) retains the reciprocal
momentum sum, dielectric denominator, and complex plane wave.
-/
theorem equation_eighty_four_retains_local_density_fourier_kernel
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (formula :
      EquationEightyFourLocalDensityKernelFormula
        framework.equationEightyThree)
    (localDensity : Real)
    (displacement : ElectronGasPosition) :
    Complex.ofReal
        (framework.equationEightyThree.kernelAtLocalDensity
          localDensity displacement) =
      (1 / (framework.equationEightyThree.boxVolume : Complex)) *
        ∑' mode : Nat,
          EquationEightyFourFourierKernelTermAt
            framework.equationEightyThree localDensity displacement
              (framework.equationEightyThree.reciprocalMomentumAt mode) :=
  (formula.2.2.2 localDensity displacement).2

/--
The partial-summation calculation really supplies the displayed equation-(83)
formula for every density before the two-limit comparison is used.
-/
theorem partial_summation_retains_equation_eighty_three_formula
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (nearlyUniform slowlyVarying : Density)
    (partialSummation :
      framework.partialSummation approximation)
    (nearExpansion :
      framework.exactNearlyUniformFunctionalExpansion nearlyUniform)
    (slowExpansion :
      framework.gradientExpansionObtained slowlyVarying)
    (calculation :
      framework.PartialSummationCalculation
        approximation nearlyUniform slowlyVarying) :
    framework.EquationEightyThreePartialSummationFormula
      approximation :=
  (calculation partialSummation nearExpansion slowExpansion).1.2

/--
At every selected position, equation (83) retains the local-density kernel
and the two opposite half-displacement density differences.
-/
theorem equation_eighty_three_retains_symmetric_half_displacements
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (density : Density)
    (formula :
      framework.EquationEightyThreePartialSummationFormulaAt
        approximation density)
    (position : ElectronGasPosition) :
    framework.equationEightyThree.resummedResidualEnergyDensityAt
        approximation density position =
      framework.equationEightyThree.uniformGasResidualEnergyDensity
          (framework.equationEightyThree.densityValueAt density position) +
        framework.equationEightyThree.spatialIntegral
          (fun displacement =>
            EquationEightyThreeSymmetricDifferenceIntegrandAt
              framework.equationEightyThree density position displacement) +
          framework.equationEightyThree.divergenceRemainderAt
              approximation density position +
            framework.equationEightyThree.higherOrderRemainderAt
              approximation density position :=
  formula.1 position

/--
The local equation-(83) readout remains tied to the global residual
functional by the paper's equation-(64) integration step.
-/
theorem equation_eighty_three_retains_integrated_functional_bridge
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (density : Density)
    (formula :
      framework.EquationEightyThreePartialSummationFormulaAt
        approximation density) :
    framework.partialSummationValue approximation density =
      framework.equationEightyThree.spatialIntegral
        (fun position =>
          framework.equationEightyThree.resummedResidualEnergyDensityAt
            approximation density position) :=
  formula.2

theorem partial_summation_reproduces_both_limiting_expansions
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (nearlyUniform slowlyVarying : Density)
    (partialSummation :
      framework.partialSummation approximation)
    (nearExpansion :
      framework.exactNearlyUniformFunctionalExpansion nearlyUniform)
    (slowExpansion :
      framework.gradientExpansionObtained slowlyVarying)
    (formula :
      framework.EquationsEightyThreeAndEightyFourPartialSummationFormula
        approximation)
    (calculation :
      framework.PartialSummationCalculation
        approximation nearlyUniform slowlyVarying) :
    framework.partialSummationValue approximation nearlyUniform =
        framework.nearlyUniformExpansionValue nearlyUniform ∧
      framework.partialSummationValue approximation slowlyVarying =
        framework.slowlyVaryingGradientExpansionValue slowlyVarying := by
  have exactness :=
    framework.partial_summation_is_exact_in_both_declared_limits
      approximation nearlyUniform slowlyVarying partialSummation
        nearExpansion slowExpansion formula calculation
  constructor
  · exact exactness.1.trans nearExpansion
  · exact exactness.2.trans slowExpansion

theorem partial_summation_gives_stated_atomic_predictions
    (framework :
      DensityFunctionalFramework
        Potential GroundState Density Approximation)
    (approximation : Approximation)
    (partialSummation :
      framework.partialSummation approximation)
    (calculation :
      framework.PartialSummationAtomicPredictionCalculation approximation) :
    framework.predictsFiniteNuclearDensity approximation ∧
      framework.predictsAtomicShellOscillations approximation :=
  calculation partialSummation

namespace Countermodels

structure ReducedGradientValidityModel where
  relativeDensityGradientWaveNumberValue : Nat
  gradientCurvatureWaveNumberValue : Nat
  localFermiWaveNumberValue : Nat

def firstGradientScaleCondition
    (model : ReducedGradientValidityModel) : Prop :=
  model.relativeDensityGradientWaveNumberValue <
    model.localFermiWaveNumberValue

def secondGradientScaleCondition
    (model : ReducedGradientValidityModel) : Prop :=
  model.gradientCurvatureWaveNumberValue <
    model.localFermiWaveNumberValue

def bothGradientScaleConditions
    (model : ReducedGradientValidityModel) : Prop :=
  firstGradientScaleCondition model ∧
    secondGradientScaleCondition model

def smallGradientWithRapidCurvature : ReducedGradientValidityModel :=
  { relativeDensityGradientWaveNumberValue := 1
    gradientCurvatureWaveNumberValue := 3
    localFermiWaveNumberValue := 2 }

/--
Equation (81) alone does not supply equation (82). This is a logical
countermodel for collapsing the two necessary scale conditions, not a claim
that the paper exhibits a physical density with this behavior.
-/
theorem first_gradient_condition_alone_does_not_supply_full_gradient_validity :
    firstGradientScaleCondition smallGradientWithRapidCurvature ∧
      ¬bothGradientScaleConditions smallGradientWithRapidCurvature := by
  norm_num [firstGradientScaleCondition, secondGradientScaleCondition,
    bothGradientScaleConditions, smallGradientWithRapidCurvature]

def inconsistentEquationSixtyThreeData :
    GradientExpansionEquationSixtyThreeData Unit where
  densityValueAt := fun _ _ => 1
  densityGradientAt := fun _ _ _ => 0
  densityLaplacianAt := fun _ _ => 0
  uniformResidualEnergyDensity := fun _ => 0
  secondOrderGradientSquaredCoefficient := fun _ => 0
  fourthOrderLaplacianSquaredCoefficient := fun _ => 0
  fourthOrderLaplacianGradientSquaredCoefficient := fun _ => 0
  fourthOrderGradientQuarticCoefficient := fun _ => 0
  sixthOrderRemainderAt := fun _ _ => 0
  reducedGradientEnergyDensityAt := fun _ _ => 1
  spatialIntegral := fun _ => 0

/-- Positive local density and a vanishing local gradient do not fix (63). -/
def namedSlowlyVaryingGradientExpansion
    (data : GradientExpansionEquationSixtyThreeData Unit) : Prop :=
  0 < data.densityValueAt () electronGasOrigin ∧
    data.densityGradientAt () electronGasOrigin = electronGasOrigin

/--
A named slowly varying gradient expansion can hold while equation (63)'s
fourth-order local formula fails. The scalar invariants and remainder must
therefore remain explicit propositions rather than prose attached to a name.
-/
theorem named_gradient_expansion_does_not_supply_equation_sixty_three_formula :
    namedSlowlyVaryingGradientExpansion inconsistentEquationSixtyThreeData ∧
      ¬EquationSixtyThreeLocalGradientEnergyDensityFormulaAt
        inconsistentEquationSixtyThreeData () := by
  constructor
  · constructor
    · norm_num [namedSlowlyVaryingGradientExpansion,
        inconsistentEquationSixtyThreeData]
    · rfl
  · intro formula
    have atOrigin := formula (fun _ => 0)
    norm_num [
      EquationSixtyThreeLocalGradientEnergyDensityFormulaAt,
      EquationSixtyThreeGradientSquaredAt,
      electronGasDotProduct,
      inconsistentEquationSixtyThreeData] at atOrigin

structure ReducedDegenerateGroundState where
  stateIndex : Nat
  potentialSectorValue : Nat
  particleNumberValue : Nat
  densityIntegralValue : Nat
  stateEnergyValue : Int
  selectedGroundEnergyValue : Int

def degenerateGroundStateFor
    (state : ReducedDegenerateGroundState) (potentialSector : Nat) : Prop :=
  state.potentialSectorValue = potentialSector ∧
    state.densityIntegralValue = state.particleNumberValue ∧
      0 < state.particleNumberValue ∧
        state.stateEnergyValue = state.selectedGroundEnergyValue

def commonDegenerateDensity
    (state : ReducedDegenerateGroundState) : Nat :=
  state.densityIntegralValue

def leftDegenerateGroundState : ReducedDegenerateGroundState :=
  { stateIndex := 0
    potentialSectorValue := 0
    particleNumberValue := 1
    densityIntegralValue := 1
    stateEnergyValue := 0
    selectedGroundEnergyValue := 0 }

def rightDegenerateGroundState : ReducedDegenerateGroundState :=
  { stateIndex := 1
    potentialSectorValue := 0
    particleNumberValue := 1
    densityIntegralValue := 1
    stateEnergyValue := 0
    selectedGroundEnergyValue := 0 }

/--
Without the nondegeneracy restriction, two distinct ground-state labels can
occupy the same potential sector and have the same density. Density equality
alone therefore does not supply state uniqueness.
-/
theorem common_density_does_not_identify_degenerate_ground_states :
    degenerateGroundStateFor leftDegenerateGroundState 0 ∧
      degenerateGroundStateFor rightDegenerateGroundState 0 ∧
      commonDegenerateDensity leftDegenerateGroundState =
        commonDegenerateDensity rightDegenerateGroundState ∧
      leftDegenerateGroundState ≠ rightDegenerateGroundState := by
  norm_num [degenerateGroundStateFor, commonDegenerateDensity,
    leftDegenerateGroundState, rightDegenerateGroundState]

structure ReducedDensityCandidate where
  minimumDensityValue : Int
  densityIntegralValue : Nat
  particleNumberValue : Nat
  externalPotentialWitnessCount : Nat

def positiveNormalized
    (density : ReducedDensityCandidate) (particleNumber : Nat) : Prop :=
  0 ≤ density.minimumDensityValue ∧
    density.densityIntegralValue = particleNumber ∧
      density.particleNumberValue = particleNumber

def representable (density : ReducedDensityCandidate) : Prop :=
  0 < density.externalPotentialWitnessCount

def representableAtParticleNumber
    (density : ReducedDensityCandidate) (particleNumber : Nat) : Prop :=
  density.particleNumberValue = particleNumber ∧ representable density

def normalizedButNotRepresentable : ReducedDensityCandidate :=
  { minimumDensityValue := 0
    densityIntegralValue := 1
    particleNumberValue := 1
    externalPotentialWitnessCount := 0 }

theorem positive_normalized_density_need_not_be_ground_state_representable :
    positiveNormalized normalizedButNotRepresentable 1 ∧
      ¬representable normalizedButNotRepresentable := by
  norm_num [positiveNormalized, representable,
    normalizedButNotRepresentable]

/--
Positivity and integer normalization alone do not logically establish
ground-state representability. This is a scope countermodel, not an assertion
that the paper exhibits a physical nonrepresentable electron density.
-/
theorem positive_normalization_alone_does_not_entail_ground_state_representability :
    ¬PositiveNormalizationEntailsGroundStateRepresentability
      positiveNormalized representableAtParticleNumber := by
  intro entailment
  have impossible :=
    entailment normalizedButNotRepresentable 1
      (by norm_num [positiveNormalized, normalizedButNotRepresentable])
  norm_num [representableAtParticleNumber, representable,
    normalizedButNotRepresentable] at impossible

structure ReducedFootnoteDensity where
  minimumDensityValue : Int
  densityIntegralValue : Nat
  particleNumberValue : Nat
  perturbationOrderValue : Nat
  linearResponseObstructionCount : Nat
  pathologyCount : Nat
  exactPotentialWitnessCount : Nat

def firstOrderPerturbationAt
    (density : ReducedFootnoteDensity) (particleNumber : Nat) : Prop :=
  density.densityIntegralValue = particleNumber ∧
    0 ≤ density.minimumDensityValue ∧
      density.perturbationOrderValue = 1 ∧
        density.linearResponseObstructionCount = 0

def realizableToFirstOrderAt
    (density : ReducedFootnoteDensity) (particleNumber : Nat) : Prop :=
  density.densityIntegralValue = particleNumber ∧
    density.linearResponseObstructionCount = 0

def footnotePositiveNormalized
    (density : ReducedFootnoteDensity) (particleNumber : Nat) : Prop :=
  0 ≤ density.minimumDensityValue ∧
    density.densityIntegralValue = particleNumber ∧
      density.particleNumberValue = particleNumber

def footnoteNonpathological (density : ReducedFootnoteDensity) : Prop :=
  density.pathologyCount = 0

def exactlyRepresentableAt
    (density : ReducedFootnoteDensity) (particleNumber : Nat) : Prop :=
  density.particleNumberValue = particleNumber ∧
    0 < density.exactPotentialWitnessCount

def genericFootnoteDensity : ReducedFootnoteDensity :=
  { minimumDensityValue := 0
    densityIntegralValue := 1
    particleNumberValue := 1
    perturbationOrderValue := 2
    linearResponseObstructionCount := 1
    pathologyCount := 0
    exactPotentialWitnessCount := 0 }

/--
The local first-order realization statement does not logically establish the
authors' stronger generic nonpathological representability expectation.
-/
theorem first_order_representability_does_not_establish_generic_nonpathological_representability :
    FirstOrderPerturbativeRealizabilityAt
        firstOrderPerturbationAt realizableToFirstOrderAt 1 ∧
      ¬GenericNonpathologicalRepresentabilityAt
        footnotePositiveNormalized footnoteNonpathological
          exactlyRepresentableAt 1 := by
  constructor
  · intro density perturbative
    exact ⟨perturbative.1, perturbative.2.2.2⟩
  · intro generic
    have impossible :=
      generic genericFootnoteDensity
        (by norm_num [footnotePositiveNormalized, genericFootnoteDensity])
        (by norm_num [footnoteNonpathological, genericFootnoteDensity])
    norm_num [exactlyRepresentableAt, genericFootnoteDensity] at impossible

structure ReducedApproximationRegimeModel where
  relativeDensityVariationValue : Nat
  gradientWaveNumberValue : Nat
  localFermiWaveNumberValue : Nat
  exactResidualEnergyValue : Int
  proposedResidualEnergyValue : Int

def nearlyUniformRegime (model : ReducedApproximationRegimeModel) : Prop :=
  model.relativeDensityVariationValue = 0

def slowlyVaryingRegime (model : ReducedApproximationRegimeModel) : Prop :=
  model.gradientWaveNumberValue < model.localFermiWaveNumberValue

def approximationExact (model : ReducedApproximationRegimeModel) : Prop :=
  model.proposedResidualEnergyValue = model.exactResidualEnergyValue

def nearlyUniformSystem : ReducedApproximationRegimeModel :=
  { relativeDensityVariationValue := 0
    gradientWaveNumberValue := 3
    localFermiWaveNumberValue := 2
    exactResidualEnergyValue := 0
    proposedResidualEnergyValue := 0 }

def slowlyVaryingSystem : ReducedApproximationRegimeModel :=
  { relativeDensityVariationValue := 1
    gradientWaveNumberValue := 1
    localFermiWaveNumberValue := 2
    exactResidualEnergyValue := 0
    proposedResidualEnergyValue := 0 }

def actualSystem : ReducedApproximationRegimeModel :=
  { relativeDensityVariationValue := 1
    gradientWaveNumberValue := 3
    localFermiWaveNumberValue := 2
    exactResidualEnergyValue := 0
    proposedResidualEnergyValue := 1 }

def inconsistentEquationEightyThreeData :
    PartialSummationEquationEightyThreeData Unit Unit where
  densityValueAt := fun _ _ => 1
  uniformGasResidualEnergyDensity := fun _ => 0
  kernelAtLocalDensity := fun _ _ => 0
  boxVolume := 1
  reciprocalMomentumAt := fun _ _ => 0
  dielectricFunctionAtLocalDensity := fun _ _ => 1
  spatialIntegral := fun _ => 0
  resummedResidualEnergyDensityAt := fun _ _ _ => 1
  divergenceRemainderAt := fun _ _ _ => 0
  higherOrderRemainderAt := fun _ _ _ => 0

/-- Positive density and volume do not fix the partial-summation energy. -/
def namedPartialSummation
    (data : PartialSummationEquationEightyThreeData Unit Unit) : Prop :=
  0 < data.boxVolume ∧ 0 < data.densityValueAt () electronGasOrigin

/-- Positive box volume and local density do not exclude a zero Fourier mode. -/
def namedLocalDensityKernel
    (data : PartialSummationEquationEightyThreeData Unit Unit) : Prop :=
  0 < data.boxVolume ∧ 0 < data.densityValueAt () electronGasOrigin

/--
A named local-density kernel can hold while equation (84)'s positive-volume
Fourier formula fails. The reciprocal-momentum construction must therefore
remain an explicit proposition rather than a kernel label.
-/
theorem named_local_density_kernel_does_not_supply_equation_eighty_four_formula :
    namedLocalDensityKernel inconsistentEquationEightyThreeData ∧
      ¬EquationEightyFourLocalDensityKernelFormula
        inconsistentEquationEightyThreeData := by
  constructor
  · norm_num [namedLocalDensityKernel, inconsistentEquationEightyThreeData,
      electronGasOrigin]
  · intro formula
    have nonzeroMode := formula.2.1 0
    norm_num [inconsistentEquationEightyThreeData,
      electronGasMomentumSquared, electronGasDotProduct] at nonzeroMode

/--
A named partial-summation label can hold while the literal local
equation-(83) formula fails. The symmetric half-displacement formula must
therefore remain an explicit proposition, not prose attached to a name.
-/
theorem named_partial_summation_does_not_supply_equation_eighty_three_formula :
    namedPartialSummation inconsistentEquationEightyThreeData ∧
      ¬EquationEightyThreeLocalEnergyDensityFormulaAt
        inconsistentEquationEightyThreeData () () := by
  constructor
  · norm_num [namedPartialSummation, inconsistentEquationEightyThreeData,
      electronGasOrigin]
  · intro formula
    have atOrigin := formula (fun _ => 0)
    norm_num [
      EquationEightyThreeLocalEnergyDensityFormulaAt,
      EquationEightyThreeSymmetricDifferenceIntegrandAt,
      inconsistentEquationEightyThreeData,
      plusHalfDisplacement,
      minusHalfDisplacement] at atOrigin

theorem exactness_in_two_limits_does_not_imply_actual_system_accuracy :
    nearlyUniformRegime nearlyUniformSystem ∧
      approximationExact nearlyUniformSystem ∧
        slowlyVaryingRegime slowlyVaryingSystem ∧
          approximationExact slowlyVaryingSystem ∧
            ¬approximationExact actualSystem := by
  norm_num [nearlyUniformRegime, slowlyVaryingRegime, approximationExact,
    nearlyUniformSystem, slowlyVaryingSystem, actualSystem]

inductive TrialDensity where
  | selected
  | competitor
deriving DecidableEq

def trialFunctionalEnergy : TrialDensity → Real
  | .selected => 3
  | .competitor => 5

def claimedPhysicalGroundEnergy : Real := 0

/--
An energy functional can have a selected global minimizer while its minimum
value fails to equal an independently specified physical ground energy.
Thus the minimum inequality alone cannot replace equation (10)'s attainment
of the value `E`.
-/
theorem minimization_alone_does_not_identify_physical_ground_energy :
    (∀ density,
      trialFunctionalEnergy .selected ≤ trialFunctionalEnergy density) ∧
      trialFunctionalEnergy .selected ≠ claimedPhysicalGroundEnergy := by
  constructor
  · intro density
    cases density <;> norm_num [trialFunctionalEnergy]
  · norm_num [trialFunctionalEnergy, claimedPhysicalGroundEnergy]

inductive TestPotential where
  | first
  | second
deriving DecidableEq

def potentialDependentInternalEnergy : TestPotential → Unit → Real
  | .first, _ => 0
  | .second, _ => 1

/--
If the purported internal energy varies with the external potential while
the density is unchanged, no single density functional can equal it in both
systems. This isolates why the fixed kinetic and Coulomb operators belong to
the logical scope of theorem II.
-/
theorem potential_dependent_internal_energy_cannot_be_a_universal_density_functional :
    ¬∃ universalFunctional : Unit → Real,
      ∀ potential,
        universalFunctional () =
          potentialDependentInternalEnergy potential () := by
  rintro ⟨universalFunctional, universalAtEveryPotential⟩
  have atFirst := universalAtEveryPotential TestPotential.first
  have atSecond := universalAtEveryPotential TestPotential.second
  norm_num [potentialDependentInternalEnergy] at atFirst atSecond
  linarith

end Countermodels

end DensityFunctionalFramework

end PhysicsLogic.Papers.HohenbergKohn1964
