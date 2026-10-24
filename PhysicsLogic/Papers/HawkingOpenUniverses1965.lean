import PhysicsLogic.Framework.TrappedSurfaceIncompleteness
import PhysicsLogic.Framework.TrappedSurfaceStability
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

/-!
# Formal Logic of Hawking's 1965 Open-Universe Paper

This module parses Hawking's original argument for expanding spatially flat
or open cosmologies. A paper-local optical calculation shows that sufficiently
large two-spheres have both past-directed orthogonal null congruences
converging by a finite positive amount. The resulting past-trapped surface,
normal-energy and global-causal assumptions activate the same narrow
trapped-surface incompleteness route used by Penrose.

The local metric, past normals, area derivatives, density-radius criterion,
and finite-margin inference are calculated. Scale-factor evolution, the
Friedmann relation, ambient representation, pointwise perturbation estimates,
global singularity arguments, and the weaker-global-condition proposal retain
explicit hypotheses. The checked global result is past null geodesic
incompleteness, not an unqualified curvature-divergence theorem. The printed
and reconstructed normalized-screen scalars remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HawkingOpenUniverses1965

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

structure HawkingTypes where
  Description : Type u
  Spacetime : Type u
  Hypersurface : Type u
  Surface : Type u
  Boundary : Type u
  Direction : Type u
  Regime : Type u
  CurvatureClass : Type u
  ScaleFactor : Type u
  Density : Type u
  NullFamily : Type u
  Margin : Type u
  Perturbation : Type u
  Flow : Type u

inductive HawkingIncompletenessTheory where
  | expandingFlatOrOpenUniverseTheory

inductive HawkingIncompletenessWorld where
  | selectedHomogeneousOpenUniverse

/-- Typed source for Hawking's open-universe use of Penrose's theorem. -/
inductive HawkingDirectionalNullIncompletenessDerivation where
  | largePastTrappedSphereWithImportedPenroseReductio

/--
Typed source route for Hawking's finite-margin trapped-surface stability
argument.
-/
inductive HawkingTrappedSurfaceStabilityDerivation where
  | finiteConvergenceMarginPerturbation

/-- Source route for the perturbed, rather than homogeneous, past reductio. -/
inductive HawkingPerturbedDirectionalNullIncompletenessDerivation where
  | finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio

/-- Source route joining Hawking's large-sphere calculation to its perturbation. -/
inductive HawkingStabilityIncompletenessHandoffDerivation where
  | largeSphereTwoPastConvergencesFiniteMarginPerturbationImportedPenrose

/-- The four diagonal components in Hawking's Robertson-Walker equation (1). -/
inductive RobertsonWalkerMetricComponent where
  | cosmicTime
  | radial
  | polar
  | azimuthal
deriving DecidableEq, Repr

structure RobertsonWalkerMetricFormulaReadout where
  scaleFactorValue : Real
  comovingRadiusValue : Real
  polarAngleValue : Real
  curvatureIndexValue : Real
  metricCoefficientValueAt : RobertsonWalkerMetricComponent -> Real

namespace RobertsonWalkerMetricFormulaReadout

def FormulaDomainAt
    (readout : RobertsonWalkerMetricFormulaReadout) : Prop :=
  0 < readout.scaleFactorValue ∧
    0 < readout.comovingRadiusValue ∧
      (readout.curvatureIndexValue = 0 ∨
        readout.curvatureIndexValue = -1 ∨
          readout.curvatureIndexValue = 1) ∧
        0 < 1 - readout.curvatureIndexValue *
          readout.comovingRadiusValue ^ 2

/-- `ds^2=dt^2-R^2[dr^2/(1-Kr^2)+r^2(dtheta^2+sin^2(theta)dphi^2)]`. -/
def EquationOneAt
    (readout : RobertsonWalkerMetricFormulaReadout) : Prop :=
  readout.metricCoefficientValueAt .cosmicTime = 1 ∧
    readout.metricCoefficientValueAt .radial =
        -(readout.scaleFactorValue ^ 2 /
          (1 - readout.curvatureIndexValue *
            readout.comovingRadiusValue ^ 2)) ∧
      readout.metricCoefficientValueAt .polar =
          -(readout.scaleFactorValue ^ 2 *
            readout.comovingRadiusValue ^ 2) ∧
        readout.metricCoefficientValueAt .azimuthal =
          -(readout.scaleFactorValue ^ 2 *
            readout.comovingRadiusValue ^ 2 *
              Real.sin readout.polarAngleValue ^ 2)

def SourceFormulaAt
    (readout : RobertsonWalkerMetricFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧ readout.EquationOneAt

noncomputable def originalHyperbolicMetricReadout :
    RobertsonWalkerMetricFormulaReadout where
  scaleFactorValue := 2
  comovingRadiusValue := 1
  polarAngleValue := Real.pi / 2
  curvatureIndexValue := -1
  metricCoefficientValueAt := fun component =>
    match component with
    | .cosmicTime => 1
    | .radial => -2
    | .polar => -4
    | .azimuthal => -4

theorem original_hyperbolic_robertson_walker_metric_is_nonvacuously_realized :
    originalHyperbolicMetricReadout.SourceFormulaAt := by
  change
    (0 < (2 : Real) ∧ 0 < (1 : Real) ∧
      ((-1 : Real) = 0 ∨ (-1 : Real) = -1 ∨ (-1 : Real) = 1) ∧
        0 < 1 - (-1 : Real) * 1 ^ 2) ∧
      ((1 : Real) = 1 ∧
        (-2 : Real) = -(2 ^ 2 / (1 - (-1 : Real) * 1 ^ 2)) ∧
          (-4 : Real) = -(2 ^ 2 * 1 ^ 2) ∧
            (-4 : Real) =
              -(2 ^ 2 * 1 ^ 2 * Real.sin (Real.pi / 2) ^ 2))
  norm_num [Real.sin_pi_div_two]

end RobertsonWalkerMetricFormulaReadout

/-! The actual metric, past normals, and area variation are kept distinct
from the printed scalar normalization. The screen calculation uses the
standard coordinate Levi-Civita formula; it is not a global connection
construction or an author-approved correction of the Letter. -/

namespace RobertsonWalkerGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev RadialVector := Real × Real
abbrev CoordinateVector := RadialVector × (Real × Real)

def radialFactor (curvature radius : Real) : Real := 1 - curvature * radius ^ 2

def radialMetric (scale radius curvature : Real) (left right : RadialVector) : Real :=
  left.1 * right.1 - scale ^ 2 / radialFactor curvature radius * left.2 * right.2

def coordinateMetric (scale radius curvature angle : Real)
    (left right : CoordinateVector) : Real :=
  radialMetric scale radius curvature left.1 right.1 -
    (scale * radius) ^ 2 *
      (left.2.1 * right.2.1 + Real.sin angle ^ 2 * left.2.2 * right.2.2)

def futureTime : RadialVector := (1, 0)

def spatialOutward (scale radius curvature : Real) : RadialVector :=
  (0, Real.sqrt (radialFactor curvature radius) / scale)

def branchSign (outward : Bool) : Real := if outward then 1 else -1

def pastNormal (scale radius curvature : Real) (outward : Bool) : RadialVector :=
  (-1, branchSign outward * Real.sqrt (radialFactor curvature radius) / scale)

def PastNullAt (scale radius curvature : Real) (normal : RadialVector) : Prop :=
  normal ≠ 0 ∧ radialMetric scale radius curvature normal normal = 0 ∧
    radialMetric scale radius curvature futureTime normal < 0

def sphereArea (scale radius : Real) : Real := 4 * Real.pi * (scale * radius) ^ 2

def angularAreaIntegral (scale radius : Real) : Real :=
  ∫ angle in (0 : Real)..Real.pi,
    ∫ _azimuth in (0 : Real)..(2 * Real.pi), (scale * radius) ^ 2 * Real.sin angle

def areaAlongNormal (scale : Real -> Real) (time radius : Real)
    (normal : RadialVector) (parameter : Real) : Real :=
  sphereArea (scale (time + parameter * normal.1)) (radius + parameter * normal.2)

def areaExpansion (scale : Real -> Real) (time radius : Real) (normal : RadialVector) : Real :=
  deriv (areaAlongNormal scale time radius normal) 0 / sphereArea (scale time) radius

def halfAreaConvergence (scale : Real -> Real) (time radius : Real) (normal : RadialVector) : Real :=
  -areaExpansion scale time radius normal / 2

def printedConvergence (scale rate radius curvature : Real) (outward : Bool) : Real :=
  2 * rate / scale - branchSign outward * 2 * Real.sqrt (radialFactor curvature radius) /
    (radius * scale)

def BothPrintedConvergencesPositiveAt (scale rate radius curvature : Real) : Prop :=
  ∀ outward : Bool, 0 < printedConvergence scale rate radius curvature outward

def PastTrappedRoundSphereAt (scale : Real -> Real) (time radius curvature : Real) : Prop :=
  0 < scale time ∧ 0 < radius ∧
    (∀ outward : Bool, PastNullAt (scale time) radius curvature
      (pastNormal (scale time) radius curvature outward)) ∧
    ∀ outward : Bool,
      areaExpansion scale time radius (pastNormal (scale time) radius curvature outward) < 0

def FriedmannDensityAt (scale rate curvature density : Real) : Prop :=
  3 * (curvature + rate ^ 2) / scale ^ 2 = density

theorem the_time_and_outward_spatial_normals_are_orthonormal
    (scale radius curvature : Real) (scalePositive : 0 < scale)
    (regular : 0 < radialFactor curvature radius) :
    radialMetric scale radius curvature futureTime futureTime = 1 ∧
      radialMetric scale radius curvature (spatialOutward scale radius curvature)
        (spatialOutward scale radius curvature) = -1 ∧
      radialMetric scale radius curvature futureTime (spatialOutward scale radius curvature) = 0 := by
  have square := Real.sq_sqrt regular.le
  refine ⟨by simp [radialMetric, futureTime], ?_, by simp [radialMetric, futureTime, spatialOutward]⟩
  dsimp [radialMetric, spatialOutward]
  field_simp [scalePositive.ne', regular.ne']
  nlinarith

theorem the_two_normals_are_actual_past_null_directions
    (scale radius curvature : Real) (scalePositive : 0 < scale)
    (regular : 0 < radialFactor curvature radius) (outward : Bool) :
    PastNullAt scale radius curvature (pastNormal scale radius curvature outward) := by
  have square := Real.sq_sqrt regular.le
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have impossible := congrArg Prod.fst zero
    norm_num [pastNormal] at impossible
  · cases outward <;> dsimp [radialMetric, pastNormal, branchSign] <;>
      field_simp [scalePositive.ne', regular.ne'] <;> nlinarith
  · simp [radialMetric, pastNormal, futureTime]

theorem every_radial_normal_is_orthogonal_to_the_angular_tangent_plane
    (scale radius curvature angle : Real) (normal angular : Real × Real) :
    coordinateMetric scale radius curvature angle (normal, 0) (0, angular) = 0 := by
  simp [coordinateMetric, radialMetric]

theorem the_area_is_the_actual_angular_integral (scale radius : Real) :
    angularAreaIntegral scale radius = sphereArea scale radius := by
  simp only [angularAreaIntegral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have integrand : (fun angle : Real => 2 * Real.pi * ((scale * radius) ^ 2 * Real.sin angle)) =
      (fun angle : Real => (2 * Real.pi * (scale * radius) ^ 2) * Real.sin angle) := by
    funext angle
    ring
  rw [integrand, intervalIntegral.integral_const_mul, integral_sin]
  norm_num [sphereArea]
  ring

theorem the_normal_curve_has_the_actual_initial_area_derivative
    (scale : Real -> Real) (time rate radius : Real) (normal : RadialVector)
    (evolution : HasDerivAt scale rate time) :
    HasDerivAt (areaAlongNormal scale time radius normal)
      (8 * Real.pi * (scale time * radius) *
        (rate * normal.1 * radius + scale time * normal.2)) 0 := by
  have clock : HasDerivAt (fun parameter : Real => time + parameter * normal.1) normal.1 0 := by
    simpa using ((hasDerivAt_id (0 : Real)).mul_const normal.1).const_add time
  have scaleFlow : HasDerivAt (fun parameter : Real => scale (time + parameter * normal.1))
      (rate * normal.1) 0 := by
    have atClock : HasDerivAt scale rate (time + 0 * normal.1) := by simpa using evolution
    exact atClock.comp 0 clock
  have radiusFlow : HasDerivAt (fun parameter : Real => radius + parameter * normal.2) normal.2 0 := by
    simpa using ((hasDerivAt_id (0 : Real)).mul_const normal.2).const_add radius
  have differentiated := ((scaleFlow.mul radiusFlow).pow 2).const_mul (4 * Real.pi)
  convert differentiated using 1
  simp only [Pi.mul_apply, zero_mul, add_zero]
  ring

theorem the_relative_area_derivative_computes_the_expansion
    (scale : Real -> Real) (time rate radius : Real) (normal : RadialVector)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) :
    areaExpansion scale time radius normal =
      2 * (rate * normal.1 / scale time + normal.2 / radius) := by
  rw [areaExpansion, (the_normal_curve_has_the_actual_initial_area_derivative
    scale time rate radius normal evolution).deriv]
  dsimp [sphereArea]
  field_simp [scalePositive.ne', radiusPositive.ne', Real.pi_ne_zero]
  ring

theorem the_printed_convergence_is_minus_the_full_area_expansion
    (scale : Real -> Real) (time rate radius curvature : Real) (outward : Bool)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) :
    printedConvergence (scale time) rate radius curvature outward =
      -areaExpansion scale time radius (pastNormal (scale time) radius curvature outward) := by
  rw [the_relative_area_derivative_computes_the_expansion
    scale time rate radius _ evolution scalePositive radiusPositive]
  dsimp [printedConvergence, pastNormal]
  field_simp
  ring

theorem the_printed_convergence_is_twice_the_half_area_convention
    (scale : Real -> Real) (time rate radius curvature : Real) (outward : Bool)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) :
    printedConvergence (scale time) rate radius curvature outward =
      2 * halfAreaConvergence scale time radius (pastNormal (scale time) radius curvature outward) := by
  rw [the_printed_convergence_is_minus_the_full_area_expansion
    scale time rate radius curvature outward evolution scalePositive radiusPositive]
  dsimp [halfAreaConvergence]
  ring

theorem both_printed_convergences_are_positive_exactly_above_the_radial_term
    (scale rate radius curvature : Real) (scalePositive : 0 < scale)
    (ratePositive : 0 < rate) (radiusPositive : 0 < radius) :
    BothPrintedConvergencesPositiveAt scale rate radius curvature ↔
      Real.sqrt (radialFactor curvature radius) < rate * radius := by
  have factor (outward : Bool) : printedConvergence scale rate radius curvature outward =
      (2 / (scale * radius)) *
        (rate * radius - branchSign outward * Real.sqrt (radialFactor curvature radius)) := by
    dsimp [printedConvergence]
    field_simp
  have multiplier : 0 < 2 / (scale * radius) := div_pos (by norm_num) (mul_pos scalePositive radiusPositive)
  constructor
  · intro both
    have small := both true
    rw [factor] at small
    simpa only [branchSign, Bool.true_eq, ite_true, one_mul, sub_pos] using
      (mul_pos_iff_of_pos_left multiplier).mp small
  · intro large outward
    rw [factor]
    apply mul_pos multiplier
    cases outward
    · have nonnegative := Real.sqrt_nonneg (radialFactor curvature radius)
      simp only [branchSign, Bool.false_eq_true, ite_false, neg_mul, one_mul, sub_neg_eq_add]
      exact add_pos_of_pos_of_nonneg (mul_pos ratePositive radiusPositive) nonnegative
    · simpa [branchSign] using sub_pos.mpr large

theorem the_density_controls_the_exact_areal_radius_threshold
    (scale rate radius curvature density : Real) (scalePositive : 0 < scale)
    (ratePositive : 0 < rate) (radiusPositive : 0 < radius)
    (regular : 0 ≤ radialFactor curvature radius)
    (friedmann : FriedmannDensityAt scale rate curvature density) :
    BothPrintedConvergencesPositiveAt scale rate radius curvature ↔
      3 < density * (scale * radius) ^ 2 := by
  rw [both_printed_convergences_are_positive_exactly_above_the_radial_term
    scale rate radius curvature scalePositive ratePositive radiusPositive]
  have square := Real.sq_sqrt regular
  have equation : 3 * (curvature + rate ^ 2) = density * scale ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 scalePositive.ne')).mp friedmann
  have multiplied := congrArg (fun value : Real => value * radius ^ 2) equation
  have balance : density * (scale * radius) ^ 2 - 3 =
      3 * ((rate * radius) ^ 2 - radialFactor curvature radius) := by
    dsimp [radialFactor]
    nlinarith [multiplied]
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_pos ratePositive radiusPositive).le, square]
  constructor <;> intro comparison <;> linarith [balance]

theorem metric_area_trapping_is_the_printed_two_branch_condition
    (scale : Real -> Real) (time rate radius curvature : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) (regular : 0 < radialFactor curvature radius) :
    PastTrappedRoundSphereAt scale time radius curvature ↔
      BothPrintedConvergencesPositiveAt (scale time) rate radius curvature := by
  constructor
  · intro trapped outward
    rw [the_printed_convergence_is_minus_the_full_area_expansion
      scale time rate radius curvature outward evolution scalePositive radiusPositive]
    exact neg_pos.mpr (trapped.2.2.2 outward)
  · intro both
    refine ⟨scalePositive, radiusPositive,
      the_two_normals_are_actual_past_null_directions (scale time) radius curvature scalePositive regular, ?_⟩
    intro outward
    have positive := both outward
    rw [the_printed_convergence_is_minus_the_full_area_expansion
      scale time rate radius curvature outward evolution scalePositive radiusPositive] at positive
    exact neg_pos.mp positive

theorem positive_density_and_expansion_make_every_sufficiently_large_flat_or_open_sphere_trapped
    (scale : Real -> Real) (time rate curvature density : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (ratePositive : 0 < rate) (densityPositive : 0 < density)
    (flatOrOpen : curvature = 0 ∨ curvature = -1)
    (friedmann : FriedmannDensityAt (scale time) rate curvature density) :
    ∃ cutoff : Real, 0 ≤ cutoff ∧ ∀ radius : Real, cutoff < radius ->
      PastTrappedRoundSphereAt scale time radius curvature := by
  let cutoff := Real.sqrt (3 / density) / scale time
  have cutoffNonnegative : 0 ≤ cutoff := div_nonneg (Real.sqrt_nonneg _) scalePositive.le
  refine ⟨cutoff, cutoffNonnegative, ?_⟩
  intro radius large
  have radiusPositive : 0 < radius := lt_of_le_of_lt cutoffNonnegative large
  have regular : 0 < radialFactor curvature radius := by
    rcases flatOrOpen with rfl | rfl
    · norm_num [radialFactor]
    · dsimp [radialFactor]
      nlinarith [sq_nonneg radius]
  rw [metric_area_trapping_is_the_printed_two_branch_condition scale time rate radius curvature
    evolution scalePositive radiusPositive regular,
    the_density_controls_the_exact_areal_radius_threshold (scale time) rate radius curvature density
      scalePositive ratePositive radiusPositive regular.le friedmann]
  have arealLarge : Real.sqrt (3 / density) < scale time * radius := by
    simpa only [mul_comm] using (div_lt_iff₀ scalePositive).mp large
  have squared := (sq_lt_sq₀ (Real.sqrt_nonneg (3 / density))
    (mul_pos scalePositive radiusPositive).le).mpr arealLarge
  rw [Real.sq_sqrt (div_nonneg (by norm_num) densityPositive.le)] at squared
  simpa only [mul_comm] using (div_lt_iff₀ densityPositive).mp squared

theorem two_positive_branches_have_an_actual_uniform_finite_margin
    (scale rate radius curvature : Real) (scalePositive : 0 < scale)
    (radiusPositive : 0 < radius)
    (both : BothPrintedConvergencesPositiveAt scale rate radius curvature) :
    ∃ margin : Real, 0 < margin ∧ ∀ outward : Bool,
      margin ≤ printedConvergence scale rate radius curvature outward := by
  refine ⟨printedConvergence scale rate radius curvature true, both true, ?_⟩
  intro outward
  cases outward
  · have radialNonnegative : 0 ≤
        2 * Real.sqrt (radialFactor curvature radius) / (radius * scale) := by positivity
    simp only [printedConvergence, branchSign, Bool.false_eq_true, ite_false,
      ite_true, one_mul, neg_mul, neg_div, sub_neg_eq_add]
    linarith
  · exact le_refl _

theorem the_outward_printed_convergence_is_the_smaller_branch
    (scale rate radius curvature : Real) (scalePositive : 0 < scale)
    (radiusPositive : 0 < radius) (outward : Bool) :
    printedConvergence scale rate radius curvature true ≤
      printedConvergence scale rate radius curvature outward := by
  cases outward
  · have radialNonnegative : 0 ≤
        2 * Real.sqrt (radialFactor curvature radius) / (radius * scale) := by positivity
    simp only [printedConvergence, branchSign, Bool.false_eq_true, ite_false,
      ite_true, one_mul, neg_mul, neg_div, sub_neg_eq_add]
    linarith
  · exact le_refl _

theorem the_friedmann_root_uses_the_expanding_branch
    (scale rate curvature density : Real) (scalePositive : 0 < scale)
    (ratePositive : 0 < rate) (friedmann : FriedmannDensityAt scale rate curvature density) :
    0 ≤ density * scale ^ 2 / 3 - curvature ∧
      Real.sqrt (density * scale ^ 2 / 3 - curvature) = rate := by
  have equation : 3 * (curvature + rate ^ 2) = density * scale ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 scalePositive.ne')).mp friedmann
  have radicand : density * scale ^ 2 / 3 - curvature = rate ^ 2 := by linarith
  rw [radicand]
  exact ⟨sq_nonneg rate, by rw [Real.sqrt_sq_eq_abs, abs_of_pos ratePositive]⟩

def expandingScale (time : Real) : Real := 1 + time

def contractingScale (time : Real) : Real := 1 - time

theorem expanding_scale_has_its_actual_derivative : HasDerivAt expandingScale 1 0 := by
  simpa [expandingScale] using (hasDerivAt_id (0 : Real)).const_add 1

theorem contracting_scale_has_its_actual_derivative : HasDerivAt contractingScale (-1) 0 := by
  simpa [contractingScale] using (hasDerivAt_id (0 : Real)).const_sub 1

theorem the_large_flat_sphere_is_past_trapped : PastTrappedRoundSphereAt expandingScale 0 2 0 := by
  rw [metric_area_trapping_is_the_printed_two_branch_condition expandingScale 0 1 2 0
    expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) (by norm_num)
    (by norm_num [radialFactor])]
  intro outward
  cases outward <;> norm_num [printedConvergence, branchSign, radialFactor, expandingScale]

theorem the_printed_and_half_area_normalizations_are_not_identical :
    printedConvergence 1 1 2 0 true = 1 ∧
      halfAreaConvergence expandingScale 0 2 (pastNormal 1 2 0 true) = 1 / 2 := by
  have comparison := the_printed_convergence_is_twice_the_half_area_convention
    expandingScale 0 1 2 0 true expanding_scale_has_its_actual_derivative
    (by norm_num [expandingScale]) (by norm_num)
  norm_num [printedConvergence, branchSign, radialFactor, expandingScale] at comparison ⊢
  linarith

theorem the_small_flat_sphere_is_not_past_trapped : ¬PastTrappedRoundSphereAt expandingScale 0 (1 / 2) 0 := by
  rw [metric_area_trapping_is_the_printed_two_branch_condition expandingScale 0 1 (1 / 2) 0
    expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) (by norm_num)
    (by norm_num [radialFactor])]
  intro both
  have outward := both true
  norm_num [printedConvergence, branchSign, radialFactor, expandingScale] at outward

theorem the_marginal_flat_sphere_has_zero_outward_convergence :
    printedConvergence 1 1 1 0 true = 0 ∧ ¬PastTrappedRoundSphereAt expandingScale 0 1 0 := by
  refine ⟨by norm_num [printedConvergence, branchSign, radialFactor], ?_⟩
  rw [metric_area_trapping_is_the_printed_two_branch_condition expandingScale 0 1 1 0
    expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) (by norm_num)
    (by norm_num [radialFactor])]
  intro both
  have outward := both true
  norm_num [printedConvergence, branchSign, radialFactor, expandingScale] at outward

theorem zero_density_expansion_does_not_supply_any_past_trapped_sphere
    (radius : Real) (positive : 0 < radius) :
    FriedmannDensityAt 1 1 (-1) 0 ∧ ¬PastTrappedRoundSphereAt expandingScale 0 radius (-1) := by
  have regular : 0 < radialFactor (-1) radius := by
    dsimp [radialFactor]
    nlinarith [sq_nonneg radius]
  have friedmann : FriedmannDensityAt 1 1 (-1) 0 := by norm_num [FriedmannDensityAt]
  refine ⟨friedmann, ?_⟩
  rw [metric_area_trapping_is_the_printed_two_branch_condition expandingScale 0 1 radius (-1)
    expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) positive regular]
  simp only [expandingScale, add_zero]
  rw [the_density_controls_the_exact_areal_radius_threshold 1 1 radius (-1) 0
    (by norm_num) (by norm_num) positive regular.le friedmann]
  norm_num

theorem the_friedmann_density_relation_does_not_select_the_expanding_branch :
    FriedmannDensityAt 1 1 0 3 ∧ FriedmannDensityAt 1 (-1) 0 3 ∧
      PastTrappedRoundSphereAt expandingScale 0 2 0 ∧
        ¬PastTrappedRoundSphereAt contractingScale 0 2 0 := by
  refine ⟨by norm_num [FriedmannDensityAt], by norm_num [FriedmannDensityAt],
    the_large_flat_sphere_is_past_trapped, ?_⟩
  rw [metric_area_trapping_is_the_printed_two_branch_condition contractingScale 0 (-1) 2 0
    contracting_scale_has_its_actual_derivative (by norm_num [contractingScale]) (by norm_num)
    (by norm_num [radialFactor])]
  intro both
  have outward := both true
  norm_num [printedConvergence, branchSign, radialFactor, contractingScale] at outward


end
end RobertsonWalkerGeometry


namespace RobertsonWalkerGeometry.ScreenNormalization

set_option autoImplicit false
noncomputable section

def angularWeight (angle : Real) (azimuthal : Bool) : Real :=
  if azimuthal then Real.sin angle ^ 2 else 1

def angularBasis (azimuthal : Bool) : Real × Real :=
  if azimuthal then (0, 1) else (1, 0)

def angularMetricEntry (scale radius angle : Real) (azimuthal : Bool) : Real :=
  -(scale * radius) ^ 2 * angularWeight angle azimuthal

def inverseRadialMetricEntry (scale radius curvature : Real) : Real :=
  -radialFactor curvature radius / scale ^ 2

/-- The angular Christoffel entries obtained from the diagonal metric:
Gamma^t_aa = -partial_t g_aa/2 and Gamma^r_aa = -g^rr partial_r g_aa/2. -/
def timeAngularConnection (scale : Real -> Real) (time radius angle : Real)
    (azimuthal : Bool) : Real :=
  -deriv (fun clock => angularMetricEntry (scale clock) radius angle azimuthal) time / 2

def radialAngularConnection (scale radius curvature angle : Real) (azimuthal : Bool) : Real :=
  -inverseRadialMetricEntry scale radius curvature *
    deriv (fun coordinate => angularMetricEntry scale coordinate angle azimuthal) radius / 2

def angularNormalCovariantDerivative (scale : Real -> Real)
    (time radius curvature angle : Real) (outward azimuthal : Bool) : Real :=
  -(timeAngularConnection scale time radius angle azimuthal *
      radialMetric (scale time) radius curvature (pastNormal (scale time) radius curvature outward) (1, 0) +
    radialAngularConnection (scale time) radius curvature angle azimuthal *
      radialMetric (scale time) radius curvature (pastNormal (scale time) radius curvature outward) (0, 1))

/-- Components of (s + i t)/sqrt(2), with s and t the angular unit vectors. -/
def normalizedScreen (scale radius angle : Real) : Bool -> Complex
  | false => ((1 / (Real.sqrt 2 * scale * radius) : Real) : Complex)
  | true => Complex.I * ((1 / (Real.sqrt 2 * scale * radius * Real.sin angle) : Real) : Complex)

def screenConvergence (scale : Real -> Real) (time radius curvature angle : Real) (outward : Bool) : Real :=
  ∑ azimuthal : Bool,
    angularNormalCovariantDerivative scale time radius curvature angle outward azimuthal *
      Complex.normSq (normalizedScreen (scale time) radius angle azimuthal)

theorem the_angular_entries_are_from_the_displayed_metric
    (scale radius curvature angle : Real) (azimuthal : Bool) :
    angularMetricEntry scale radius angle azimuthal =
      coordinateMetric scale radius curvature angle (0, angularBasis azimuthal) (0, angularBasis azimuthal) := by
  cases azimuthal <;> simp [angularMetricEntry, angularWeight, angularBasis, coordinateMetric, radialMetric]

theorem the_radial_inverse_inverts_the_actual_radial_entry
    (scale radius curvature : Real) (positive : 0 < scale) (regular : 0 < radialFactor curvature radius) :
    inverseRadialMetricEntry scale radius curvature *
      radialMetric scale radius curvature (0, 1) (0, 1) = 1 := by
  unfold inverseRadialMetricEntry radialMetric
  dsimp
  field_simp [positive.ne', regular.ne']
  ring

theorem the_angular_metric_partials_are_actual_derivatives
    (scale : Real -> Real) (time rate radius angle : Real) (azimuthal : Bool)
    (evolution : HasDerivAt scale rate time) :
    deriv (fun clock => angularMetricEntry (scale clock) radius angle azimuthal) time =
      -2 * scale time * rate * radius ^ 2 * angularWeight angle azimuthal ∧
    deriv (fun coordinate => angularMetricEntry (scale time) coordinate angle azimuthal) radius =
      -2 * scale time ^ 2 * radius * angularWeight angle azimuthal := by
  constructor
  · have actual := (((evolution.mul_const radius).pow 2).neg).mul_const (angularWeight angle azimuthal)
    convert actual.deriv using 1
    dsimp [angularMetricEntry]
    ring
  · have actual := ((((hasDerivAt_id radius).const_mul (scale time)).pow 2).neg).mul_const
      (angularWeight angle azimuthal)
    convert actual.deriv using 1
    dsimp [angularMetricEntry]
    ring

theorem the_angular_connection_is_computed_from_metric_partials
    (scale : Real -> Real) (time rate radius curvature angle : Real) (azimuthal : Bool)
    (evolution : HasDerivAt scale rate time) (positive : 0 < scale time) :
    timeAngularConnection scale time radius angle azimuthal =
      scale time * rate * radius ^ 2 * angularWeight angle azimuthal ∧
    radialAngularConnection (scale time) radius curvature angle azimuthal =
      -radius * radialFactor curvature radius * angularWeight angle azimuthal := by
  obtain ⟨timePartial, radialPartial⟩ :=
    the_angular_metric_partials_are_actual_derivatives scale time rate radius angle azimuthal evolution
  constructor
  · unfold timeAngularConnection
    rw [timePartial]
    ring
  · unfold radialAngularConnection inverseRadialMetricEntry
    rw [radialPartial]
    field_simp [positive.ne']

theorem the_lowered_past_normal_has_the_computed_angular_covariant_derivative
    (scale : Real -> Real) (time rate radius curvature angle : Real) (outward azimuthal : Bool)
    (evolution : HasDerivAt scale rate time) (positive : 0 < scale time)
    (regular : 0 < radialFactor curvature radius) :
    angularNormalCovariantDerivative scale time radius curvature angle outward azimuthal =
      scale time * radius * (rate * radius - branchSign outward * Real.sqrt (radialFactor curvature radius)) *
        angularWeight angle azimuthal := by
  obtain ⟨timeConnection, radialConnection⟩ :=
    the_angular_connection_is_computed_from_metric_partials scale time rate radius curvature angle azimuthal
      evolution positive
  unfold angularNormalCovariantDerivative
  rw [timeConnection, radialConnection]
  dsimp [radialMetric, pastNormal]
  field_simp [positive.ne', regular.ne']
  ring

theorem each_normalized_screen_component_has_half_the_angular_weight
    (scale radius angle : Real) (azimuthal : Bool)
    (positiveScale : 0 < scale) (positiveRadius : 0 < radius) (regularAngle : Real.sin angle ≠ 0) :
    angularWeight angle azimuthal * Complex.normSq (normalizedScreen scale radius angle azimuthal) =
      1 / (2 * (scale * radius) ^ 2) := by
  have rootPositive : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have rootSquare : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases azimuthal
  · dsimp [angularWeight, normalizedScreen]
    rw [Complex.normSq_ofReal]
    field_simp [positiveScale.ne', positiveRadius.ne', rootPositive.ne', rootSquare]
    exact rootSquare.symm
  · dsimp [angularWeight, normalizedScreen]
    rw [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
    field_simp [positiveScale.ne', positiveRadius.ne', regularAngle, rootPositive.ne', rootSquare]
    exact rootSquare.symm

theorem the_complex_screen_is_actually_unit_normalized
    (scale radius angle : Real)
    (positiveScale : 0 < scale) (positiveRadius : 0 < radius) (regularAngle : Real.sin angle ≠ 0) :
    (∑ azimuthal : Bool,
      angularMetricEntry scale radius angle azimuthal *
        Complex.normSq (normalizedScreen scale radius angle azimuthal)) = -1 := by
  have each (azimuthal : Bool) :
      angularMetricEntry scale radius angle azimuthal *
        Complex.normSq (normalizedScreen scale radius angle azimuthal) = -(1 / 2 : Real) := by
    unfold angularMetricEntry
    rw [mul_assoc, each_normalized_screen_component_has_half_the_angular_weight
      scale radius angle azimuthal positiveScale positiveRadius regularAngle]
    field_simp [positiveScale.ne', positiveRadius.ne']
  simp [each]

theorem the_normalized_screen_contraction_has_the_half_area_value
    (scale : Real -> Real) (time rate radius curvature angle : Real) (outward : Bool)
    (evolution : HasDerivAt scale rate time) (positiveScale : 0 < scale time)
    (positiveRadius : 0 < radius) (regular : 0 < radialFactor curvature radius)
    (regularAngle : Real.sin angle ≠ 0) :
    screenConvergence scale time radius curvature angle outward =
      rate / scale time - branchSign outward * Real.sqrt (radialFactor curvature radius) / (radius * scale time) := by
  have each (azimuthal : Bool) :
      angularNormalCovariantDerivative scale time radius curvature angle outward azimuthal *
          Complex.normSq (normalizedScreen (scale time) radius angle azimuthal) =
        (rate / scale time - branchSign outward * Real.sqrt (radialFactor curvature radius) /
          (radius * scale time)) / 2 := by
    rw [the_lowered_past_normal_has_the_computed_angular_covariant_derivative
      scale time rate radius curvature angle outward azimuthal evolution positiveScale regular,
      mul_assoc, each_normalized_screen_component_has_half_the_angular_weight
        (scale time) radius angle azimuthal positiveScale positiveRadius regularAngle]
    field_simp [positiveScale.ne', positiveRadius.ne']
  unfold screenConvergence
  simp only [Fintype.sum_bool, each]
  ring

theorem the_printed_scalar_is_twice_the_normalized_screen_contraction
    (scale : Real -> Real) (time rate radius curvature angle : Real) (outward : Bool)
    (evolution : HasDerivAt scale rate time) (positiveScale : 0 < scale time)
    (positiveRadius : 0 < radius) (regular : 0 < radialFactor curvature radius)
    (regularAngle : Real.sin angle ≠ 0) :
    printedConvergence (scale time) rate radius curvature outward =
      2 * screenConvergence scale time radius curvature angle outward := by
  rw [the_normalized_screen_contraction_has_the_half_area_value
    scale time rate radius curvature angle outward evolution positiveScale positiveRadius regular regularAngle]
  unfold printedConvergence
  ring

def angularMetricTensor (scale radius angle : Real) (first second : Bool) : Real :=
  if first = second then angularMetricEntry scale radius angle first else 0

def angularCovariantTensor (scale : Real -> Real) (time radius curvature angle : Real)
    (outward first second : Bool) : Real :=
  -((-deriv (fun clock => angularMetricTensor (scale clock) radius angle first second) time / 2) *
      radialMetric (scale time) radius curvature (pastNormal (scale time) radius curvature outward) (1, 0) +
    (-inverseRadialMetricEntry (scale time) radius curvature *
      deriv (fun coordinate => angularMetricTensor (scale time) coordinate angle first second) radius / 2) *
      radialMetric (scale time) radius curvature (pastNormal (scale time) radius curvature outward) (0, 1))

def complexScreenProjection (scale : Real -> Real) (time radius curvature angle : Real) (outward : Bool) : Complex :=
  ∑ first : Bool, ∑ second : Bool,
    (angularCovariantTensor scale time radius curvature angle outward first second : Complex) *
      normalizedScreen (scale time) radius angle first *
        star (normalizedScreen (scale time) radius angle second)

theorem the_full_angular_metric_tensor_is_the_displayed_coordinate_metric
    (scale radius curvature angle : Real) (first second : Bool) :
    angularMetricTensor scale radius angle first second =
      coordinateMetric scale radius curvature angle (0, angularBasis first) (0, angularBasis second) := by
  cases first <;> cases second <;>
    simp [angularMetricTensor, angularMetricEntry, angularWeight, angularBasis, coordinateMetric, radialMetric]

theorem the_computed_angular_covariant_tensor_has_no_mixed_entry
    (scale : Real -> Real) (time radius curvature angle : Real) (outward first second : Bool) :
    angularCovariantTensor scale time radius curvature angle outward first second =
      if first = second then angularNormalCovariantDerivative scale time radius curvature angle outward first else 0 := by
  by_cases same : first = second
  · subst second
    simp [angularCovariantTensor, angularMetricTensor, angularNormalCovariantDerivative,
      timeAngularConnection, radialAngularConnection]
  · simp [angularCovariantTensor, angularMetricTensor, same]

theorem the_actual_complex_projection_is_the_real_screen_convergence
    (scale : Real -> Real) (time radius curvature angle : Real) (outward : Bool) :
    complexScreenProjection scale time radius curvature angle outward =
      (screenConvergence scale time radius curvature angle outward : Complex) := by
  simp [complexScreenProjection, screenConvergence,
    the_computed_angular_covariant_tensor_has_no_mixed_entry,
    mul_assoc, Complex.mul_conj]

theorem an_actual_past_trapped_sphere_separates_the_two_normalizations :
    PastTrappedRoundSphereAt expandingScale 0 2 0 ∧
      screenConvergence expandingScale 0 2 0 (Real.pi / 2) true = 1 / 2 ∧
      complexScreenProjection expandingScale 0 2 0 (Real.pi / 2) true = (1 / 2 : Complex) ∧
      printedConvergence (expandingScale 0) 1 2 0 true = 1 := by
  have evolution : HasDerivAt expandingScale 1 0 := by
    simpa [expandingScale] using (hasDerivAt_id (0 : Real)).const_add 1
  have computed := the_printed_scalar_is_twice_the_normalized_screen_contraction
    expandingScale 0 1 2 0 (Real.pi / 2) true evolution
      (by norm_num [expandingScale]) (by norm_num)
      (by simpa only [radialFactor, zero_mul, sub_zero] using (zero_lt_one : (0 : Real) < 1)) (by simp)
  have printed : printedConvergence (expandingScale 0) 1 2 0 true = 1 := by
    simpa only [expandingScale, add_zero] using the_printed_and_half_area_normalizations_are_not_identical.1
  have value : screenConvergence expandingScale 0 2 0 (Real.pi / 2) true = 1 / 2 := by
    rw [printed] at computed
    linarith
  refine ⟨the_large_flat_sphere_is_past_trapped, value, ?_, printed⟩
  rw [the_actual_complex_projection_is_the_real_screen_convergence, value]
  norm_num

theorem literal_scalar_identification_would_exclude_strict_convergence
    (scale : Real -> Real) (time rate radius curvature angle : Real) (outward : Bool)
    (evolution : HasDerivAt scale rate time) (positiveScale : 0 < scale time)
    (positiveRadius : 0 < radius) (regular : 0 < radialFactor curvature radius)
    (regularAngle : Real.sin angle ≠ 0)
    (literalIdentification : printedConvergence (scale time) rate radius curvature outward =
      screenConvergence scale time radius curvature angle outward) :
    ¬0 < printedConvergence (scale time) rate radius curvature outward := by
  have doubled := the_printed_scalar_is_twice_the_normalized_screen_contraction
    scale time rate radius curvature angle outward evolution positiveScale positiveRadius regular regularAngle
  linarith

theorem converting_the_normalization_preserves_strict_positivity
    (scale : Real -> Real) (time rate radius curvature angle : Real) (outward : Bool)
    (evolution : HasDerivAt scale rate time) (positiveScale : 0 < scale time)
    (positiveRadius : 0 < radius) (regular : 0 < radialFactor curvature radius)
    (regularAngle : Real.sin angle ≠ 0) :
    0 < printedConvergence (scale time) rate radius curvature outward ↔
      0 < screenConvergence scale time radius curvature angle outward := by
  rw [the_printed_scalar_is_twice_the_normalized_screen_contraction
    scale time rate radius curvature angle outward evolution positiveScale positiveRadius regular regularAngle]
  constructor <;> intro positive <;> linarith

end
end RobertsonWalkerGeometry.ScreenNormalization

namespace RobertsonWalkerGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Framework.NullSurfaceGeometry
open scoped Manifold

/-- Components in a null frame with metric 2 du dv - dx^2 - dy^2.
The distinguished time direction is still the unit future-directed one. -/
def radialInNullFrame (scale radius curvature : Real) (vector : RadialVector) : NormalCoordinate :=
  ![vector.1 + scale / Real.sqrt (radialFactor curvature radius) * vector.2,
    (vector.1 - scale / Real.sqrt (radialFactor curvature radius) * vector.2) / 2, 0, 0]

def normalAreaReadout (scale : Real -> Real) (time radius curvature : Real) : NullSurfaceReadout where
  Point := RoundPoint
  topology := inferInstance
  charts := inferInstance
  frameAt := fun _ => LinearEquiv.refl Real NormalCoordinate
  futureTimeAt := fun _ => ![1, 1 / 2, 0, 0]
  tangentAt := fun _ index => if index = 0 then ![0, 0, 1, 0] else ![0, 0, 0, 1]
  normalAt := fun _ outward => if outward then ![0, -1, 0, 0] else ![-2, 0, 0, 0]
  initialParameter := 0
  areaNearAt := fun _ displacement =>
    sphereArea (scale (time + displacement 0 / 2 + displacement 1))
      (radius + Real.sqrt (radialFactor curvature radius) / scale time *
        (displacement 0 / 2 - displacement 1))
  normalFlowAt := fun _ outward parameter =>
    parameter • (if outward then ![0, -1, 0, 0] else ![-2, 0, 0, 0])

theorem the_radial_null_frame_preserves_the_displayed_metric
    (scale radius curvature : Real) (left right : RadialVector)
    (regular : 0 < radialFactor curvature radius) :
    nullFrameMetric (radialInNullFrame scale radius curvature left)
      (radialInNullFrame scale radius curvature right) =
        radialMetric scale radius curvature left right := by
  calc
    _ = left.1 * right.1 -
        (scale / Real.sqrt (radialFactor curvature radius)) ^ 2 * left.2 * right.2 := by
      dsimp [nullFrameMetric, radialInNullFrame]
      ring
    _ = _ := by
      rw [div_pow, Real.sq_sqrt regular.le]
      rfl

theorem the_readout_normals_are_the_actual_inward_and_outward_past_normals
    (scale : Real -> Real) (time radius curvature : Real)
    (scalePositive : 0 < scale time) (regular : 0 < radialFactor curvature radius)
    (point : RoundPoint) (outward : Bool) :
    radialInNullFrame (scale time) radius curvature
      (pastNormal (scale time) radius curvature outward) =
        (normalAreaReadout scale time radius curvature).normalAt point outward := by
  have rootNonzero := (Real.sqrt_pos.mpr regular).ne'
  funext index
  fin_cases index <;> cases outward <;>
    simp [radialInNullFrame, pastNormal, branchSign, normalAreaReadout]
  all_goals field_simp [scalePositive.ne', rootNonzero] <;> ring

theorem the_readout_has_an_actual_closed_two_sphere
    (scale : Real -> Real) (time radius curvature : Real) :
    (normalAreaReadout scale time radius curvature).ClosedSurfaceDomainAt := by
  change Nonempty RoundPoint ∧ CompactSpace RoundPoint ∧ T2Space RoundPoint ∧
    IsManifold (𝓡 2) 1 RoundPoint
  refine ⟨?_, inferInstance, inferInstance, inferInstance⟩
  exact (NormedSpace.sphere_nonempty.mpr (show (0 : Real) ≤ 1 by norm_num)).coe_sort

theorem the_readout_has_regular_past_normal_area_geometry
    (scale : Real -> Real) (time rate radius curvature : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) :
    (normalAreaReadout scale time radius curvature).RegularGeometryAt .past := by
  refine ⟨the_readout_has_an_actual_closed_two_sphere scale time radius curvature, ?_⟩
  dsimp only [NullSurfaceReadout.metricAt, normalAreaReadout, LinearEquiv.refl_apply]
  intro point
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [NullSurfaceReadout.metricAt, nullFrameMetric, normalAreaReadout,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · intro first second nonzero
    have positive : 0 < first ^ 2 + second ^ 2 := by
      by_cases zero : first = 0
      · have secondNonzero : second ≠ 0 := by
          intro secondZero
          exact nonzero (by simp [zero, secondZero])
        simpa [zero] using sq_pos_of_ne_zero secondNonzero
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero zero) (sq_nonneg second)
    norm_num [NullSurfaceReadout.metricAt, nullFrameMetric, normalAreaReadout,
      Matrix.cons_val_two, Matrix.cons_val_three]
    nlinarith
  · norm_num [NullSurfaceReadout.metricAt, nullFrameMetric, normalAreaReadout,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · intro outward
    refine ⟨?_, ?_, ?_⟩
    · cases outward <;> norm_num [NullSurfaceReadout.metricAt, nullFrameMetric, normalAreaReadout,
      Matrix.cons_val_two, Matrix.cons_val_three]
    · cases outward <;> norm_num [NullSurfaceReadout.metricAt, nullFrameMetric, normalAreaReadout,
      Matrix.cons_val_two, Matrix.cons_val_three]
    · intro tangent
      fin_cases tangent <;> cases outward <;>
        norm_num [NullSurfaceReadout.metricAt, nullFrameMetric, normalAreaReadout,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · dsimp only [NullSurfaceReadout.InitialNormalAreaAt, NullSurfaceReadout.initialAreaAt, normalAreaReadout]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.zero_apply, zero_div, add_zero, sub_self, mul_zero]
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (mul_pos scalePositive radiusPositive))
    · have clock : DifferentiableAt Real
          (fun displacement : NormalCoordinate => time + displacement 0 / 2 + displacement 1) 0 := by
        fun_prop
      have scaleAtClock : DifferentiableAt Real scale
          (time + (0 : NormalCoordinate) 0 / 2 + (0 : NormalCoordinate) 1) := by
        simpa using evolution.differentiableAt
      have scaleDifferentiable := scaleAtClock.comp 0 clock
      have radiusDifferentiable : DifferentiableAt Real
          (fun displacement : NormalCoordinate =>
            radius + Real.sqrt (radialFactor curvature radius) / scale time *
              (displacement 0 / 2 - displacement 1)) 0 := by fun_prop
      exact ((scaleDifferentiable.mul radiusDifferentiable).pow 2).const_mul (4 * Real.pi)
    · intro outward
      refine ⟨by simp, ?_⟩
      simpa using (hasDerivAt_id (0 : Real)).smul_const
        (if outward then (![0, -1, 0, 0] : NormalCoordinate) else ![-2, 0, 0, 0])

theorem the_readout_area_curve_is_the_original_normal_pullback
    (scale : Real -> Real) (time radius curvature : Real)
    (point : RoundPoint) (outward : Bool) :
    (normalAreaReadout scale time radius curvature).areaAt point outward =
      areaAlongNormal scale time radius (pastNormal (scale time) radius curvature outward) := by
  funext parameter
  cases outward <;>
    simp [NullSurfaceReadout.areaAt, normalAreaReadout, areaAlongNormal, pastNormal, branchSign]
  all_goals congr 2 <;> ring

theorem the_readout_expansion_uses_the_original_metric_area
    (scale : Real -> Real) (time radius curvature : Real)
    (point : RoundPoint) (outward : Bool) :
    (normalAreaReadout scale time radius curvature).expansionAt point outward =
      areaExpansion scale time radius (pastNormal (scale time) radius curvature outward) := by
  rw [NullSurfaceReadout.expansionAt, the_readout_area_curve_is_the_original_normal_pullback]
  simp [areaExpansion, NullSurfaceReadout.initialAreaAt, normalAreaReadout]

theorem the_printed_scalar_is_twice_the_shared_computed_convergence
    (scale : Real -> Real) (time rate radius curvature : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) (point : RoundPoint) (outward : Bool) :
    printedConvergence (scale time) rate radius curvature outward =
      2 * (normalAreaReadout scale time radius curvature).convergenceAt point outward := by
  rw [the_printed_convergence_is_minus_the_full_area_expansion
    scale time rate radius curvature outward evolution scalePositive radiusPositive]
  rw [NullSurfaceReadout.convergenceAt, the_readout_expansion_uses_the_original_metric_area]
  ring

theorem the_metric_calculation_realizes_nonvacuous_shared_past_trapping
    (scale : Real -> Real) (time rate radius curvature : Real)
    (evolution : HasDerivAt scale rate time)
    (trapped : PastTrappedRoundSphereAt scale time radius curvature) :
    (normalAreaReadout scale time radius curvature).NonvacuousOrientedTrappingAt .past := by
  refine ⟨the_readout_has_regular_past_normal_area_geometry scale time rate radius curvature
    evolution trapped.1 trapped.2.1, ?_⟩
  intro point outward
  rw [the_readout_expansion_uses_the_original_metric_area]
  exact trapped.2.2.2 outward

theorem shared_round_trapping_is_the_metric_area_condition
    (scale : Real -> Real) (time rate radius curvature : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (radiusPositive : 0 < radius) (regular : 0 < radialFactor curvature radius) :
    (normalAreaReadout scale time radius curvature).NonvacuousOrientedTrappingAt .past ↔
      PastTrappedRoundSphereAt scale time radius curvature := by
  constructor
  · intro trapped
    refine ⟨scalePositive, radiusPositive,
      the_two_normals_are_actual_past_null_directions (scale time) radius curvature scalePositive regular, ?_⟩
    intro outward
    obtain ⟨point⟩ := trapped.1.1.1
    have negative := trapped.2 point outward
    rw [the_readout_expansion_uses_the_original_metric_area] at negative
    exact negative
  · exact the_metric_calculation_realizes_nonvacuous_shared_past_trapping
      scale time rate radius curvature evolution

theorem shared_past_trapping_has_the_exact_density_radius_threshold
    (scale : Real -> Real) (time rate radius curvature density : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (ratePositive : 0 < rate) (radiusPositive : 0 < radius)
    (regular : 0 < radialFactor curvature radius)
    (friedmann : FriedmannDensityAt (scale time) rate curvature density) :
    (normalAreaReadout scale time radius curvature).NonvacuousOrientedTrappingAt .past ↔
      3 < density * (scale time * radius) ^ 2 := by
  rw [shared_round_trapping_is_the_metric_area_condition scale time rate radius curvature
    evolution scalePositive radiusPositive regular,
    metric_area_trapping_is_the_printed_two_branch_condition scale time rate radius curvature
      evolution scalePositive radiusPositive regular,
    the_density_controls_the_exact_areal_radius_threshold (scale time) rate radius curvature density
      scalePositive ratePositive radiusPositive regular.le friedmann]

theorem positive_density_provides_closed_shared_trapping_at_every_sufficiently_large_radius
    (scale : Real -> Real) (time rate curvature density : Real)
    (evolution : HasDerivAt scale rate time) (scalePositive : 0 < scale time)
    (ratePositive : 0 < rate) (densityPositive : 0 < density)
    (flatOrOpen : curvature = 0 ∨ curvature = -1)
    (friedmann : FriedmannDensityAt (scale time) rate curvature density) :
    ∃ cutoff : Real, 0 ≤ cutoff ∧ ∀ radius : Real, cutoff < radius ->
      (normalAreaReadout scale time radius curvature).NonvacuousOrientedTrappingAt .past := by
  obtain ⟨cutoff, nonnegative, beyond⟩ :=
    positive_density_and_expansion_make_every_sufficiently_large_flat_or_open_sphere_trapped
      scale time rate curvature density evolution scalePositive ratePositive densityPositive flatOrOpen friedmann
  exact ⟨cutoff, nonnegative, fun radius large =>
    the_metric_calculation_realizes_nonvacuous_shared_past_trapping
      scale time rate radius curvature evolution (beyond radius large)⟩

end

end RobertsonWalkerGeometry

namespace RobertsonWalkerGeometry.PerturbationGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Framework.NullSurfaceGeometry

def reference : NullSurfaceReadout := normalAreaReadout expandingScale 0 2 0

/-- Local angular-area changes leave the metric and null normals at the
initial sphere unchanged. Ambient Einstein evolution is not asserted. -/
def perturbedReadout (offset : RoundPoint -> Bool -> Real) : NullSurfaceReadout :=
  { reference with
    areaNearAt := fun point displacement =>
      reference.areaNearAt point displacement *
        Real.exp (offset point false * displacement 0 + 2 * offset point true * displacement 1) }

theorem reference_is_regular : reference.RegularGeometryAt .past :=
  the_readout_has_regular_past_normal_area_geometry expandingScale 0 1 2 0
    expanding_scale_has_its_actual_derivative (by norm_num [expandingScale]) (by norm_num)

theorem initial_area_is_unchanged (offset : RoundPoint -> Bool -> Real) (point : RoundPoint) :
    (perturbedReadout offset).initialAreaAt point = reference.initialAreaAt point := by
  simp [NullSurfaceReadout.initialAreaAt, perturbedReadout]

theorem actual_area_perturbations_retain_regular_past_normals
    (offset : RoundPoint -> Bool -> Real) : (perturbedReadout offset).RegularGeometryAt .past := by
  refine ⟨reference_is_regular.1, ?_⟩
  intro point
  have source := reference_is_regular.2 point
  refine ⟨source.1, source.2.1, source.2.2.1, source.2.2.2.1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [initial_area_is_unchanged]
    exact source.2.2.2.2.1
  · have exponential : DifferentiableAt Real (fun displacement : NormalCoordinate =>
        Real.exp (offset point false * displacement 0 + 2 * offset point true * displacement 1)) 0 := by
      fun_prop
    exact source.2.2.2.2.2.1.mul exponential
  · exact source.2.2.2.2.2.2

theorem the_actual_perturbed_area_curve (offset : RoundPoint -> Bool -> Real)
    (point : RoundPoint) (outward : Bool) :
    (perturbedReadout offset).areaAt point outward =
      fun parameter => reference.areaAt point outward parameter *
        Real.exp (-2 * offset point outward * parameter) := by
  funext parameter
  change reference.areaAt point outward parameter *
    Real.exp (offset point false * (reference.normalFlowAt point outward parameter) 0 +
      2 * offset point true * (reference.normalFlowAt point outward parameter) 1) = _
  congr 1
  congr 1
  cases outward <;> simp [reference, normalAreaReadout] <;> ring

theorem the_area_derivative_computes_the_convergence_change
    (offset : RoundPoint -> Bool -> Real) (point : RoundPoint) (outward : Bool) :
    (perturbedReadout offset).convergenceAt point outward =
      reference.convergenceAt point outward + offset point outward := by
  have original : HasDerivAt (reference.areaAt point outward)
      (deriv (reference.areaAt point outward) 0) 0 :=
    (reference.the_area_profile_derivative_uses_its_actual_normal
      .past reference_is_regular point outward).differentiableAt.hasDerivAt
  have exponential : HasDerivAt
      (fun parameter : Real => Real.exp (-2 * offset point outward * parameter))
      (-2 * offset point outward) 0 := by
    simpa using ((hasDerivAt_id (0 : Real)).const_mul (-2 * offset point outward)).exp
  have initial : reference.areaAt point outward 0 = reference.initialAreaAt point := by
    simp [NullSurfaceReadout.areaAt, NullSurfaceReadout.initialAreaAt, reference, normalAreaReadout]
  have derivative : HasDerivAt ((perturbedReadout offset).areaAt point outward)
      (deriv (reference.areaAt point outward) 0 - 2 * offset point outward * reference.initialAreaAt point) 0 := by
    rw [the_actual_perturbed_area_curve]
    convert original.mul exponential using 1
    all_goals try simp only [mul_zero, Real.exp_zero, mul_one, initial]
    ring
  have positive := (reference_is_regular.2 point).2.2.2.2.1
  change -(deriv ((perturbedReadout offset).areaAt point outward) 0 /
    (perturbedReadout offset).initialAreaAt point) / 2 =
      -(deriv (reference.areaAt point outward) 0 / reference.initialAreaAt point) / 2 + offset point outward
  rw [derivative.deriv, initial_area_is_unchanged]
  field_simp [positive.ne']
  ring

theorem reference_convergence_is_computed (point : RoundPoint) (outward : Bool) :
    reference.convergenceAt point outward = if outward then 1 / 2 else 3 / 2 := by
  have comparison := the_printed_scalar_is_twice_the_shared_computed_convergence
    expandingScale 0 1 2 0 expanding_scale_has_its_actual_derivative
      (by norm_num [expandingScale]) (by norm_num) point outward
  change (normalAreaReadout expandingScale 0 2 0).convergenceAt point outward = _
  dsimp only [NullSurfaceReadout.convergenceAt] at comparison ⊢
  cases outward <;> norm_num [printedConvergence, branchSign, radialFactor, expandingScale] at comparison ⊢ <;>
    linarith

theorem reference_has_a_uniform_half_unit_margin :
    ∀ point : RoundPoint, ∀ outward : Bool, 1 / 2 ≤ reference.convergenceAt point outward := by
  intro point outward
  rw [reference_convergence_is_computed]
  cases outward <;> norm_num

def UniformAreaErrorAt (offset : RoundPoint -> Bool -> Real) (error : Real) : Prop :=
  ∀ point : RoundPoint, ∀ outward : Bool,
    |(perturbedReadout offset).convergenceAt point outward - reference.convergenceAt point outward| ≤ error

theorem actual_area_error_is_exactly_the_offset
    (offset : RoundPoint -> Bool -> Real) (point : RoundPoint) (outward : Bool) :
    |(perturbedReadout offset).convergenceAt point outward - reference.convergenceAt point outward| =
      |offset point outward| := by
  rw [the_area_derivative_computes_the_convergence_change]
  congr 1
  ring

theorem the_sphere_coordinate_is_bounded (point : RoundPoint) :
    |(point : EuclideanSpace Real (Fin 3)) 0| ≤ 1 := by
  have norm : ‖(point : EuclideanSpace Real (Fin 3))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using point.property
  simpa only [Real.norm_eq_abs, norm] using
    (PiLp.norm_apply_le (point : EuclideanSpace Real (Fin 3)) (0 : Fin 3))

def latitudeOffset (point : RoundPoint) (_outward : Bool) : Real :=
  (point : EuclideanSpace Real (Fin 3)) 0 / 4

def pole (north : Bool) : RoundPoint := by
  let vector : EuclideanSpace Real (Fin 3) := WithLp.toLp 2 ![if north then 1 else -1, 0, 0]
  refine ⟨vector, ?_⟩
  change dist vector 0 = 1
  rw [dist_zero_right]
  have squared : ‖vector‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    cases north <;> norm_num [vector, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg vector]

theorem latitude_area_change_has_a_uniform_quarter_unit_error :
    UniformAreaErrorAt latitudeOffset (1 / 4) := by
  intro point outward
  rw [actual_area_error_is_exactly_the_offset]
  have bound := the_sphere_coordinate_is_bounded point
  dsimp [latitudeOffset]
  rw [abs_div]
  norm_num
  linarith

theorem a_nonconstant_area_perturbation_remains_trapped :
    (perturbedReadout latitudeOffset).NonvacuousOrientedTrappingAt .past ∧
      ∀ point : RoundPoint, ∀ outward : Bool,
        1 / 4 ≤ (perturbedReadout latitudeOffset).convergenceAt point outward := by
  have derived := (perturbedReadout latitudeOffset).uniform_margin_and_pointwise_error_preserve_trapping
    .past reference.convergenceAt (1 / 2) (1 / 4)
    (actual_area_perturbations_retain_regular_past_normals latitudeOffset)
    reference_has_a_uniform_half_unit_margin (by norm_num)
    latitude_area_change_has_a_uniform_quarter_unit_error
  refine ⟨derived.1, ?_⟩
  intro point outward
  convert derived.2.2 point outward using 1 <;> norm_num

theorem the_trapped_perturbation_has_genuinely_different_polar_convergences :
    (perturbedReadout latitudeOffset).convergenceAt (pole true) true = 3 / 4 ∧
      (perturbedReadout latitudeOffset).convergenceAt (pole false) true = 1 / 4 := by
  constructor <;> rw [the_area_derivative_computes_the_convergence_change, reference_convergence_is_computed] <;>
    norm_num [latitudeOffset, pole]

theorem a_nonpositive_actual_normal_excludes_trapping
    (offset : RoundPoint -> Bool -> Real) (point : RoundPoint) (outward : Bool)
    (nonpositive : (perturbedReadout offset).convergenceAt point outward ≤ 0) :
    ¬(perturbedReadout offset).NonvacuousOrientedTrappingAt .past := by
  intro trapped
  exact (not_lt_of_ge nonpositive)
    ((perturbedReadout offset).oriented_trapping_has_positive_convergence .past trapped point outward)

def saturatedOffset (_point : RoundPoint) (_outward : Bool) : Real := -1 / 2

theorem a_nonstrict_half_unit_budget_allows_a_marginal_target :
    (perturbedReadout saturatedOffset).RegularGeometryAt .past ∧
      UniformAreaErrorAt saturatedOffset (1 / 2) ∧
      ¬(perturbedReadout saturatedOffset).NonvacuousOrientedTrappingAt .past := by
  refine ⟨actual_area_perturbations_retain_regular_past_normals saturatedOffset, ?_, ?_⟩
  · intro point outward
    rw [actual_area_error_is_exactly_the_offset]
    norm_num [saturatedOffset]
  · apply a_nonpositive_actual_normal_excludes_trapping saturatedOffset (pole true) true
    rw [the_area_derivative_computes_the_convergence_change, reference_convergence_is_computed]
    norm_num [saturatedOffset]

def oneFamilyOffset (_point : RoundPoint) (outward : Bool) : Real := if outward then -1 else 0

theorem controlling_only_the_inward_normal_does_not_preserve_trapping :
    (perturbedReadout oneFamilyOffset).RegularGeometryAt .past ∧
      (∀ point : RoundPoint,
        (perturbedReadout oneFamilyOffset).convergenceAt point false = reference.convergenceAt point false) ∧
      ¬(perturbedReadout oneFamilyOffset).NonvacuousOrientedTrappingAt .past := by
  refine ⟨actual_area_perturbations_retain_regular_past_normals oneFamilyOffset, ?_, ?_⟩
  · intro point
    rw [the_area_derivative_computes_the_convergence_change]
    simp [oneFamilyOffset]
  · apply a_nonpositive_actual_normal_excludes_trapping oneFamilyOffset (pole true) true
    rw [the_area_derivative_computes_the_convergence_change, reference_convergence_is_computed]
    norm_num [oneFamilyOffset]

def sampledOffset (point : RoundPoint) (_outward : Bool) : Real :=
  (point : EuclideanSpace Real (Fin 3)) 0 - 1

theorem controlling_one_surface_point_does_not_control_the_whole_sphere :
    (perturbedReadout sampledOffset).RegularGeometryAt .past ∧
      (∀ outward : Bool, (perturbedReadout sampledOffset).convergenceAt (pole true) outward =
        reference.convergenceAt (pole true) outward) ∧
      ¬(perturbedReadout sampledOffset).NonvacuousOrientedTrappingAt .past := by
  refine ⟨actual_area_perturbations_retain_regular_past_normals sampledOffset, ?_, ?_⟩
  · intro outward
    rw [the_area_derivative_computes_the_convergence_change]
    norm_num [sampledOffset, pole]
  · apply a_nonpositive_actual_normal_excludes_trapping sampledOffset (pole false) true
    rw [the_area_derivative_computes_the_convergence_change, reference_convergence_is_computed]
    norm_num [sampledOffset, pole]

def mismatchedNormalizationOffset (_point : RoundPoint) (_outward : Bool) : Real := -3 / 4

theorem a_printed_margin_cannot_bound_an_unscaled_screen_error :
    (perturbedReadout mismatchedNormalizationOffset).RegularGeometryAt .past ∧
      UniformAreaErrorAt mismatchedNormalizationOffset (3 / 4) ∧
      3 / 4 < printedConvergence 1 1 2 0 true ∧
      ¬(perturbedReadout mismatchedNormalizationOffset).NonvacuousOrientedTrappingAt .past := by
  refine ⟨actual_area_perturbations_retain_regular_past_normals mismatchedNormalizationOffset, ?_, ?_, ?_⟩
  · intro point outward
    rw [actual_area_error_is_exactly_the_offset]
    norm_num [mismatchedNormalizationOffset]
  · norm_num [printedConvergence, radialFactor, branchSign]
  · apply a_nonpositive_actual_normal_excludes_trapping mismatchedNormalizationOffset (pole true) true
    rw [the_area_derivative_computes_the_convergence_change, reference_convergence_is_computed]
    norm_num [mismatchedNormalizationOffset]


end
end RobertsonWalkerGeometry.PerturbationGeometry

/-- Compact negatively curved quotients can have noncompact universal covers. -/
structure HyperbolicCoveringReadout where
  curvatureIndexValue : Int
  fundamentalGroupGeneratorCount : Nat
  compactQuotientCoordinateBound : Nat
  quotientCoordinateAt : Nat -> Nat
  coveringCoordinateAt : Nat -> Nat
  deckTranslationStep : Nat
  coveringPastAffineLength : Real
  quotientPastAffineLength : Real
  coveringPastExtensionObstruction : Real
  quotientPastExtensionObstruction : Real

namespace HyperbolicCoveringReadout

def NegativeCurvatureCompactQuotientAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  readout.curvatureIndexValue = -1 ∧
    0 < readout.fundamentalGroupGeneratorCount ∧
      ∀ sample : Nat,
        readout.quotientCoordinateAt sample ≤
          readout.compactQuotientCoordinateBound

def NontrivialDeckTranslationOrbitAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  0 < readout.deckTranslationStep ∧
    ∀ sample : Nat,
      readout.coveringCoordinateAt sample =
          sample * readout.deckTranslationStep ∧
        readout.quotientCoordinateAt sample =
          readout.quotientCoordinateAt 0

def NoncompactCoverAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  ∀ bound : Nat, ∃ sample : Nat,
    bound < readout.coveringCoordinateAt sample

def CoveringPastIncompletenessDescendsAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  0 < readout.coveringPastAffineLength ∧
    readout.quotientPastAffineLength =
        readout.coveringPastAffineLength ∧
      0 < readout.coveringPastExtensionObstruction ∧
        readout.quotientPastExtensionObstruction =
          readout.coveringPastExtensionObstruction

def SourceCoveringAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  readout.NegativeCurvatureCompactQuotientAt ∧
    readout.NontrivialDeckTranslationOrbitAt ∧
      readout.CoveringPastIncompletenessDescendsAt

theorem deck_translation_orbit_makes_the_cover_noncompact
    (readout : HyperbolicCoveringReadout)
    (orbit : readout.NontrivialDeckTranslationOrbitAt) :
    readout.NoncompactCoverAt := by
  intro bound
  refine ⟨bound + 1, ?_⟩
  rw [(orbit.2 (bound + 1)).1]
  have positiveStep : 1 ≤ readout.deckTranslationStep := by
    exact Nat.succ_le_of_lt orbit.1
  have growth := Nat.mul_le_mul_left (bound + 1) positiveStep
  omega

theorem covering_incompleteness_descends_to_compact_quotient
    (readout : HyperbolicCoveringReadout)
    (descent : readout.CoveringPastIncompletenessDescendsAt) :
    0 < readout.quotientPastAffineLength ∧
      0 < readout.quotientPastExtensionObstruction := by
  constructor <;> nlinarith [descent.1, descent.2.1,
    descent.2.2.1, descent.2.2.2]

noncomputable def originalCompactHyperbolicCoverReadout :
    HyperbolicCoveringReadout where
  curvatureIndexValue := -1
  fundamentalGroupGeneratorCount := 1
  compactQuotientCoordinateBound := 0
  quotientCoordinateAt := fun _ => 0
  coveringCoordinateAt := fun sample => sample
  deckTranslationStep := 1
  coveringPastAffineLength := 2
  quotientPastAffineLength := 2
  coveringPastExtensionObstruction := 1
  quotientPastExtensionObstruction := 1

theorem compact_hyperbolic_quotient_and_noncompact_cover_are_realized :
    originalCompactHyperbolicCoverReadout.SourceCoveringAt ∧
      originalCompactHyperbolicCoverReadout.NoncompactCoverAt := by
  have source : originalCompactHyperbolicCoverReadout.SourceCoveringAt := by
    constructor
    · norm_num [NegativeCurvatureCompactQuotientAt,
        originalCompactHyperbolicCoverReadout]
    constructor
    · norm_num [NontrivialDeckTranslationOrbitAt,
        originalCompactHyperbolicCoverReadout]
    · norm_num [CoveringPastIncompletenessDescendsAt,
        originalCompactHyperbolicCoverReadout]
  exact ⟨source,
    deck_translation_orbit_makes_the_cover_noncompact _ source.2.1⟩

end HyperbolicCoveringReadout

/-- The finite positive convergence margin bounds both independent null families. -/
structure FiniteConvergenceMarginReadout where
  referenceInwardConvergence : Real
  referenceOutwardConvergence : Real
  perturbedInwardConvergence : Real
  perturbedOutwardConvergence : Real
  convergenceMargin : Real
  perturbationBound : Real

namespace FiniteConvergenceMarginReadout

def SourceMarginAt
    (readout : FiniteConvergenceMarginReadout) : Prop :=
  0 < readout.convergenceMargin ∧
    0 ≤ readout.perturbationBound ∧
      readout.perturbationBound < readout.convergenceMargin ∧
        readout.convergenceMargin ≤ readout.referenceInwardConvergence ∧
          readout.convergenceMargin ≤ readout.referenceOutwardConvergence ∧
            |readout.perturbedInwardConvergence -
                readout.referenceInwardConvergence| ≤
              readout.perturbationBound ∧
              |readout.perturbedOutwardConvergence -
                  readout.referenceOutwardConvergence| ≤
                readout.perturbationBound

theorem finite_margin_preserves_both_past_null_convergences
    (readout : FiniteConvergenceMarginReadout)
    (source : readout.SourceMarginAt) :
    0 < readout.perturbedInwardConvergence ∧
      0 < readout.perturbedOutwardConvergence := by
  rcases source with
    ⟨positive, nonnegative, smaller, inwardMargin, outwardMargin,
      inwardBound, outwardBound⟩
  have inwardLower := (abs_le.mp inwardBound).1
  have outwardLower := (abs_le.mp outwardBound).1
  constructor <;> linarith

noncomputable def originalFiniteMarginReadout :
    FiniteConvergenceMarginReadout where
  referenceInwardConvergence := 2
  referenceOutwardConvergence := 3
  perturbedInwardConvergence := 3 / 2
  perturbedOutwardConvergence := 5 / 2
  convergenceMargin := 1
  perturbationBound := 1 / 2

theorem original_two_family_perturbation_margin_is_nonvacuously_realized :
    originalFiniteMarginReadout.SourceMarginAt := by
  norm_num [SourceMarginAt, originalFiniteMarginReadout]

end FiniteConvergenceMarginReadout

/-- Hawking's p. 690 conditions (d)-(e) as independently checkable data. -/
structure MatterFlowGlobalConditionReadout where
  timelikeRicciEigenflowCount : Nat
  coveringClosedTimelikeLineCount : Nat
  spacelikeSurfaceComponentCount : Nat
  spacelikeSurfaceMissingCauchyLimitCount : Nat
  noncompactSurfaceCoordinateAt : Nat -> Nat
  positiveDensityLowerBound : Real
  matterDensityAt : Nat -> Real
  normalFlowProductUpperBound : Real
  normalFlowProductAt : Nat -> Real

namespace MatterFlowGlobalConditionReadout

def SourceConditionsAt
    (readout : MatterFlowGlobalConditionReadout) : Prop :=
  readout.timelikeRicciEigenflowCount = 1 ∧
    readout.coveringClosedTimelikeLineCount = 0 ∧
      readout.spacelikeSurfaceComponentCount = 1 ∧
        readout.spacelikeSurfaceMissingCauchyLimitCount = 0 ∧
          (∀ bound : Nat, ∃ sample : Nat,
            bound < readout.noncompactSurfaceCoordinateAt sample) ∧
            0 < readout.positiveDensityLowerBound ∧
              (∀ sample : Nat,
                readout.positiveDensityLowerBound ≤
                  readout.matterDensityAt sample) ∧
                0 < readout.normalFlowProductUpperBound ∧
                  ∀ sample : Nat,
                    |readout.normalFlowProductAt sample| ≤
                      readout.normalFlowProductUpperBound

noncomputable def originalMatterFlowConditionReadout :
    MatterFlowGlobalConditionReadout where
  timelikeRicciEigenflowCount := 1
  coveringClosedTimelikeLineCount := 0
  spacelikeSurfaceComponentCount := 1
  spacelikeSurfaceMissingCauchyLimitCount := 0
  noncompactSurfaceCoordinateAt := fun sample => sample
  positiveDensityLowerBound := 1
  matterDensityAt := fun _ => 2
  normalFlowProductUpperBound := 2
  normalFlowProductAt := fun _ => 1

theorem original_matter_flow_conditions_are_nonvacuously_realized :
    originalMatterFlowConditionReadout.SourceConditionsAt := by
  have unbounded : ∀ bound : Nat, ∃ sample : Nat, bound < sample := by
    intro bound
    exact ⟨bound + 1, by omega⟩
  simpa [SourceConditionsAt, originalMatterFlowConditionReadout]
    using unbounded

end MatterFlowGlobalConditionReadout

structure OpenUniverseFramework (T : HawkingTypes) where
  cosmologicalDescription : T.Description
  homogeneousSpacetime : T.Spacetime
  perturbedSpacetime : T.Spacetime
  homogeneousCauchySurface : T.Hypersurface
  perturbedCauchySurface : T.Hypersurface
  homogeneousLargeSphere : T.Surface
  perturbedLargeSphere : T.Surface
  homogeneousPastBoundary : T.Boundary
  perturbedPastBoundary : T.Boundary
  pastDirection : T.Direction
  selectedRegime : T.Regime
  flatOrOpenCurvature : T.CurvatureClass
  selectedScaleFactor : T.ScaleFactor
  selectedDensity : T.Density
  inwardPastFamily : T.NullFamily
  outwardPastFamily : T.NullFamily
  positiveConvergenceMargin : T.Margin
  selectedPerturbation : T.Perturbation
  matterFlow : T.Flow
  selectedCosmicTimeValue : ℝ
  scaleFactorValueAt : T.ScaleFactor → ℝ → ℝ
  comovingSphereRadiusValue : T.Surface → ℝ
  curvatureIndexValue : T.CurvatureClass → ℝ
  densityValueAt : T.Density → T.Spacetime → T.Regime → ℝ
  surfaceGeometryAt : T.Surface -> T.Spacetime -> T.Regime -> NullSurfaceGeometry.NullSurfaceReadout
  surfaceGeometryRepresentsAt :
    NullSurfaceGeometry.NullSurfaceReadout -> T.Surface -> T.Spacetime -> T.Direction -> T.Regime -> Prop
  normalFamilyValue : T.NullFamily -> Bool
  referencePointAt :
    (surfaceGeometryAt perturbedLargeSphere perturbedSpacetime selectedRegime).Point ->
      (surfaceGeometryAt homogeneousLargeSphere homogeneousSpacetime selectedRegime).Point
  perturbationBoundValue : T.Perturbation -> Real
  convergenceMarginValue : T.Margin → ℝ
  robertsonWalkerMetricFormulaReadout : RobertsonWalkerMetricFormulaReadout
  hyperbolicCoveringReadout : HyperbolicCoveringReadout
  matterFlowGlobalConditionReadout : MatterFlowGlobalConditionReadout
  robertsonWalkerMetricReadoutRepresentsAt :
    RobertsonWalkerMetricFormulaReadout -> T.Spacetime ->
      T.CurvatureClass -> T.ScaleFactor -> T.Surface -> T.Regime -> Prop
  hyperbolicCoveringReadoutRepresentsAt :
    HyperbolicCoveringReadout -> T.Spacetime -> T.Hypersurface ->
      T.Regime -> Prop
  matterFlowGlobalConditionReadoutRepresentsAt :
    MatterFlowGlobalConditionReadout -> T.Flow -> T.Hypersurface ->
      T.Density -> T.Regime -> Prop

  validAt : T.Description → T.Regime → Prop

  universeObservedExpanding : T.Spacetime → T.Regime → Prop
  matterCreationAbsent : T.Spacetime → T.Regime → Prop
  densityHigherTowardPast : T.Spacetime → T.Regime → Prop
  exactHomogeneityAndIsotropy : T.Spacetime → T.Regime → Prop
  flowAccelerationFree : T.Spacetime → T.Regime → Prop
  flowShearFree : T.Spacetime → T.Regime → Prop
  flowRotationFree : T.Spacetime → T.Regime → Prop
  exactSymmetryRequiredByEarlierResult : T.Spacetime → T.Regime → Prop
  perturbationsAvoidPastSingularityClaimed : T.Spacetime → T.Regime → Prop

  robertsonWalkerModelAt : T.Spacetime → T.Regime → Prop
  spatialCurvatureClassAt :
    T.Spacetime → T.CurvatureClass → T.Regime → Prop
  curvatureIsFlatOrOpen : T.CurvatureClass → Prop
  scaleFactorAt :
    T.Spacetime → T.ScaleFactor → T.Regime → Prop
  scaleFactorIncreasing :
    T.ScaleFactor → T.Regime → Prop
  normalMatterAt : T.Spacetime → T.Regime → Prop
  coveringSpacetimeUsed :
    T.Spacetime → T.Spacetime → T.Regime → Prop

  sphereInHomogeneitySurface :
    T.Surface → T.Hypersurface → T.Spacetime → T.Regime → Prop

  nonsingularLorentzian : T.Spacetime → T.Regime → Prop
  timeOriented : T.Spacetime → T.Regime → Prop
  cauchyHypersurfaceIn :
    T.Hypersurface → T.Spacetime → T.Regime → Prop
  hypersurfaceNoncompact : T.Hypersurface → Prop
  nullEnergyCondition : T.Spacetime → T.Regime → Prop
  nullCompleteToward :
    T.Spacetime → T.Direction → T.Regime → Prop
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :
    T.Surface → T.Direction → T.Spacetime → T.Regime → Prop
  causalBoundaryOf :
    T.Boundary → T.Surface → T.Direction → T.Spacetime → T.Regime → Prop
  boundaryCompact : T.Boundary → Prop

  perturbationOf :
    T.Perturbation → T.Spacetime → T.Spacetime → T.Regime → Prop
  largeScaleSimilar :
    T.Spacetime → T.Spacetime → T.Regime → Prop
  exactLocalSymmetry : T.Spacetime → T.Regime → Prop
  localIrregularitiesPreventPastIncompleteness :
    T.Spacetime → T.Regime → Prop

  matterDefinesUniqueTimelikeCongruence :
    T.Flow → T.Spacetime → T.Regime → Prop
  coveringSpaceHasNoClosedTimelikeLines :
    T.Spacetime → T.Regime → Prop
  completeConnectedNoncompactSpacelikeSurface :
    T.Hypersurface → T.Spacetime → T.Regime → Prop
  densityHasPositiveLowerBound :
    T.Density → T.Hypersurface → T.Regime → Prop
  normalFlowScalarProductBounded :
    T.Flow → T.Hypersurface → T.Regime → Prop
  weakerConditionsReplaceCauchyAssumption :
    T.Spacetime → T.Regime → Prop

  physicalSingularityInterpretation :
    T.Spacetime → T.Direction → T.Regime → Prop
  curvatureDivergenceCalculated :
    T.Spacetime → T.Regime → Prop
  futureIncompletenessEstablished :
    T.Spacetime → T.Regime → Prop
  closedUniverseExtensionEstablished : T.Regime → Prop

namespace OpenUniverseFramework

variable {T : HawkingTypes}

abbrev homogeneousGeometry (framework : OpenUniverseFramework T) : NullSurfaceGeometry.NullSurfaceReadout :=
  framework.surfaceGeometryAt framework.homogeneousLargeSphere framework.homogeneousSpacetime framework.selectedRegime

abbrev perturbedGeometry (framework : OpenUniverseFramework T) : NullSurfaceGeometry.NullSurfaceReadout :=
  framework.surfaceGeometryAt framework.perturbedLargeSphere framework.perturbedSpacetime framework.selectedRegime

def SelectedPastFamiliesAt (framework : OpenUniverseFramework T) : Prop :=
  framework.normalFamilyValue framework.inwardPastFamily = false ∧
    framework.normalFamilyValue framework.outwardPastFamily = true

noncomputable def computedConvergenceAt (framework : OpenUniverseFramework T)
    (family : T.NullFamily) (surface : T.Surface) (spacetime : T.Spacetime) (regime : T.Regime)
    (point : (framework.surfaceGeometryAt surface spacetime regime).Point) : Real :=
  (framework.surfaceGeometryAt surface spacetime regime).convergenceAt point (framework.normalFamilyValue family)

def finitePositiveMargin (framework : OpenUniverseFramework T) (margin : T.Margin) : Prop :=
  0 < framework.convergenceMarginValue margin

def sphereSufficientlyLarge (framework : OpenUniverseFramework T)
    (surface : T.Surface) (regime : T.Regime) : Prop :=
  3 < framework.densityValueAt framework.selectedDensity framework.homogeneousSpacetime regime *
    (framework.scaleFactorValueAt framework.selectedScaleFactor framework.selectedCosmicTimeValue *
      framework.comovingSphereRadiusValue surface) ^ 2

def convergencePositiveByMargin (framework : OpenUniverseFramework T)
    (family : T.NullFamily) (surface : T.Surface) (direction : T.Direction)
    (spacetime : T.Spacetime) (margin : T.Margin) (regime : T.Regime) : Prop :=
  direction = framework.pastDirection ∧ framework.finitePositiveMargin margin ∧
    ∀ point, framework.convergenceMarginValue margin ≤
      framework.computedConvergenceAt family surface spacetime regime point

/-- Ambient realization is an explicit input, while compactness, spacelikeness,
past orientation, and the normal-area domain have concrete component semantics. -/
def closedSpacelikeSurfaceIn (framework : OpenUniverseFramework T)
    (surface : T.Surface) (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  framework.surfaceGeometryRepresentsAt (framework.surfaceGeometryAt surface spacetime regime)
    surface spacetime framework.pastDirection regime ∧
      (framework.surfaceGeometryAt surface spacetime regime).RegularGeometryAt .past

def trappedToward (framework : OpenUniverseFramework T) (surface : T.Surface)
    (direction : T.Direction) (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  direction = framework.pastDirection ∧
    (framework.surfaceGeometryAt surface spacetime regime).BothFamiliesContractAt

def opticalConvergenceCalculation (framework : OpenUniverseFramework T) (spacetime : T.Spacetime)
    (surface : T.Surface) (direction : T.Direction) (regime : T.Regime) : Prop :=
  let geometry := framework.surfaceGeometryAt surface spacetime regime
  direction = framework.pastDirection ∧ ∀ point family,
    HasDerivAt (geometry.areaAt point family)
      ((fderiv Real (geometry.areaNearAt point) 0) (geometry.normalAt point family))
      geometry.initialParameter

def perturbationSmallRelativeToMargin (framework : OpenUniverseFramework T)
    (perturbation : T.Perturbation) (margin : T.Margin) (_regime : T.Regime) : Prop :=
  0 ≤ framework.perturbationBoundValue perturbation ∧
    framework.perturbationBoundValue perturbation < framework.convergenceMarginValue margin

/-- A perturbation preserves a positive residual margin, not necessarily the
unchanged numerical reference margin. The estimate holds at every target point. -/
def convergenceMarginPreserved (framework : OpenUniverseFramework T)
    (perturbation : T.Perturbation) (family : T.NullFamily) (surface : T.Surface)
    (direction : T.Direction) (spacetime : T.Spacetime) (margin : T.Margin) (regime : T.Regime) : Prop :=
  let remaining := framework.convergenceMarginValue margin - framework.perturbationBoundValue perturbation
  direction = framework.pastDirection ∧ 0 < remaining ∧
    ∀ point, remaining ≤ framework.computedConvergenceAt family surface spacetime regime point

noncomputable def finiteConvergenceMarginReadout (framework : OpenUniverseFramework T)
    (point : framework.perturbedGeometry.Point) : FiniteConvergenceMarginReadout where
  referenceInwardConvergence := framework.computedConvergenceAt framework.inwardPastFamily
    framework.homogeneousLargeSphere framework.homogeneousSpacetime framework.selectedRegime
    (framework.referencePointAt point)
  referenceOutwardConvergence := framework.computedConvergenceAt framework.outwardPastFamily
    framework.homogeneousLargeSphere framework.homogeneousSpacetime framework.selectedRegime
    (framework.referencePointAt point)
  perturbedInwardConvergence := framework.computedConvergenceAt framework.inwardPastFamily
    framework.perturbedLargeSphere framework.perturbedSpacetime framework.selectedRegime point
  perturbedOutwardConvergence := framework.computedConvergenceAt framework.outwardPastFamily
    framework.perturbedLargeSphere framework.perturbedSpacetime framework.selectedRegime point
  convergenceMargin := framework.convergenceMarginValue framework.positiveConvergenceMargin
  perturbationBound := framework.perturbationBoundValue framework.selectedPerturbation

def SelectedRobertsonWalkerMetricFormulaAt
    (framework : OpenUniverseFramework T) : Prop :=
  framework.robertsonWalkerMetricReadoutRepresentsAt
      framework.robertsonWalkerMetricFormulaReadout
        framework.homogeneousSpacetime framework.flatOrOpenCurvature
          framework.selectedScaleFactor framework.homogeneousLargeSphere
            framework.selectedRegime ∧
    framework.robertsonWalkerMetricFormulaReadout.scaleFactorValue =
        framework.scaleFactorValueAt framework.selectedScaleFactor
          framework.selectedCosmicTimeValue ∧
      framework.robertsonWalkerMetricFormulaReadout.comovingRadiusValue =
          framework.comovingSphereRadiusValue
            framework.homogeneousLargeSphere ∧
        framework.robertsonWalkerMetricFormulaReadout.curvatureIndexValue =
            framework.curvatureIndexValue framework.flatOrOpenCurvature ∧
          (framework.robertsonWalkerMetricFormulaReadout.curvatureIndexValue = 0 ∨
            framework.robertsonWalkerMetricFormulaReadout.curvatureIndexValue = -1) ∧
              framework.robertsonWalkerMetricFormulaReadout.SourceFormulaAt

/-- The `K=-1` compact-quotient alternative is absent from the flat case. -/
def SelectedHyperbolicCoveringAlternativeAt
    (framework : OpenUniverseFramework T) : Prop :=
  framework.curvatureIndexValue framework.flatOrOpenCurvature = -1 ->
    framework.hyperbolicCoveringReadoutRepresentsAt
        framework.hyperbolicCoveringReadout
          framework.homogeneousSpacetime framework.homogeneousCauchySurface
            framework.selectedRegime ∧
      framework.hyperbolicCoveringReadout.SourceCoveringAt

def SelectedFiniteConvergenceMarginAt (framework : OpenUniverseFramework T) : Prop :=
  ∀ point : framework.perturbedGeometry.Point,
    (framework.finiteConvergenceMarginReadout point).SourceMarginAt

def SelectedMatterFlowGlobalConditionsAt
    (framework : OpenUniverseFramework T) : Prop :=
  framework.matterFlowGlobalConditionReadoutRepresentsAt
      framework.matterFlowGlobalConditionReadout framework.matterFlow
        framework.perturbedCauchySurface framework.selectedDensity
          framework.selectedRegime ∧
    framework.matterFlowGlobalConditionReadout.SourceConditionsAt

/-! ## Printed large-sphere convergence calculation -/

/-- Time derivative of the selected Robertson-Walker scale-factor value. -/
noncomputable def scaleFactorTimeDerivativeValueAt
    (framework : OpenUniverseFramework T)
    (scaleFactor : T.ScaleFactor) (cosmicTime : ℝ) : ℝ :=
  deriv (framework.scaleFactorValueAt scaleFactor) cosmicTime

/-- The common 2 Rdot / R term in Hawking's two p. 689 null convergences. -/
noncomputable def expansionConvergenceTermValueAt
    (framework : OpenUniverseFramework T)
    (scaleFactor : T.ScaleFactor) (cosmicTime : ℝ) : ℝ :=
  2 * framework.scaleFactorTimeDerivativeValueAt scaleFactor cosmicTime /
    framework.scaleFactorValueAt scaleFactor cosmicTime

/-- The radial 2 sqrt(1 - K r^2) / (r R) term in Hawking's two p. 689
null convergences. -/
noncomputable def radialConvergenceTermValueAt
    (framework : OpenUniverseFramework T)
    (surface : T.Surface) (curvatureClass : T.CurvatureClass)
    (scaleFactor : T.ScaleFactor) (cosmicTime : ℝ) : ℝ :=
  2 * Real.sqrt
      (1 -
        framework.curvatureIndexValue curvatureClass *
          framework.comovingSphereRadiusValue surface ^ 2) /
    (framework.comovingSphereRadiusValue surface *
      framework.scaleFactorValueAt scaleFactor cosmicTime)

/-- The square root obtained after Hawking uses
3 (K + Rdot^2) / R^2 = mu to rewrite the common expansion term. -/
noncomputable def densityRewrittenExpansionRootValueAt
    (framework : OpenUniverseFramework T)
    (density : T.Density) (spacetime : T.Spacetime)
    (curvatureClass : T.CurvatureClass)
    (scaleFactor : T.ScaleFactor) (cosmicTime : ℝ)
    (regime : T.Regime) : ℝ :=
  Real.sqrt
    (framework.densityValueAt density spacetime regime *
        framework.scaleFactorValueAt scaleFactor cosmicTime ^ 2 /
      3 - framework.curvatureIndexValue curvatureClass)

/-- Regularity needed for Rdot in the printed convergence calculation to
denote a genuine derivative at Hawking's selected cosmological time. -/
def PrintedLargeSphereConvergenceRegularityAt
    (framework : OpenUniverseFramework T) : Prop :=
  DifferentiableAt ℝ
    (framework.scaleFactorValueAt framework.selectedScaleFactor)
    framework.selectedCosmicTimeValue

/--
Original journal p. 689: for the two past-directed null families orthogonal
to a sphere at fixed r and t,

rho = 2 Rdot / R plus-or-minus 2 sqrt(1 - K r^2) / (r R).

After 3 (K + Rdot^2) / R^2 = mu, Hawking rewrites this as

rho = (2 / R) [sqrt(mu R^2 / 3 - K) plus-or-minus
  sqrt(1 - K r^2) / r].

For mu > 0 and K = 0 or -1, sufficiently large r makes both branches
positive by a finite margin. Spatially outward past normals select the minus
branch. The literal scalar equals twice the reconstructed normalized-screen
convergence, so both the scalar and its quantitative margin are kept in their
stated normalization. The local area calculation is proved below; ambient
realization and the Friedmann/evolution inputs are not silently discharged.
-/
def PrintedLargeSphereConvergenceFormulaAt (framework : OpenUniverseFramework T) : Prop :=
  let time := framework.selectedCosmicTimeValue
  let scale := framework.scaleFactorValueAt framework.selectedScaleFactor time
  let radius := framework.comovingSphereRadiusValue framework.homogeneousLargeSphere
  let curvature := framework.curvatureIndexValue framework.flatOrOpenCurvature
  let density := framework.densityValueAt framework.selectedDensity framework.homogeneousSpacetime framework.selectedRegime
  let rate := framework.scaleFactorTimeDerivativeValueAt framework.selectedScaleFactor time
  let margin := framework.convergenceMarginValue framework.positiveConvergenceMargin
  framework.PrintedLargeSphereConvergenceRegularityAt ∧
    0 < scale ∧ 0 < radius ∧ 0 < density ∧ (curvature = 0 ∨ curvature = -1) ∧
    0 ≤ RobertsonWalkerGeometry.radialFactor curvature radius ∧
    0 ≤ density * scale ^ 2 / 3 - curvature ∧ framework.SelectedPastFamiliesAt ∧
    RobertsonWalkerGeometry.FriedmannDensityAt scale rate curvature density ∧
    (∀ point : framework.homogeneousGeometry.Point, ∀ outward : Bool,
      RobertsonWalkerGeometry.printedConvergence scale rate radius curvature outward =
        2 * framework.homogeneousGeometry.convergenceAt point outward) ∧
    (∀ point : framework.homogeneousGeometry.Point, ∀ outward : Bool,
      2 * framework.homogeneousGeometry.convergenceAt point outward =
        (2 / scale) * (Real.sqrt (density * scale ^ 2 / 3 - curvature) -
          RobertsonWalkerGeometry.branchSign outward *
            Real.sqrt (RobertsonWalkerGeometry.radialFactor curvature radius) / radius)) ∧
    0 < margin ∧ ∀ point : framework.homogeneousGeometry.Point, ∀ outward : Bool,
      margin ≤ framework.homogeneousGeometry.convergenceAt point outward

def validityContext
    (framework : OpenUniverseFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.validAt

def incompletenessContextAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) :
    TrappedSurfaceIncompletenessContext
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime where
  selectedDescription := framework.cosmologicalDescription
  selectedSpacetime := spacetime
  selectedCauchy := cauchy
  selectedSurface := surface
  selectedBoundary := boundary
  selectedDirection := framework.pastDirection
  selectedRegime := framework.selectedRegime
  validity := framework.validityContext
  nonsingularLorentzian := framework.nonsingularLorentzian
  timeOriented := framework.timeOriented
  cauchyHypersurfaceIn := framework.cauchyHypersurfaceIn
  hypersurfaceNoncompact := framework.hypersurfaceNoncompact
  nullEnergyCondition := framework.nullEnergyCondition
  closedSpacelikeSurfaceIn := framework.closedSpacelikeSurfaceIn
  trappedToward := framework.trappedToward
  nullCompleteToward := framework.nullCompleteToward
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    framework.orthogonalNullCongruencesFocusAtFiniteAffineParameter
  causalBoundaryOf := framework.causalBoundaryOf
  boundaryCompact := framework.boundaryCompact

def toTrappedSurfaceIncompletenessContext
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceIncompletenessContext
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime :=
  framework.incompletenessContextAt
    framework.homogeneousSpacetime framework.homogeneousCauchySurface
      framework.homogeneousLargeSphere framework.homogeneousPastBoundary

def toPerturbedTrappedSurfaceIncompletenessContext
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceIncompletenessContext
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime :=
  framework.incompletenessContextAt
    framework.perturbedSpacetime framework.perturbedCauchySurface
      framework.perturbedLargeSphere framework.perturbedPastBoundary

def incompletenessModelAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) :
    TrappedSurfaceIncompletenessCalculationModel
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.calculationModel

def incompletenessModel
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceIncompletenessCalculationModel
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime :=
  framework.toTrappedSurfaceIncompletenessContext.calculationModel

def perturbedIncompletenessModel
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceIncompletenessCalculationModel
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime :=
  framework.toPerturbedTrappedSurfaceIncompletenessContext.calculationModel

theorem incompleteness_model_retains_paper_semantics
    (framework : OpenUniverseFramework T) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.SelectedTrappedSurfaceIncompletenessSemanticsAt
        framework.incompletenessModel :=
  rfl

theorem perturbed_incompleteness_model_retains_paper_semantics
    (framework : OpenUniverseFramework T) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.SelectedTrappedSurfaceIncompletenessSemanticsAt
        framework.perturbedIncompletenessModel :=
  rfl

def toTrappedSurfaceStabilityContext
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceStabilityContext
      T.Description T.Spacetime T.Spacetime T.Surface T.Direction T.Regime where
  selectedDescription := framework.cosmologicalDescription
  selectedReferenceConfiguration := framework.homogeneousSpacetime
  selectedTargetConfiguration := framework.perturbedSpacetime
  selectedReferenceSpacetime := framework.homogeneousSpacetime
  selectedTargetSpacetime := framework.perturbedSpacetime
  selectedReferenceSurface := framework.homogeneousLargeSphere
  selectedTargetSurface := framework.perturbedLargeSphere
  selectedDirection := framework.pastDirection
  selectedRegime := framework.selectedRegime
  validity := framework.validityContext
  configurationRealizedBy := fun configuration spacetime _ =>
    configuration = spacetime
  closedSpacelikeSurfaceIn := framework.closedSpacelikeSurfaceIn
  trappedToward := framework.trappedToward
  controlledDepartureFrom := fun target reference regime =>
    target = framework.perturbedSpacetime ∧
      reference = framework.homogeneousSpacetime ∧
        framework.finitePositiveMargin framework.positiveConvergenceMargin ∧
          framework.perturbationOf
            framework.selectedPerturbation reference target regime ∧
          framework.perturbationSmallRelativeToMargin
            framework.selectedPerturbation
              framework.positiveConvergenceMargin regime ∧
          framework.largeScaleSimilar target reference regime ∧
          ¬framework.exactLocalSymmetry target regime

/--
Hawking's interpretation distinguishes the imported trapped-surface
reductio, the expanding flat-or-open cosmological theory using it, and the
selected homogeneous universe represented by the large-sphere calculation.

Primary-source anchors: journal p. 689 for the expanding Robertson-Walker
model and large past-trapped sphere; pp. 689-690 for the imported global
route and past-directed incompleteness.
-/
def toTrappedSurfaceIncompletenessInterpretation
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceIncompletenessInterpretation
      HawkingIncompletenessTheory HawkingIncompletenessWorld
        T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
          T.Direction T.Regime where
  theoryUsesIncompletenessModel := fun theory model =>
    theory = .expandingFlatOrOpenUniverseTheory ∧
      model = framework.incompletenessModel ∧
        framework.robertsonWalkerModelAt
            framework.homogeneousSpacetime framework.selectedRegime ∧
          framework.exactHomogeneityAndIsotropy
              framework.homogeneousSpacetime framework.selectedRegime ∧
            framework.spatialCurvatureClassAt
                framework.homogeneousSpacetime framework.flatOrOpenCurvature
                  framework.selectedRegime ∧
              framework.curvatureIsFlatOrOpen framework.flatOrOpenCurvature ∧
                framework.scaleFactorAt
                    framework.homogeneousSpacetime framework.selectedScaleFactor
                      framework.selectedRegime ∧
                  framework.scaleFactorIncreasing
                      framework.selectedScaleFactor framework.selectedRegime ∧
                    framework.normalMatterAt
                        framework.homogeneousSpacetime framework.selectedRegime ∧
                      framework.opticalConvergenceCalculation
                        framework.homogeneousSpacetime
                          framework.homogeneousLargeSphere
                            framework.pastDirection framework.selectedRegime
  incompletenessModelRepresentsWorld := fun model world =>
    model = framework.incompletenessModel ∧
      world = .selectedHomogeneousOpenUniverse ∧
        framework.nonsingularLorentzian
            framework.homogeneousSpacetime framework.selectedRegime ∧
          framework.timeOriented
              framework.homogeneousSpacetime framework.selectedRegime ∧
            framework.cauchyHypersurfaceIn
                framework.homogeneousCauchySurface
                  framework.homogeneousSpacetime framework.selectedRegime ∧
              framework.hypersurfaceNoncompact
                  framework.homogeneousCauchySurface ∧
                framework.sphereInHomogeneitySurface
                    framework.homogeneousLargeSphere
                      framework.homogeneousCauchySurface
                        framework.homogeneousSpacetime framework.selectedRegime ∧
                  framework.sphereSufficientlyLarge
                      framework.homogeneousLargeSphere framework.selectedRegime ∧
                    framework.closedSpacelikeSurfaceIn
                        framework.homogeneousLargeSphere
                          framework.homogeneousSpacetime
                            framework.selectedRegime ∧
                      framework.trappedToward
                        framework.homogeneousLargeSphere framework.pastDirection
                          framework.homogeneousSpacetime
                            framework.selectedRegime
  theoryClaim := fun _ model claim =>
    framework.toTrappedSurfaceIncompletenessContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toTrappedSurfaceIncompletenessContext.ClaimHoldsAt model claim

def HistoricalMotivation
    (framework : OpenUniverseFramework T) : Prop :=
  framework.universeObservedExpanding
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.matterCreationAbsent
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.densityHigherTowardPast
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.exactSymmetryRequiredByEarlierResult
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.perturbationsAvoidPastSingularityClaimed
      framework.perturbedSpacetime framework.selectedRegime

theorem earlier_exact_results_leave_the_perturbation_claim_open
    (framework : OpenUniverseFramework T)
    (motivation : framework.HistoricalMotivation) :
    framework.exactSymmetryRequiredByEarlierResult
        framework.homogeneousSpacetime framework.selectedRegime ∧
      framework.perturbationsAvoidPastSingularityClaimed
        framework.perturbedSpacetime framework.selectedRegime :=
  ⟨motivation.2.2.2.1, motivation.2.2.2.2⟩

def OpenUniverseModelSetup
    (framework : OpenUniverseFramework T) : Prop :=
  framework.validAt
      framework.cosmologicalDescription framework.selectedRegime ∧
    framework.robertsonWalkerModelAt
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.exactHomogeneityAndIsotropy
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.spatialCurvatureClassAt
      framework.homogeneousSpacetime framework.flatOrOpenCurvature
        framework.selectedRegime ∧
    framework.curvatureIsFlatOrOpen framework.flatOrOpenCurvature ∧
    framework.scaleFactorAt
      framework.homogeneousSpacetime framework.selectedScaleFactor
        framework.selectedRegime ∧
    framework.scaleFactorIncreasing
      framework.selectedScaleFactor framework.selectedRegime ∧
    framework.normalMatterAt
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.SelectedRobertsonWalkerMetricFormulaAt ∧
    framework.SelectedHyperbolicCoveringAlternativeAt

theorem cosmological_setup_retains_metric_and_hyperbolic_cover_alternative
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup) :
    framework.SelectedRobertsonWalkerMetricFormulaAt ∧
      framework.SelectedHyperbolicCoveringAlternativeAt := by
  rcases setup with
    ⟨_, _, _, _, _, _, _, _, metric, covering⟩
  exact ⟨metric, covering⟩

theorem negatively_curved_compact_quotient_has_noncompact_cover
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup)
    (negativeCurvature :
      framework.curvatureIndexValue framework.flatOrOpenCurvature = -1) :
    framework.hyperbolicCoveringReadout.NoncompactCoverAt := by
  have covering :=
    (framework.cosmological_setup_retains_metric_and_hyperbolic_cover_alternative
      setup).2 negativeCurvature
  exact
    framework.hyperbolicCoveringReadout
      |>.deck_translation_orbit_makes_the_cover_noncompact covering.2.2.1

/-- Primitive cosmological and representation inputs. Neither positive
convergence, a finished optical formula, nor trapping is assumed here. -/
def LargeSpherePastConvergenceCalculation (framework : OpenUniverseFramework T) : Prop :=
  let scale := framework.scaleFactorValueAt framework.selectedScaleFactor
  let time := framework.selectedCosmicTimeValue
  let radius := framework.comovingSphereRadiusValue framework.homogeneousLargeSphere
  let curvature := framework.curvatureIndexValue framework.flatOrOpenCurvature
  let density := framework.densityValueAt framework.selectedDensity framework.homogeneousSpacetime framework.selectedRegime
  framework.OpenUniverseModelSetup ->
    framework.SelectedPastFamiliesAt ∧
    framework.sphereInHomogeneitySurface framework.homogeneousLargeSphere framework.homogeneousCauchySurface
      framework.homogeneousSpacetime framework.selectedRegime ∧
    framework.surfaceGeometryRepresentsAt framework.homogeneousGeometry framework.homogeneousLargeSphere
      framework.homogeneousSpacetime framework.pastDirection framework.selectedRegime ∧
    framework.homogeneousGeometry = RobertsonWalkerGeometry.normalAreaReadout scale time radius curvature ∧
    DifferentiableAt Real scale time ∧ 0 < deriv scale time ∧ 0 < density ∧
    RobertsonWalkerGeometry.FriedmannDensityAt (scale time) (deriv scale time) curvature density ∧
    3 < density * (scale time * radius) ^ 2 ∧
    framework.convergenceMarginValue framework.positiveConvergenceMargin =
      RobertsonWalkerGeometry.printedConvergence (scale time) (deriv scale time) radius curvature true / 2

theorem cosmological_setup_supplies_the_actual_metric_domain
    (framework : OpenUniverseFramework T) (setup : framework.OpenUniverseModelSetup) :
    0 < framework.scaleFactorValueAt framework.selectedScaleFactor framework.selectedCosmicTimeValue ∧
    0 < framework.comovingSphereRadiusValue framework.homogeneousLargeSphere ∧
    (framework.curvatureIndexValue framework.flatOrOpenCurvature = 0 ∨
      framework.curvatureIndexValue framework.flatOrOpenCurvature = -1) ∧
    0 < RobertsonWalkerGeometry.radialFactor
      (framework.curvatureIndexValue framework.flatOrOpenCurvature)
      (framework.comovingSphereRadiusValue framework.homogeneousLargeSphere) := by
  have selected := (framework.cosmological_setup_retains_metric_and_hyperbolic_cover_alternative setup).1
  rcases selected with ⟨_represented, scale, radius, curvature, flatOrOpen, formula⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← scale]
    exact formula.1.1
  · rw [← radius]
    exact formula.1.2.1
  · rw [← curvature]
    exact flatOrOpen
  · dsimp [RobertsonWalkerGeometry.radialFactor]
    rw [← curvature, ← radius]
    exact formula.1.2.2.2

theorem large_sphere_metric_inputs_derive_geometry_and_uniform_margin
    (framework : OpenUniverseFramework T) (setup : framework.OpenUniverseModelSetup)
    (calculation : framework.LargeSpherePastConvergenceCalculation) :
    framework.homogeneousGeometry.NonvacuousOrientedTrappingAt .past ∧
      0 < framework.convergenceMarginValue framework.positiveConvergenceMargin ∧
      ∀ point : framework.homogeneousGeometry.Point, ∀ outward : Bool,
        framework.convergenceMarginValue framework.positiveConvergenceMargin ≤
          framework.homogeneousGeometry.convergenceAt point outward := by
  rcases calculation setup with
    ⟨_families, _sphere, _represented, geometry, differentiable, expanding, densityPositive, friedmann, large, margin⟩
  rcases framework.cosmological_setup_supplies_the_actual_metric_domain setup with
    ⟨scalePositive, radiusPositive, _flatOrOpen, regular⟩
  have both := (RobertsonWalkerGeometry.the_density_controls_the_exact_areal_radius_threshold
    _ _ _ _ _ scalePositive expanding radiusPositive regular.le friedmann).mpr large
  have trapped := (RobertsonWalkerGeometry.metric_area_trapping_is_the_printed_two_branch_condition
    _ _ _ _ _ differentiable.hasDerivAt scalePositive radiusPositive regular).mpr both
  rw [geometry]
  refine ⟨RobertsonWalkerGeometry.the_metric_calculation_realizes_nonvacuous_shared_past_trapping
    _ _ _ _ _ differentiable.hasDerivAt trapped, ?_, ?_⟩
  · rw [margin]
    exact div_pos (both true) (by norm_num)
  · intro point outward
    have comparison := RobertsonWalkerGeometry.the_printed_scalar_is_twice_the_shared_computed_convergence
      _ _ _ _ (framework.curvatureIndexValue framework.flatOrOpenCurvature)
      differentiable.hasDerivAt scalePositive radiusPositive point outward
    have lower := RobertsonWalkerGeometry.the_outward_printed_convergence_is_the_smaller_branch
      _ (deriv (framework.scaleFactorValueAt framework.selectedScaleFactor) framework.selectedCosmicTimeValue)
      _ (framework.curvatureIndexValue framework.flatOrOpenCurvature) scalePositive radiusPositive outward
    rw [margin]
    linarith

theorem sufficiently_large_flat_or_open_sphere_is_past_trapped
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup)
    (calculation : framework.LargeSpherePastConvergenceCalculation) :
    framework.opticalConvergenceCalculation
        framework.homogeneousSpacetime framework.homogeneousLargeSphere
          framework.pastDirection framework.selectedRegime ∧
      framework.convergencePositiveByMargin
        framework.inwardPastFamily framework.homogeneousLargeSphere
          framework.pastDirection framework.homogeneousSpacetime
            framework.positiveConvergenceMargin framework.selectedRegime ∧
      framework.convergencePositiveByMargin
        framework.outwardPastFamily framework.homogeneousLargeSphere
          framework.pastDirection framework.homogeneousSpacetime
            framework.positiveConvergenceMargin framework.selectedRegime ∧
      framework.finitePositiveMargin framework.positiveConvergenceMargin ∧
      framework.closedSpacelikeSurfaceIn
        framework.homogeneousLargeSphere framework.homogeneousSpacetime
          framework.selectedRegime ∧
    framework.trappedToward
        framework.homogeneousLargeSphere framework.pastDirection
          framework.homogeneousSpacetime framework.selectedRegime := by
  have derived := framework.large_sphere_metric_inputs_derive_geometry_and_uniform_margin setup calculation
  rcases calculation setup with ⟨_families, _sphere, represented, _geometry, _differentiable,
    _expanding, _densityPositive, _friedmann, _large, _margin⟩
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, derived.2.1, ?_⟩, ⟨rfl, derived.2.1, ?_⟩,
    derived.2.1, ⟨represented, derived.1.1⟩, ⟨rfl, derived.1.2⟩⟩
  · intro point family
    exact framework.homogeneousGeometry.the_area_profile_derivative_uses_its_actual_normal
      .past derived.1.1 point family
  · intro point
    exact derived.2.2 point (framework.normalFamilyValue framework.inwardPastFamily)
  · intro point
    exact derived.2.2 point (framework.normalFamilyValue framework.outwardPastFamily)

/-- The checked large-sphere branch retains Hawking's literal p. 689
convergence and Friedmann formulas, not merely a convergence-calculation
name. -/
theorem large_sphere_calculation_retains_printed_convergence_formula
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup)
    (calculation : framework.LargeSpherePastConvergenceCalculation) :
    framework.PrintedLargeSphereConvergenceFormulaAt := by
  rcases calculation setup with
    ⟨families, _sphere, _represented, geometry, differentiable, expanding, densityPositive, friedmann, _large, _margin⟩
  rcases framework.cosmological_setup_supplies_the_actual_metric_domain setup with
    ⟨scalePositive, radiusPositive, flatOrOpen, regular⟩
  have root := RobertsonWalkerGeometry.the_friedmann_root_uses_the_expanding_branch
    _ _ _ _ scalePositive expanding friedmann
  have derived := framework.large_sphere_metric_inputs_derive_geometry_and_uniform_margin setup calculation
  refine ⟨differentiable, scalePositive, radiusPositive, densityPositive, flatOrOpen,
    regular.le, root.1, families, friedmann, ?_, ?_, derived.2.1, derived.2.2⟩
  · rw [geometry]
    intro point outward
    exact RobertsonWalkerGeometry.the_printed_scalar_is_twice_the_shared_computed_convergence
      _ _ _ _ _ differentiable.hasDerivAt scalePositive radiusPositive point outward
  · rw [geometry]
    intro point outward
    rw [← RobertsonWalkerGeometry.the_printed_scalar_is_twice_the_shared_computed_convergence
      _ _ _ _ _ differentiable.hasDerivAt scalePositive radiusPositive point outward, root.2]
    dsimp [RobertsonWalkerGeometry.printedConvergence, scaleFactorTimeDerivativeValueAt]
    ring

def GlobalCausalSetupAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) : Prop :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.GlobalCausalSetupAt
      (framework.incompletenessModelAt spacetime cauchy surface boundary)

def PastTrappedSurfaceSetupAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) : Prop :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.TrappedSurfaceSetupAt
      (framework.incompletenessModelAt spacetime cauchy surface boundary)

def ImportedFocusingCalculationAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) : Prop :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.FocusingUnderCompletenessAt
      (framework.incompletenessModelAt spacetime cauchy surface boundary)

def ImportedCompactBoundaryCalculationAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) : Prop :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.CompactBoundaryUnderCompletenessAt
      (framework.incompletenessModelAt spacetime cauchy surface boundary)

def ImportedTopologyObstructionAt
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary) : Prop :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.NoncompactCauchyTopologyObstructionAt
      (framework.incompletenessModelAt spacetime cauchy surface boundary)

/--
Hawking's direct source setup combines the flat-or-open cosmological model
with the global hypotheses required by the imported Penrose theorem.
-/
def LargeSphereImportedPenroseSourceSetup
    (framework : OpenUniverseFramework T) : Prop :=
  framework.OpenUniverseModelSetup ∧
    framework.GlobalCausalSetupAt
      framework.homogeneousSpacetime framework.homogeneousCauchySurface
        framework.homogeneousLargeSphere framework.homogeneousPastBoundary

/--
The source calculation contains Hawking's large-sphere past-convergence
calculation and the three imported Penrose reductio contracts. It contains no
established incompleteness result or ordinary explanation.
-/
def LargeSphereImportedPenroseSourceCalculation
    (framework : OpenUniverseFramework T) : Prop :=
  framework.LargeSpherePastConvergenceCalculation ∧
    framework.ImportedFocusingCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary ∧
      framework.ImportedCompactBoundaryCalculationAt
          framework.homogeneousSpacetime framework.homogeneousCauchySurface
            framework.homogeneousLargeSphere
              framework.homogeneousPastBoundary ∧
        framework.ImportedTopologyObstructionAt
          framework.homogeneousSpacetime framework.homogeneousCauchySurface
            framework.homogeneousLargeSphere framework.homogeneousPastBoundary

/-- Exact source realization relation for Hawking's imported theorem route. -/
def HawkingDirectionalNullIncompletenessDerivationObtains
    (framework : OpenUniverseFramework T) :
    HawkingDirectionalNullIncompletenessDerivation → Prop
  | .largePastTrappedSphereWithImportedPenroseReductio =>
      framework.LargeSphereImportedPenroseSourceSetup ∧
        framework.LargeSphereImportedPenroseSourceCalculation

/-- Hawking's cosmological calculation directly supplies the past-trapped input. -/
theorem large_sphere_calculation_realizes_selected_past_trapped_surface_setup
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup)
    (calculation : framework.LargeSpherePastConvergenceCalculation) :
    framework.PastTrappedSurfaceSetupAt
      framework.homogeneousSpacetime framework.homogeneousCauchySurface
        framework.homogeneousLargeSphere framework.homogeneousPastBoundary := by
  rcases framework.sufficiently_large_flat_or_open_sphere_is_past_trapped
      setup calculation with
    ⟨_optical, _inward, _outward, _margin, closed, trapped⟩
  exact ⟨rfl, closed, trapped⟩

theorem hawking_inputs_make_shared_incompleteness_route_applicable
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary)
    (global :
      framework.GlobalCausalSetupAt spacetime cauchy surface boundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt spacetime cauchy surface boundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        spacetime cauchy surface boundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        spacetime cauchy surface boundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        spacetime cauchy surface boundary) :
    (framework.incompletenessContextAt spacetime cauchy surface boundary)
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        (framework.incompletenessModelAt spacetime cauchy surface boundary) :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.setup_and_bridges_make_incompleteness_route_applicable
      global trapped focusing compactBoundary topology

theorem hawking_route_realizes_shared_trapped_surface_incompleteness
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary)
    (global :
      framework.GlobalCausalSetupAt spacetime cauchy surface boundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt spacetime cauchy surface boundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        spacetime cauchy surface boundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        spacetime cauchy surface boundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        spacetime cauchy surface boundary) :
    (framework.incompletenessContextAt spacetime cauchy surface boundary)
      |>.EstablishedTrappedSurfaceIncompletenessAt
        (framework.incompletenessModelAt spacetime cauchy surface boundary) :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.applicable_route_establishes_directional_null_incompleteness
      (framework.hawking_inputs_make_shared_incompleteness_route_applicable
        spacetime cauchy surface boundary global trapped focusing
          compactBoundary topology)

/--
Hawking's expanding flat-or-open cosmology, sufficiently large past-trapped
sphere, and imported focusing, compact-boundary, and topology reductio directly
realize the shared structural explanation of past null incompleteness. The
result does not promote the paper's physical-singularity language to curvature
divergence or a singular-point predicate.

Primary-source anchor: journal pp. 689-690, where positive convergence on a
large sphere supplies past trapping and Penrose's global conditions are then
applied to the noncompact Cauchy cosmology.
-/
theorem hawking_inputs_realize_structural_incompleteness_explanation
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary)
    (global :
      framework.GlobalCausalSetupAt spacetime cauchy surface boundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt spacetime cauchy surface boundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        spacetime cauchy surface boundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        spacetime cauchy surface boundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        spacetime cauchy surface boundary) :
    (framework.incompletenessContextAt spacetime cauchy surface boundary)
      |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
        (framework.incompletenessModelAt
          spacetime cauchy surface boundary) :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.applicable_route_realizes_structural_directional_null_incompleteness
      (framework.hawking_inputs_make_shared_incompleteness_route_applicable
        spacetime cauchy surface boundary global trapped focusing
          compactBoundary topology)

/--
Hawking's large-sphere calculation and the explicitly imported Penrose
contracts make the selected past-directed route applicable before any
terminal incompleteness result or ordinary explanation is available.
-/
theorem hawking_large_sphere_source_inputs_make_shared_incompleteness_route_applicable
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup)
    (calculation : framework.LargeSpherePastConvergenceCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        framework.incompletenessModel := by
  have trapped :=
    framework.large_sphere_calculation_realizes_selected_past_trapped_surface_setup
      setup calculation
  exact
    framework.hawking_inputs_make_shared_incompleteness_route_applicable
      framework.homogeneousSpacetime framework.homogeneousCauchySurface
        framework.homogeneousLargeSphere framework.homogeneousPastBoundary
          global trapped focusing compactBoundary topology

/--
Hawking's past-trapped cosmological sphere and imported use of Penrose's
global theorem realize a source-sensitive explanation distinct from
Penrose's original future-directed optical/topology derivation.
-/
theorem
    hawking_large_sphere_and_imported_penrose_route_realize_source_structural_incompleteness_explanation
    (framework : OpenUniverseFramework T)
    (setup : framework.OpenUniverseModelSetup)
    (calculation : framework.LargeSpherePastConvergenceCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        framework.incompletenessModel
          .largePastTrappedSphereWithImportedPenroseReductio
            framework.HawkingDirectionalNullIncompletenessDerivationObtains := by
  have route :=
    framework.hawking_large_sphere_source_inputs_make_shared_incompleteness_route_applicable
      setup calculation global focusing compactBoundary topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.source_derivation_and_applicable_route_realize_source_structural_directional_null_incompleteness
        .largePastTrappedSphereWithImportedPenroseReductio
          framework.HawkingDirectionalNullIncompletenessDerivationObtains
            ⟨⟨setup, global⟩,
              ⟨calculation, focusing, compactBoundary, topology⟩⟩ route

theorem
    hawking_route_exhibits_nonvacuous_shared_directional_null_incompleteness
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary)
    (global :
      framework.GlobalCausalSetupAt spacetime cauchy surface boundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt spacetime cauchy surface boundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        spacetime cauchy surface boundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        spacetime cauchy surface boundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        spacetime cauchy surface boundary) :
    (framework.incompletenessContextAt spacetime cauchy surface boundary)
      |>.NonvacuousDirectionalNullIncompletenessAt
        (framework.incompletenessModelAt spacetime cauchy surface boundary) :=
  (framework.incompletenessContextAt spacetime cauchy surface boundary)
    |>.established_route_exhibits_nonvacuous_directional_null_incompleteness
      (framework.hawking_route_realizes_shared_trapped_surface_incompleteness
        spacetime cauchy surface boundary global trapped focusing
          compactBoundary topology)

theorem established_hawking_incompleteness_realizes_every_shared_claim
    (framework : OpenUniverseFramework T)
    (established :
      framework.toTrappedSurfaceIncompletenessContext
        |>.EstablishedTrappedSurfaceIncompletenessAt
          framework.incompletenessModel) :
    ∀ claim,
      framework.toTrappedSurfaceIncompletenessContext
        |>.ClaimHoldsAt framework.incompletenessModel claim :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.established_incompleteness_realizes_every_shared_claim established

/--
Hawking's selected spacetime, global causal hypotheses, and past-trapped
sphere realize the exact setup required by the shared incompleteness
semantics. The imported reductio calculations are deliberately absent.
-/
theorem hawking_inputs_realize_selected_incompleteness_setup
    (framework : OpenUniverseFramework T)
    (spacetime : T.Spacetime)
    (cauchy : T.Hypersurface)
    (surface : T.Surface)
    (boundary : T.Boundary)
    (global :
      framework.GlobalCausalSetupAt spacetime cauchy surface boundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt spacetime cauchy surface boundary) :
    (framework.incompletenessContextAt spacetime cauchy surface boundary)
      |>.SelectedTrappedSurfaceIncompletenessSetupAt
        (framework.incompletenessModelAt spacetime cauchy surface boundary) :=
  ⟨global.1, global.2, trapped.2⟩

/--
The expanding flat-or-open model, its large-sphere optical calculation, and
the represented homogeneous spacetime supply explicit theory/model and
model/world grounding without assuming Hawking's imported global reductio.
-/
theorem incompleteness_model_inputs_establish_theory_model_grounding
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TheoryModelGroundingAt
        framework.toTrappedSurfaceIncompletenessInterpretation
        .expandingFlatOrOpenUniverseTheory
        .selectedHomogeneousOpenUniverse
        framework.incompletenessModel := by
  have selectedSetup :=
    framework.hawking_inputs_realize_selected_incompleteness_setup
      framework.homogeneousSpacetime framework.homogeneousCauchySurface
        framework.homogeneousLargeSphere framework.homogeneousPastBoundary
          global trapped
  have convergenceResult := convergenceCalculation modelSetup
  have optical := (framework.sufficiently_large_flat_or_open_sphere_is_past_trapped
    modelSetup convergenceCalculation).1
  rcases modelSetup with
    ⟨_valid, robertsonWalker, homogeneous, curvatureAt, flatOrOpen,
      scaleFactorAt, increasing, normalMatter, _metric, _covering⟩
  rcases convergenceResult with
    ⟨_families, sphereIn, _represented, _geometry, _differentiable,
      _expanding, _density, _friedmann, sufficientlyLarge, _margin⟩
  rcases global with
    ⟨_selectedGlobal, _validGlobal, nonsingular, oriented, cauchyIn,
      noncompact, _energyGlobal⟩
  rcases trapped with
    ⟨_selectedTrapped, closed, trappedToward⟩
  have theoryUse :
      framework.toTrappedSurfaceIncompletenessInterpretation
        |>.theoryUsesIncompletenessModel
          .expandingFlatOrOpenUniverseTheory framework.incompletenessModel :=
    ⟨rfl, rfl, robertsonWalker, homogeneous, curvatureAt, flatOrOpen,
      scaleFactorAt, increasing, normalMatter, optical⟩
  have represents :
      framework.toTrappedSurfaceIncompletenessInterpretation
        |>.incompletenessModelRepresentsWorld
          framework.incompletenessModel .selectedHomogeneousOpenUniverse :=
    ⟨rfl, rfl, nonsingular, oriented, cauchyIn, noncompact, sphereIn,
      sufficientlyLarge, closed, trappedToward⟩
  apply
    framework.toTrappedSurfaceIncompletenessContext
      |>.theory_model_inputs_establish_grounding
        framework.toTrappedSurfaceIncompletenessInterpretation
  · exact selectedSetup
  · exact theoryUse
  · exact represents
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem homogeneous_open_universe_establishes_theory_model_grounded_incompleteness
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TheoryModelGroundedTrappedSurfaceIncompletenessAt
        framework.toTrappedSurfaceIncompletenessInterpretation
        .expandingFlatOrOpenUniverseTheory
        .selectedHomogeneousOpenUniverse
        framework.incompletenessModel := by
  have convergence :=
    framework.sufficiently_large_flat_or_open_sphere_is_past_trapped
      modelSetup convergenceCalculation
  have trapped :
      framework.PastTrappedSurfaceSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary :=
    ⟨rfl, convergence.2.2.2.2.1, convergence.2.2.2.2.2⟩
  have established :=
    framework.hawking_route_realizes_shared_trapped_surface_incompleteness
      framework.homogeneousSpacetime framework.homogeneousCauchySurface
        framework.homogeneousLargeSphere framework.homogeneousPastBoundary
          global trapped focusing compactBoundary topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.established_incompleteness_and_grounding_establish_theory_model_grounded_incompleteness
        framework.toTrappedSurfaceIncompletenessInterpretation
        established
        (framework
          |>.incompleteness_model_inputs_establish_theory_model_grounding
            modelSetup convergenceCalculation global trapped)

theorem grounded_hawking_incompleteness_transfers_every_shared_claim
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary) :
    ∀ claim,
      (framework.toTrappedSurfaceIncompletenessContext
          |>.toTheoryModelContext
            framework.toTrappedSurfaceIncompletenessInterpretation
          |>.theoryEntails
            (TrappedSurfaceIncompletenessContext.theoryAt
              HawkingIncompletenessTheory.expandingFlatOrOpenUniverseTheory
              framework.incompletenessModel)
            claim ()) ∧
        (framework.toTrappedSurfaceIncompletenessContext
          |>.toTheoryModelContext
            framework.toTrappedSurfaceIncompletenessInterpretation
          |>.trueIn
            (TrappedSurfaceIncompletenessContext.worldAt
              HawkingIncompletenessWorld.selectedHomogeneousOpenUniverse
              framework.incompletenessModel)
            claim ()) := by
  have grounded :=
    framework
      |>.homogeneous_open_universe_establishes_theory_model_grounded_incompleteness
        modelSetup convergenceCalculation global focusing compactBoundary
          topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.grounded_incompleteness_transfers_complete_route_to_theory_and_world
        grounded

theorem expanding_flat_or_open_model_is_past_null_incomplete
    (framework : OpenUniverseFramework T)
    (global :
      framework.GlobalCausalSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (trapped :
      framework.PastTrappedSurfaceSetupAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.homogeneousSpacetime framework.homogeneousCauchySurface
          framework.homogeneousLargeSphere framework.homogeneousPastBoundary) :
    ¬framework.nullCompleteToward
      framework.homogeneousSpacetime framework.pastDirection
        framework.selectedRegime := by
  have established :=
    framework.hawking_route_realizes_shared_trapped_surface_incompleteness
      framework.homogeneousSpacetime framework.homogeneousCauchySurface
        framework.homogeneousLargeSphere framework.homogeneousPastBoundary
          global trapped focusing compactBoundary topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.established_route_is_directional_null_incompleteness established

def PerturbationRobustnessSetup
    (framework : OpenUniverseFramework T) : Prop :=
  framework.finitePositiveMargin framework.positiveConvergenceMargin ∧
    framework.perturbationOf
      framework.selectedPerturbation framework.homogeneousSpacetime
        framework.perturbedSpacetime framework.selectedRegime ∧
    framework.perturbationSmallRelativeToMargin
      framework.selectedPerturbation framework.positiveConvergenceMargin
        framework.selectedRegime ∧
    framework.largeScaleSimilar
      framework.perturbedSpacetime framework.homogeneousSpacetime
        framework.selectedRegime ∧
    (¬framework.exactLocalSymmetry
      framework.perturbedSpacetime framework.selectedRegime) ∧
    framework.SelectedFiniteConvergenceMarginAt

theorem robustness_setup_retains_original_two_family_margin
    (framework : OpenUniverseFramework T)
    (setup : framework.PerturbationRobustnessSetup) :
    framework.SelectedFiniteConvergenceMarginAt := by
  rcases setup with ⟨_, _, _, _, _, margin⟩
  exact margin

theorem robustness_setup_proves_both_perturbed_past_convergences
    (framework : OpenUniverseFramework T)
    (setup : framework.PerturbationRobustnessSetup) :
    ∀ point : framework.perturbedGeometry.Point,
      0 < framework.computedConvergenceAt framework.inwardPastFamily
        framework.perturbedLargeSphere framework.perturbedSpacetime framework.selectedRegime point ∧
      0 < framework.computedConvergenceAt framework.outwardPastFamily
        framework.perturbedLargeSphere framework.perturbedSpacetime framework.selectedRegime point := by
  intro point
  exact (framework.finiteConvergenceMarginReadout point).finite_margin_preserves_both_past_null_convergences
    (framework.robustness_setup_retains_original_two_family_margin setup point)

/-- The remaining perturbation input concerns represented regular null geometry.
The target convergence signs and residual margin are deductions from the error bounds. -/
def PerturbationRobustnessCalculation (framework : OpenUniverseFramework T) : Prop :=
  framework.PerturbationRobustnessSetup ->
    framework.SelectedPastFamiliesAt ∧
      framework.surfaceGeometryRepresentsAt framework.perturbedGeometry framework.perturbedLargeSphere
        framework.perturbedSpacetime framework.pastDirection framework.selectedRegime ∧
      framework.perturbedGeometry.RegularGeometryAt .past

theorem pointwise_perturbation_estimates_derive_nonvacuous_target_trapping
    (framework : OpenUniverseFramework T)
    (setup : framework.PerturbationRobustnessSetup)
    (calculation : framework.PerturbationRobustnessCalculation) :
    framework.perturbedGeometry.NonvacuousOrientedTrappingAt .past ∧
      0 < framework.convergenceMarginValue framework.positiveConvergenceMargin -
        framework.perturbationBoundValue framework.selectedPerturbation ∧
      ∀ point : framework.perturbedGeometry.Point, ∀ outward : Bool,
        framework.convergenceMarginValue framework.positiveConvergenceMargin -
          framework.perturbationBoundValue framework.selectedPerturbation ≤
            framework.perturbedGeometry.convergenceAt point outward := by
  rcases calculation setup with ⟨families, _represented, regular⟩
  rcases setup with ⟨_finite, _perturbation, small, _similar, _noExactSymmetry, selected⟩
  let reference : framework.perturbedGeometry.Point -> Bool -> Real :=
    fun point outward => framework.homogeneousGeometry.convergenceAt (framework.referencePointAt point) outward
  have lower (point : framework.perturbedGeometry.Point) (outward : Bool) :
      framework.convergenceMarginValue framework.positiveConvergenceMargin ≤ reference point outward := by
    rcases selected point with ⟨_positive, _nonnegative, _smaller, inwardBound, outwardBound, _inwardError, _outwardError⟩
    cases outward
    · simpa only [reference, finiteConvergenceMarginReadout, computedConvergenceAt, families.1] using inwardBound
    · simpa only [reference, finiteConvergenceMarginReadout, computedConvergenceAt, families.2] using outwardBound
  have controlled (point : framework.perturbedGeometry.Point) (outward : Bool) :
      |framework.perturbedGeometry.convergenceAt point outward - reference point outward| ≤
        framework.perturbationBoundValue framework.selectedPerturbation := by
    rcases selected point with ⟨_positive, _nonnegative, _smaller, _inwardBound, _outwardBound, inwardError, outwardError⟩
    cases outward
    · simpa only [reference, finiteConvergenceMarginReadout, computedConvergenceAt, families.1] using inwardError
    · simpa only [reference, finiteConvergenceMarginReadout, computedConvergenceAt, families.2] using outwardError
  exact framework.perturbedGeometry.uniform_margin_and_pointwise_error_preserve_trapping .past reference
    (framework.convergenceMarginValue framework.positiveConvergenceMargin)
    (framework.perturbationBoundValue framework.selectedPerturbation) regular lower small.2 controlled

def LocalIrregularityInterpretation
    (framework : OpenUniverseFramework T) : Prop :=
  (¬framework.nullCompleteToward
      framework.perturbedSpacetime framework.pastDirection
        framework.selectedRegime) →
    ¬framework.localIrregularitiesPreventPastIncompleteness
      framework.perturbedSpacetime framework.selectedRegime

theorem finite_convergence_margin_preserves_a_past_trapped_surface
    (framework : OpenUniverseFramework T)
    (setup : framework.PerturbationRobustnessSetup)
    (calculation : framework.PerturbationRobustnessCalculation) :
    framework.convergenceMarginPreserved
        framework.selectedPerturbation framework.inwardPastFamily
          framework.perturbedLargeSphere framework.pastDirection
            framework.perturbedSpacetime framework.positiveConvergenceMargin
              framework.selectedRegime ∧
      framework.convergenceMarginPreserved
        framework.selectedPerturbation framework.outwardPastFamily
          framework.perturbedLargeSphere framework.pastDirection
            framework.perturbedSpacetime framework.positiveConvergenceMargin
              framework.selectedRegime ∧
      framework.PastTrappedSurfaceSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary := by
  have derived := framework.pointwise_perturbation_estimates_derive_nonvacuous_target_trapping setup calculation
  rcases calculation setup with ⟨_families, represented, regular⟩
  refine ⟨⟨rfl, derived.2.1, ?_⟩, ⟨rfl, derived.2.1, ?_⟩,
    ⟨rfl, ⟨represented, regular⟩, ⟨rfl, derived.1.2⟩⟩⟩
  · intro point
    exact derived.2.2 point (framework.normalFamilyValue framework.inwardPastFamily)
  · intro point
    exact derived.2.2 point (framework.normalFamilyValue framework.outwardPastFamily)

/--
Raw source premises for Hawking's stability explanation. They retain the
homogeneous large-sphere convergence route and the finite-margin perturbation
route, but no shared established stability endpoint or downstream
incompleteness result.
-/
def hawkingTrappedSurfaceStabilityDerivationObtains
    (framework : OpenUniverseFramework T) :
    HawkingTrappedSurfaceStabilityDerivation -> Prop
  | .finiteConvergenceMarginPerturbation =>
      framework.OpenUniverseModelSetup ∧
        framework.LargeSpherePastConvergenceCalculation ∧
          framework.PerturbationRobustnessSetup ∧
            framework.PerturbationRobustnessCalculation

def stabilityCalculationModel
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceStabilityCalculationModel
      T.Description T.Spacetime T.Spacetime T.Surface T.Direction T.Regime :=
  framework.toTrappedSurfaceStabilityContext.calculationModel

theorem stability_model_retains_paper_semantics
    (framework : OpenUniverseFramework T) :
    framework.toTrappedSurfaceStabilityContext
      |>.SelectedTrappedSurfaceStabilitySemanticsAt
        framework.stabilityCalculationModel :=
  rfl

theorem homogeneous_large_sphere_realizes_shared_reference_trapping
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation) :
    framework.toTrappedSurfaceStabilityContext
      |>.ReferenceTrappedSurfaceSetupAt
        framework.stabilityCalculationModel := by
  have result :=
    framework.sufficiently_large_flat_or_open_sphere_is_past_trapped
      modelSetup convergenceCalculation
  rcases result with
    ⟨_optical, _inward, _outward, _margin, closed, trapped⟩
  exact ⟨rfl, modelSetup.1, rfl, closed, trapped⟩

theorem perturbation_setup_realizes_shared_controlled_target
    (framework : OpenUniverseFramework T)
    (setup : framework.PerturbationRobustnessSetup) :
    framework.toTrappedSurfaceStabilityContext
      |>.ControlledTargetSetupAt
        framework.stabilityCalculationModel := by
  rcases setup with
    ⟨finite, perturbation, small, similar, noExactSymmetry, _sourceMargin⟩
  exact
    ⟨rfl, rfl, rfl, rfl, finite, perturbation, small, similar,
      noExactSymmetry⟩

theorem hawking_inputs_realize_selected_stability_setup
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup) :
    framework.toTrappedSurfaceStabilityContext
      |>.SelectedTrappedSurfaceStabilitySetupAt
        framework.stabilityCalculationModel := by
  have reference :=
    framework.homogeneous_large_sphere_realizes_shared_reference_trapping
      modelSetup convergenceCalculation
  have target :=
    framework.perturbation_setup_realizes_shared_controlled_target
      robustnessSetup
  exact ⟨reference.1, reference.2, target.2⟩

theorem perturbation_calculation_realizes_shared_stability_calculation
    (framework : OpenUniverseFramework T)
    (sourceMargin : framework.SelectedFiniteConvergenceMarginAt)
    (calculation : framework.PerturbationRobustnessCalculation) :
    framework.toTrappedSurfaceStabilityContext
      |>.StabilityCalculationAt
        framework.stabilityCalculationModel := by
  intro _reference controlledTarget
  rcases controlledTarget with
    ⟨_targetRealization, _targetEq, _referenceEq, finite, perturbation,
      small, similar, noExactSymmetry⟩
  have setup : framework.PerturbationRobustnessSetup :=
    ⟨finite, perturbation, small, similar, noExactSymmetry, sourceMargin⟩
  have result := framework.finite_convergence_margin_preserves_a_past_trapped_surface setup calculation
  exact ⟨result.2.2.2.1, result.2.2.2.2⟩

theorem hawking_inputs_make_shared_stability_route_applicable
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation) :
    framework.toTrappedSurfaceStabilityContext
      |>.TrappedSurfaceStabilityRouteApplicableAt
        framework.stabilityCalculationModel :=
  framework.toTrappedSurfaceStabilityContext
    |>.setup_and_stability_calculation_make_route_applicable
      (framework.homogeneous_large_sphere_realizes_shared_reference_trapping
        modelSetup convergenceCalculation)
      (framework.perturbation_setup_realizes_shared_controlled_target
        robustnessSetup)
      (framework
        |>.perturbation_calculation_realizes_shared_stability_calculation
          (framework.robustness_setup_retains_original_two_family_margin
            robustnessSetup)
          robustnessCalculation)

/--
Hawking's raw large-sphere and finite-margin perturbation inputs realize the
ordinary shared structural stability explanation without consuming an
established endpoint.
-/
theorem
    hawking_inputs_realize_structural_trapped_surface_stability_explanation
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation) :
    framework.toTrappedSurfaceStabilityContext
      |>.DirectStructuralTrappedSurfaceStabilityExplanationAt
        framework.stabilityCalculationModel :=
  framework.toTrappedSurfaceStabilityContext
    |>.applicable_route_realizes_structural_trapped_surface_stability_explanation
      (framework.hawking_inputs_make_shared_stability_route_applicable
        modelSetup convergenceCalculation robustnessSetup
          robustnessCalculation)

/--
The typed Hawking source reconstructs the raw shared stability route rather
than storing an established endpoint or ordinary explanation.
-/
theorem
    hawking_stability_source_derivation_makes_shared_route_applicable
    (framework : OpenUniverseFramework T)
    (source :
      framework.hawkingTrappedSurfaceStabilityDerivationObtains
        .finiteConvergenceMarginPerturbation) :
    framework.toTrappedSurfaceStabilityContext
      |>.TrappedSurfaceStabilityRouteApplicableAt
        framework.stabilityCalculationModel := by
  rcases source with
    ⟨modelSetup, convergenceCalculation, robustnessSetup,
      robustnessCalculation⟩
  exact
    framework.hawking_inputs_make_shared_stability_route_applicable
      modelSetup convergenceCalculation robustnessSetup robustnessCalculation

/--
Hawking's typed finite-margin derivation realizes the source-sensitive shared
stability explanation without consuming the ordinary explanation or the
downstream incompleteness composition.
-/
theorem
    finite_margin_perturbation_source_inputs_realize_source_structural_trapped_surface_stability_explanation
    (framework : OpenUniverseFramework T)
    (source :
      framework.hawkingTrappedSurfaceStabilityDerivationObtains
        .finiteConvergenceMarginPerturbation) :
    framework.toTrappedSurfaceStabilityContext
      |>.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
        framework.stabilityCalculationModel
          .finiteConvergenceMarginPerturbation
            framework.hawkingTrappedSurfaceStabilityDerivationObtains :=
  framework.toTrappedSurfaceStabilityContext
    |>.source_derivation_and_applicable_route_realize_source_structural_trapped_surface_stability_explanation
      framework.stabilityCalculationModel
      .finiteConvergenceMarginPerturbation
      framework.hawkingTrappedSurfaceStabilityDerivationObtains source
      (framework
        |>.hawking_stability_source_derivation_makes_shared_route_applicable
          source)

theorem finite_margin_perturbation_realizes_shared_trapped_surface_stability
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation) :
    framework.toTrappedSurfaceStabilityContext
      |>.EstablishedTrappedSurfaceStabilityAt
        framework.stabilityCalculationModel :=
  framework.toTrappedSurfaceStabilityContext
    |>.applicable_route_establishes_trapped_surface_stability
      (framework.hawking_inputs_make_shared_stability_route_applicable
        modelSetup convergenceCalculation robustnessSetup
          robustnessCalculation)

theorem finite_margin_perturbation_exhibits_nonvacuous_shared_trapped_surface_stability
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation) :
    framework.stabilityCalculationModel
      |>.NonvacuousTrappedSurfaceStabilityAt :=
  framework.toTrappedSurfaceStabilityContext
    |>.established_stability_exhibits_nonvacuous_trapped_surface_stability
      (framework
        |>.finite_margin_perturbation_realizes_shared_trapped_surface_stability
          modelSetup convergenceCalculation robustnessSetup
          robustnessCalculation)

inductive HawkingStabilityTheory where
  | finiteMarginOpenUniverse
deriving DecidableEq

inductive HawkingStabilityWorld where
  | selectedPerturbedOpenUniverse
deriving DecidableEq

def HawkingStabilityModelMatches
    (framework : OpenUniverseFramework T)
    (model :
      TrappedSurfaceStabilityCalculationModel
        T.Description T.Spacetime T.Spacetime T.Surface T.Direction
          T.Regime) : Prop :=
  model = framework.stabilityCalculationModel

def toTrappedSurfaceStabilityInterpretation
    (framework : OpenUniverseFramework T) :
    TrappedSurfaceStabilityInterpretation
      HawkingStabilityTheory HawkingStabilityWorld
        T.Description T.Spacetime T.Spacetime T.Surface T.Direction
          T.Regime where
  theoryUsesStabilityModel := fun theory model =>
    theory = .finiteMarginOpenUniverse ∧
      framework.HawkingStabilityModelMatches model ∧
        framework.OpenUniverseModelSetup ∧
          framework.PerturbationRobustnessSetup
  stabilityModelRepresentsWorld := fun model world =>
    world = .selectedPerturbedOpenUniverse ∧
      framework.HawkingStabilityModelMatches model ∧
        framework.OpenUniverseModelSetup ∧
          framework.PerturbationRobustnessSetup
  theoryClaim := fun _ model claim =>
    framework.toTrappedSurfaceStabilityContext
      |>.StabilityClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toTrappedSurfaceStabilityContext
      |>.StabilityClaimHoldsAt model claim

theorem hawking_stability_model_inputs_establish_theory_model_grounding
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup) :
    framework.toTrappedSurfaceStabilityContext
      |>.TheoryModelGroundingAt
        framework.toTrappedSurfaceStabilityInterpretation
          .finiteMarginOpenUniverse .selectedPerturbedOpenUniverse
            framework.stabilityCalculationModel := by
  have modelMatches :
      framework.HawkingStabilityModelMatches
        framework.stabilityCalculationModel :=
    rfl
  have theoryUse :
      framework.toTrappedSurfaceStabilityInterpretation
        |>.theoryUsesStabilityModel
          .finiteMarginOpenUniverse framework.stabilityCalculationModel :=
    ⟨rfl, modelMatches, modelSetup, robustnessSetup⟩
  have representation :
      framework.toTrappedSurfaceStabilityInterpretation
        |>.stabilityModelRepresentsWorld
          framework.stabilityCalculationModel
            .selectedPerturbedOpenUniverse :=
    ⟨rfl, modelMatches, modelSetup, robustnessSetup⟩
  exact
    framework.toTrappedSurfaceStabilityContext
      |>.theory_model_inputs_establish_grounding
        framework.toTrappedSurfaceStabilityInterpretation
        (framework.hawking_inputs_realize_selected_stability_setup
          modelSetup convergenceCalculation robustnessSetup)
        theoryUse representation
        (by intro _ conclusion; exact conclusion)
        (by intro _ conclusion; exact conclusion)

theorem finite_margin_perturbation_establishes_grounded_stability
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation) :
    framework.toTrappedSurfaceStabilityContext
      |>.TheoryModelGroundedTrappedSurfaceStabilityAt
        framework.toTrappedSurfaceStabilityInterpretation
          .finiteMarginOpenUniverse .selectedPerturbedOpenUniverse
            framework.stabilityCalculationModel := by
  have established :=
    framework
      |>.finite_margin_perturbation_realizes_shared_trapped_surface_stability
        modelSetup convergenceCalculation robustnessSetup
          robustnessCalculation
  exact
    framework.toTrappedSurfaceStabilityContext
      |>.established_stability_and_grounding_establish_grounded_stability
        established
        (framework
          |>.hawking_stability_model_inputs_establish_theory_model_grounding
            modelSetup convergenceCalculation robustnessSetup)

theorem grounded_hawking_stability_transfers_every_shared_claim
    (framework : OpenUniverseFramework T)
    (grounded :
      framework.toTrappedSurfaceStabilityContext
        |>.TheoryModelGroundedTrappedSurfaceStabilityAt
          framework.toTrappedSurfaceStabilityInterpretation
          .finiteMarginOpenUniverse .selectedPerturbedOpenUniverse
          framework.stabilityCalculationModel) :
    ∀ claim : TrappedSurfaceStabilityClaim,
      (framework.toTrappedSurfaceStabilityContext.toTheoryModelContext
        framework.toTrappedSurfaceStabilityInterpretation
        |>.theoryEntails
          (TrappedSurfaceStabilityContext.stabilityTheoryAt
            HawkingStabilityTheory.finiteMarginOpenUniverse
            framework.stabilityCalculationModel)
          claim ()) ∧
        (framework.toTrappedSurfaceStabilityContext.toTheoryModelContext
          framework.toTrappedSurfaceStabilityInterpretation
          |>.trueIn
            (TrappedSurfaceStabilityContext.stabilityWorldAt
              HawkingStabilityWorld.selectedPerturbedOpenUniverse
              framework.stabilityCalculationModel)
            claim ()) :=
  framework.toTrappedSurfaceStabilityContext
    |>.grounded_stability_transfers_all_claims grounded

/--
Hawking's perturbed-universe reductio has a distinct selected spacetime,
Cauchy surface, trapped sphere, and past causal boundary. Its source contains
the finite-margin perturbation calculation and the independently assumed
global, focusing, boundary, and topology contracts for that perturbed model.
-/
def hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
    (framework : OpenUniverseFramework T) :
    HawkingPerturbedDirectionalNullIncompletenessDerivation → Prop
  | .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio =>
      framework.PerturbationRobustnessSetup ∧
        framework.PerturbationRobustnessCalculation ∧
          framework.GlobalCausalSetupAt
              framework.perturbedSpacetime framework.perturbedCauchySurface
                framework.perturbedLargeSphere
                  framework.perturbedPastBoundary ∧
            framework.ImportedFocusingCalculationAt
                framework.perturbedSpacetime framework.perturbedCauchySurface
                  framework.perturbedLargeSphere
                    framework.perturbedPastBoundary ∧
              framework.ImportedCompactBoundaryCalculationAt
                  framework.perturbedSpacetime framework.perturbedCauchySurface
                    framework.perturbedLargeSphere
                      framework.perturbedPastBoundary ∧
                framework.ImportedTopologyObstructionAt
                  framework.perturbedSpacetime framework.perturbedCauchySurface
                    framework.perturbedLargeSphere
                      framework.perturbedPastBoundary

/--
The source-sensitive perturbed past-incompleteness explanation uses the
perturbed selected sphere and Cauchy data. Hawking's earlier homogeneous
large-sphere source cannot be substituted for this different model.
-/
theorem
    finite_margin_perturbed_source_inputs_realize_source_structural_incompleteness_explanation
    (framework : OpenUniverseFramework T)
    (source :
      framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
        .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        framework.perturbedIncompletenessModel
          .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio
            framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains := by
  obtain ⟨robustnessSetup, robustnessCalculation, global, focusing,
    compactBoundary, topology⟩ := source
  have realizedSource :
      framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
        .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio :=
    ⟨robustnessSetup, robustnessCalculation, global, focusing,
      compactBoundary, topology⟩
  have trapped :=
    framework.finite_convergence_margin_preserves_a_past_trapped_surface
      robustnessSetup robustnessCalculation
  have route :=
    framework.hawking_inputs_make_shared_incompleteness_route_applicable
      framework.perturbedSpacetime framework.perturbedCauchySurface
        framework.perturbedLargeSphere framework.perturbedPastBoundary
          global trapped.2.2 focusing compactBoundary topology
  exact
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.source_derivation_and_applicable_route_realize_source_structural_directional_null_incompleteness
        .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio
          framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
            realizedSource route

/--
Hawking's joining argument retains the literal flat-or-open large-sphere
formula, both distinct past-null convergence margins, both perturbatively
preserved convergences, strict smallness relative to the positive margin,
absence of exact local symmetry, and the imported perturbed global reductio.
-/
def hawkingStabilityIncompletenessHandoffDerivationObtains
    (framework : OpenUniverseFramework T) :
    HawkingStabilityIncompletenessHandoffDerivation → Prop
  | .largeSphereTwoPastConvergencesFiniteMarginPerturbationImportedPenrose =>
      framework.hawkingTrappedSurfaceStabilityDerivationObtains
          .finiteConvergenceMarginPerturbation ∧
        framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
            .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio ∧
          framework.PrintedLargeSphereConvergenceFormulaAt ∧
            framework.convergencePositiveByMargin
                framework.inwardPastFamily framework.homogeneousLargeSphere
                  framework.pastDirection framework.homogeneousSpacetime
                    framework.positiveConvergenceMargin
                      framework.selectedRegime ∧
              framework.convergencePositiveByMargin
                  framework.outwardPastFamily framework.homogeneousLargeSphere
                    framework.pastDirection framework.homogeneousSpacetime
                      framework.positiveConvergenceMargin
                        framework.selectedRegime ∧
                framework.convergenceMarginPreserved
                    framework.selectedPerturbation framework.inwardPastFamily
                      framework.perturbedLargeSphere framework.pastDirection
                        framework.perturbedSpacetime
                          framework.positiveConvergenceMargin
                            framework.selectedRegime ∧
                  framework.convergenceMarginPreserved
                      framework.selectedPerturbation
                        framework.outwardPastFamily
                          framework.perturbedLargeSphere framework.pastDirection
                            framework.perturbedSpacetime
                              framework.positiveConvergenceMargin
                                framework.selectedRegime ∧
                    framework.finitePositiveMargin
                        framework.positiveConvergenceMargin ∧
                      framework.perturbationSmallRelativeToMargin
                          framework.selectedPerturbation
                            framework.positiveConvergenceMargin
                              framework.selectedRegime ∧
                        ¬framework.exactLocalSymmetry
                            framework.perturbedSpacetime
                              framework.selectedRegime ∧
                          framework.GlobalCausalSetupAt
                              framework.perturbedSpacetime
                                framework.perturbedCauchySurface
                                  framework.perturbedLargeSphere
                                    framework.perturbedPastBoundary ∧
                            framework.ImportedFocusingCalculationAt
                                framework.perturbedSpacetime
                                  framework.perturbedCauchySurface
                                    framework.perturbedLargeSphere
                                      framework.perturbedPastBoundary ∧
                              framework.ImportedCompactBoundaryCalculationAt
                                  framework.perturbedSpacetime
                                    framework.perturbedCauchySurface
                                      framework.perturbedLargeSphere
                                        framework.perturbedPastBoundary ∧
                                framework.ImportedTopologyObstructionAt
                                  framework.perturbedSpacetime
                                    framework.perturbedCauchySurface
                                      framework.perturbedLargeSphere
                                        framework.perturbedPastBoundary

/--
Hawking's stability and incompleteness contexts use the same paper-local
closed-surface and past-trapping predicates. The finite-margin stability
result may therefore supply the perturbed trapped-surface setup, but none of
the imported focusing or global-topology calculations.
-/
theorem established_hawking_stability_is_admissible_for_incompleteness_trapping
    (framework : OpenUniverseFramework T) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        framework.toTrappedSurfaceStabilityContext
          framework.stabilityCalculationModel := by
  intro _stabilityRoute target
  exact ⟨rfl, target⟩

theorem stable_hawking_inputs_make_shared_incompleteness_route_applicable
    (framework : OpenUniverseFramework T)
    (stability :
      framework.toTrappedSurfaceStabilityContext
        |>.EstablishedTrappedSurfaceStabilityAt
          framework.stabilityCalculationModel)
    (global :
      framework.GlobalCausalSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        framework.perturbedIncompletenessModel :=
  framework.toPerturbedTrappedSurfaceIncompletenessContext
    |>.compatible_stability_and_reductio_inputs_make_route_applicable
      framework.toTrappedSurfaceStabilityContext stability
        framework.established_hawking_stability_is_admissible_for_incompleteness_trapping
          global focusing compactBoundary topology

theorem stable_hawking_route_realizes_shared_trapped_surface_incompleteness
    (framework : OpenUniverseFramework T)
    (stability :
      framework.toTrappedSurfaceStabilityContext
        |>.EstablishedTrappedSurfaceStabilityAt
          framework.stabilityCalculationModel)
    (global :
      framework.GlobalCausalSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.EstablishedTrappedSurfaceIncompletenessAt
        framework.perturbedIncompletenessModel :=
  framework.toPerturbedTrappedSurfaceIncompletenessContext
    |>.compatible_stability_and_reductio_inputs_establish_incompleteness
      framework.toTrappedSurfaceStabilityContext stability
        framework.established_hawking_stability_is_admissible_for_incompleteness_trapping
          global focusing compactBoundary topology

/--
The complete source-order perturbative route: the homogeneous large sphere
and finite convergence margin first establish stable past trapping in the
perturbed universe; the imported focusing, boundary, and topology results
then establish past null incompleteness.
-/
theorem finite_margin_stability_composes_into_shared_incompleteness
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.EstablishedTrappedSurfaceIncompletenessAt
        framework.perturbedIncompletenessModel := by
  have stability :=
    framework
      |>.finite_margin_perturbation_realizes_shared_trapped_surface_stability
        modelSetup convergenceCalculation robustnessSetup
          robustnessCalculation
  exact
    framework.stable_hawking_route_realizes_shared_trapped_surface_incompleteness
      stability global focusing compactBoundary topology

/--
The perturbative source-order route retains the nonvacuous finite-margin
stability child together with the downstream past-incompleteness endpoint.
-/
theorem
    finite_margin_stability_exhibits_nonvacuous_stability_supported_incompleteness
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
        framework.toTrappedSurfaceStabilityContext
          framework.stabilityCalculationModel := by
  have stability :=
    framework
      |>.finite_margin_perturbation_realizes_shared_trapped_surface_stability
        modelSetup convergenceCalculation robustnessSetup
          robustnessCalculation
  exact
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.compatible_stability_and_reductio_inputs_exhibit_nonvacuous_stability_supported_incompleteness
        framework.toTrappedSurfaceStabilityContext stability
        framework.established_hawking_stability_is_admissible_for_incompleteness_trapping
          global focusing compactBoundary topology

/--
Hawking's literal homogeneous large-sphere convergence formula and strict
finite-margin perturbation realize source-sensitive past incompleteness of
the perturbed universe. The homogeneous and perturbed spacetime/surface data
remain distinct, and Penrose's imported global steps are retained explicitly.
-/
theorem
    large_sphere_finite_margin_and_perturbed_penrose_reductio_realize_source_sensitive_incompleteness
    (framework : OpenUniverseFramework T)
    (stabilitySource :
      framework.hawkingTrappedSurfaceStabilityDerivationObtains
        .finiteConvergenceMarginPerturbation)
    (reductioSource :
      framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
        .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio) :
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        framework.toTrappedSurfaceStabilityContext
          framework.stabilityCalculationModel
            framework.perturbedIncompletenessModel
              .finiteConvergenceMarginPerturbation
                framework.hawkingTrappedSurfaceStabilityDerivationObtains
              .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio
                framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
              .largeSphereTwoPastConvergencesFiniteMarginPerturbationImportedPenrose
                framework.hawkingStabilityIncompletenessHandoffDerivationObtains := by
  obtain ⟨modelSetup, convergenceCalculation, robustnessSetup,
    robustnessCalculation⟩ := stabilitySource
  obtain ⟨_upperRobustnessSetup, _upperRobustnessCalculation, global,
    focusing, compactBoundary, topology⟩ := reductioSource
  have realizedStability :
      framework.hawkingTrappedSurfaceStabilityDerivationObtains
        .finiteConvergenceMarginPerturbation :=
    ⟨modelSetup, convergenceCalculation, robustnessSetup,
      robustnessCalculation⟩
  have realizedReductio :
      framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
        .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio :=
    ⟨robustnessSetup, robustnessCalculation, global, focusing,
      compactBoundary, topology⟩
  have largeSphere :=
    framework.sufficiently_large_flat_or_open_sphere_is_past_trapped
      modelSetup convergenceCalculation
  have printed :=
    framework.large_sphere_calculation_retains_printed_convergence_formula
      modelSetup convergenceCalculation
  have preserved := framework.finite_convergence_margin_preserves_a_past_trapped_surface
    robustnessSetup robustnessCalculation
  have supported :=
    framework
      |>.finite_margin_stability_exhibits_nonvacuous_stability_supported_incompleteness
        modelSetup convergenceCalculation robustnessSetup robustnessCalculation
          global focusing compactBoundary topology
  have stabilityExplanation :=
    framework
      |>.finite_margin_perturbation_source_inputs_realize_source_structural_trapped_surface_stability_explanation
        realizedStability
  have incompletenessExplanation :=
    framework
      |>.finite_margin_perturbed_source_inputs_realize_source_structural_incompleteness_explanation
        realizedReductio
  apply
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_stability_supported_incompleteness
        framework.toTrappedSurfaceStabilityContext
        .finiteConvergenceMarginPerturbation
        framework.hawkingTrappedSurfaceStabilityDerivationObtains
        .finiteMarginPerturbedPastTrappedSphereWithImportedPenroseReductio
        framework.hawkingPerturbedDirectionalNullIncompletenessDerivationObtains
        .largeSphereTwoPastConvergencesFiniteMarginPerturbationImportedPenrose
        framework.hawkingStabilityIncompletenessHandoffDerivationObtains
  · exact framework.stability_model_retains_paper_semantics
  · exact framework.perturbed_incompleteness_model_retains_paper_semantics
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact supported
  · exact stabilityExplanation
  · exact incompletenessExplanation
  · exact
      ⟨realizedStability, realizedReductio, printed, largeSphere.2.1,
        largeSphere.2.2.1, preserved.1, preserved.2.1,
        robustnessSetup.1, robustnessSetup.2.2.1,
        robustnessSetup.2.2.2.2.1, global, focusing, compactBoundary,
        topology⟩

theorem finite_margin_stability_preserves_past_incompleteness_under_irregularities
    (framework : OpenUniverseFramework T)
    (modelSetup : framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      framework.LargeSpherePastConvergenceCalculation)
    (robustnessSetup : framework.PerturbationRobustnessSetup)
    (robustnessCalculation :
      framework.PerturbationRobustnessCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (interpretation : framework.LocalIrregularityInterpretation) :
    (¬framework.nullCompleteToward
        framework.perturbedSpacetime framework.pastDirection
          framework.selectedRegime) ∧
      ¬framework.localIrregularitiesPreventPastIncompleteness
        framework.perturbedSpacetime framework.selectedRegime := by
  have established :=
    framework.finite_margin_stability_composes_into_shared_incompleteness
      modelSetup convergenceCalculation robustnessSetup robustnessCalculation
        global focusing compactBoundary topology
  have incomplete :=
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.established_route_is_directional_null_incompleteness established
  exact ⟨incomplete, interpretation incomplete⟩

theorem local_irregularities_do_not_remove_past_incompleteness
    (framework : OpenUniverseFramework T)
    (robustSetup : framework.PerturbationRobustnessSetup)
    (robustCalculation : framework.PerturbationRobustnessCalculation)
    (global :
      framework.GlobalCausalSetupAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (focusing :
      framework.ImportedFocusingCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (compactBoundary :
      framework.ImportedCompactBoundaryCalculationAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (topology :
      framework.ImportedTopologyObstructionAt
        framework.perturbedSpacetime framework.perturbedCauchySurface
          framework.perturbedLargeSphere framework.perturbedPastBoundary)
    (interpretation : framework.LocalIrregularityInterpretation) :
    (¬framework.nullCompleteToward
        framework.perturbedSpacetime framework.pastDirection
          framework.selectedRegime) ∧
      ¬framework.localIrregularitiesPreventPastIncompleteness
        framework.perturbedSpacetime framework.selectedRegime := by
  have trapped :=
    framework
      |>.finite_convergence_margin_preserves_a_past_trapped_surface
        robustSetup robustCalculation
  have established :=
    framework.hawking_route_realizes_shared_trapped_surface_incompleteness
      framework.perturbedSpacetime framework.perturbedCauchySurface
        framework.perturbedLargeSphere framework.perturbedPastBoundary
          global trapped.2.2 focusing compactBoundary topology
  have incomplete :=
    framework.toPerturbedTrappedSurfaceIncompletenessContext
      |>.established_route_is_directional_null_incompleteness established
  constructor
  · exact incomplete
  · exact interpretation incomplete

def WeakerGlobalConditions
    (framework : OpenUniverseFramework T) : Prop :=
  framework.matterDefinesUniqueTimelikeCongruence
      framework.matterFlow framework.perturbedSpacetime
        framework.selectedRegime ∧
    framework.coveringSpaceHasNoClosedTimelikeLines
      framework.perturbedSpacetime framework.selectedRegime ∧
    framework.completeConnectedNoncompactSpacelikeSurface
      framework.perturbedCauchySurface framework.perturbedSpacetime
        framework.selectedRegime ∧
    framework.densityHasPositiveLowerBound
      framework.selectedDensity framework.perturbedCauchySurface
        framework.selectedRegime ∧
    framework.normalFlowScalarProductBounded
      framework.matterFlow framework.perturbedCauchySurface
        framework.selectedRegime ∧
    framework.SelectedMatterFlowGlobalConditionsAt

theorem weaker_conditions_retain_original_matter_flow_bounds
    (framework : OpenUniverseFramework T)
    (conditions : framework.WeakerGlobalConditions) :
    framework.SelectedMatterFlowGlobalConditionsAt := by
  rcases conditions with ⟨_, _, _, _, _, source⟩
  exact source

def WeakerGlobalReplacementCalculation
    (framework : OpenUniverseFramework T) : Prop :=
  framework.WeakerGlobalConditions →
    framework.weakerConditionsReplaceCauchyAssumption
      framework.perturbedSpacetime framework.selectedRegime

theorem matter_flow_conditions_supply_the_proposed_global_replacement
    (framework : OpenUniverseFramework T)
    (conditions : framework.WeakerGlobalConditions)
    (calculation : framework.WeakerGlobalReplacementCalculation) :
    framework.weakerConditionsReplaceCauchyAssumption
      framework.perturbedSpacetime framework.selectedRegime :=
  calculation conditions

def PaperScope
    (framework : OpenUniverseFramework T) : Prop :=
  ¬framework.curvatureDivergenceCalculated
      framework.perturbedSpacetime framework.selectedRegime ∧
    ¬framework.futureIncompletenessEstablished
      framework.perturbedSpacetime framework.selectedRegime ∧
    ¬framework.closedUniverseExtensionEstablished framework.selectedRegime

theorem paper_scope_keeps_direction_and_open_universe_extension_explicit
    (framework : OpenUniverseFramework T)
    (pastIncomplete :
      ¬framework.nullCompleteToward
        framework.perturbedSpacetime framework.pastDirection
          framework.selectedRegime)
    (interpretation :
      framework.physicalSingularityInterpretation
        framework.perturbedSpacetime framework.pastDirection
          framework.selectedRegime)
    (scope : framework.PaperScope) :
    (¬framework.nullCompleteToward
        framework.perturbedSpacetime framework.pastDirection
          framework.selectedRegime) ∧
      framework.physicalSingularityInterpretation
        framework.perturbedSpacetime framework.pastDirection
          framework.selectedRegime ∧
      ¬framework.curvatureDivergenceCalculated
        framework.perturbedSpacetime framework.selectedRegime ∧
      ¬framework.futureIncompletenessEstablished
        framework.perturbedSpacetime framework.selectedRegime ∧
      ¬framework.closedUniverseExtensionEstablished framework.selectedRegime :=
  ⟨pastIncomplete, interpretation, scope.1, scope.2.1, scope.2.2⟩

namespace Countermodels

structure ReducedPrintedLargeSphereConvergenceModel where
  expansionTerm : ℝ
  radialTerm : ℝ
  inwardConvergence : ℝ
  outwardConvergence : ℝ
  friedmannLeft : ℝ
  density : ℝ
  margin : ℝ

def largeSphereSetupAndFriedmannRelation
    (model : ReducedPrintedLargeSphereConvergenceModel) : Prop :=
  0 < model.expansionTerm ∧
    0 ≤ model.radialTerm ∧
      0 < model.density ∧
        model.friedmannLeft = model.density ∧
          model.outwardConvergence =
              model.expansionTerm + model.radialTerm ∧
            0 < model.margin ∧
              model.margin ≤ model.outwardConvergence

def retainsPrintedLargeSphereConvergenceFormula
    (model : ReducedPrintedLargeSphereConvergenceModel) : Prop :=
  model.inwardConvergence = model.expansionTerm - model.radialTerm ∧
    model.outwardConvergence = model.expansionTerm + model.radialTerm ∧
      model.friedmannLeft = model.density ∧
        0 < model.margin ∧
          model.margin ≤ model.inwardConvergence ∧
            model.margin ≤ model.outwardConvergence

def wrongPrintedLargeSphereConvergenceModel :
    ReducedPrintedLargeSphereConvergenceModel :=
  { expansionTerm := 2
    radialTerm := 2
    inwardConvergence := 1
    outwardConvergence := 4
    friedmannLeft := 3
    density := 3
    margin := 1 }

theorem large_sphere_setup_and_friedmann_relation_do_not_supply_full_convergence_formula :
    largeSphereSetupAndFriedmannRelation
        wrongPrintedLargeSphereConvergenceModel ∧
      ¬retainsPrintedLargeSphereConvergenceFormula
        wrongPrintedLargeSphereConvergenceModel := by
  norm_num [largeSphereSetupAndFriedmannRelation,
    retainsPrintedLargeSphereConvergenceFormula,
    wrongPrintedLargeSphereConvergenceModel]

structure ReducedPerturbedConvergenceModel where
  inwardReference : ℝ
  outwardReference : ℝ
  inwardPerturbed : ℝ
  outwardPerturbed : ℝ
  perturbationSize : ℝ
  referenceMargin : ℝ

def nonnegativeReferenceAndControlledPerturbation
    (model : ReducedPerturbedConvergenceModel) : Prop :=
  0 ≤ model.inwardReference ∧
    0 ≤ model.outwardReference ∧
      0 < model.perturbationSize ∧
        abs (model.inwardPerturbed - model.inwardReference) ≤
            model.perturbationSize ∧
          abs (model.outwardPerturbed - model.outwardReference) ≤
            model.perturbationSize

def strictReferenceMargin
    (model : ReducedPerturbedConvergenceModel) : Prop :=
  0 < model.referenceMargin ∧
    model.referenceMargin ≤ model.inwardReference ∧
      model.referenceMargin ≤ model.outwardReference

def perturbedSphereRemainsTrapped
    (model : ReducedPerturbedConvergenceModel) : Prop :=
  0 < model.inwardPerturbed ∧
    0 < model.outwardPerturbed

noncomputable def zeroMarginWithControlledPerturbation :
    ReducedPerturbedConvergenceModel :=
  { inwardReference := 0
    outwardReference := 1
    inwardPerturbed := -1 / 4
    outwardPerturbed := 3 / 4
    perturbationSize := 1 / 2
    referenceMargin := 0 }

theorem nonnegative_convergence_without_strict_margin_does_not_supply_robustness :
    nonnegativeReferenceAndControlledPerturbation
        zeroMarginWithControlledPerturbation ∧
      ¬strictReferenceMargin zeroMarginWithControlledPerturbation ∧
      ¬perturbedSphereRemainsTrapped
        zeroMarginWithControlledPerturbation := by
  norm_num [nonnegativeReferenceAndControlledPerturbation,
    strictReferenceMargin, perturbedSphereRemainsTrapped,
    zeroMarginWithControlledPerturbation]

structure ReducedDirectionalNullExtentModel where
  pastAffineLength : ℝ
  pastExtensionObstruction : ℝ
  futureAffineReach : ℕ → ℕ

def pastNullIncomplete
    (model : ReducedDirectionalNullExtentModel) : Prop :=
  0 < model.pastAffineLength ∧
    0 < model.pastExtensionObstruction

def futureNullIncomplete
    (model : ReducedDirectionalNullExtentModel) : Prop :=
  ∃ affineCutoff : ℕ, ∀ sample : ℕ,
    model.futureAffineReach sample ≤ affineCutoff

def pastIncompleteWithUnboundedFutureAffineReach :
    ReducedDirectionalNullExtentModel :=
  { pastAffineLength := 1
    pastExtensionObstruction := 1
    futureAffineReach := fun sample => sample }

theorem past_incompleteness_does_not_establish_future_incompleteness :
    pastNullIncomplete pastIncompleteWithUnboundedFutureAffineReach ∧
      ¬futureNullIncomplete pastIncompleteWithUnboundedFutureAffineReach := by
  constructor
  · norm_num [pastNullIncomplete,
      pastIncompleteWithUnboundedFutureAffineReach]
  · rintro ⟨affineCutoff, bounded⟩
    have impossible := bounded (affineCutoff + 1)
    norm_num [pastIncompleteWithUnboundedFutureAffineReach] at impossible

noncomputable def flatRobertsonWalkerMetric :
    RobertsonWalkerMetricFormulaReadout :=
  { RobertsonWalkerMetricFormulaReadout.originalHyperbolicMetricReadout with
      curvatureIndexValue := 0
      metricCoefficientValueAt := fun component =>
        match component with
        | .cosmicTime => 1
        | .radial => -4
        | .polar => -4
        | .azimuthal => -4 }

theorem flat_robertson_walker_metric_does_not_have_negative_curvature :
    flatRobertsonWalkerMetric.SourceFormulaAt ∧
      ¬flatRobertsonWalkerMetric.curvatureIndexValue = -1 := by
  change
    ((0 < (2 : Real) ∧ 0 < (1 : Real) ∧
      ((0 : Real) = 0 ∨ (0 : Real) = -1 ∨ (0 : Real) = 1) ∧
        0 < 1 - (0 : Real) * 1 ^ 2) ∧
      ((1 : Real) = 1 ∧
        (-4 : Real) = -(2 ^ 2 / (1 - (0 : Real) * 1 ^ 2)) ∧
          (-4 : Real) = -(2 ^ 2 * 1 ^ 2) ∧
            (-4 : Real) =
              -(2 ^ 2 * 1 ^ 2 * Real.sin (Real.pi / 2) ^ 2))) ∧
      ¬(0 : Real) = -1
  norm_num [Real.sin_pi_div_two]

noncomputable def closedRobertsonWalkerMetric :
    RobertsonWalkerMetricFormulaReadout where
  scaleFactorValue := 2
  comovingRadiusValue := 1 / 2
  polarAngleValue := Real.pi / 2
  curvatureIndexValue := 1
  metricCoefficientValueAt := fun component =>
    match component with
    | .cosmicTime => 1
    | .radial => -(16 / 3)
    | .polar => -1
    | .azimuthal => -1

theorem closed_metric_is_defined_but_outside_hawkings_proved_curvature_scope :
    closedRobertsonWalkerMetric.SourceFormulaAt ∧
      ¬(closedRobertsonWalkerMetric.curvatureIndexValue = 0 ∨
        closedRobertsonWalkerMetric.curvatureIndexValue = -1) := by
  change
    ((0 < (2 : Real) ∧ 0 < (1 / 2 : Real) ∧
      ((1 : Real) = 0 ∨ (1 : Real) = -1 ∨ (1 : Real) = 1) ∧
        0 < 1 - (1 : Real) * (1 / 2 : Real) ^ 2) ∧
      ((1 : Real) = 1 ∧
        (-(16 / 3) : Real) =
          -(2 ^ 2 / (1 - (1 : Real) * (1 / 2 : Real) ^ 2)) ∧
          (-1 : Real) = -(2 ^ 2 * (1 / 2 : Real) ^ 2) ∧
            (-1 : Real) =
              -(2 ^ 2 * (1 / 2 : Real) ^ 2 *
                Real.sin (Real.pi / 2) ^ 2))) ∧
      ¬((1 : Real) = 0 ∨ (1 : Real) = -1)
  norm_num [Real.sin_pi_div_two]
  rfl

def QuotientNoncompactAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  ∀ bound : Nat, ∃ sample : Nat,
    bound < readout.quotientCoordinateAt sample

def CoveringCoordinateBoundedAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  ∃ bound : Nat, ∀ sample : Nat,
    readout.coveringCoordinateAt sample ≤ bound

theorem negative_curvature_does_not_make_the_original_quotient_noncompact :
    HyperbolicCoveringReadout.NegativeCurvatureCompactQuotientAt
        HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout ∧
      ¬QuotientNoncompactAt
        HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout := by
  constructor
  · exact
      HyperbolicCoveringReadout.compact_hyperbolic_quotient_and_noncompact_cover_are_realized.1.1
  · intro noncompact
    obtain ⟨sample, impossible⟩ := noncompact 0
    norm_num [HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout]
      at impossible

theorem bounded_quotient_does_not_make_the_covering_orbit_bounded :
    HyperbolicCoveringReadout.NegativeCurvatureCompactQuotientAt
        HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout ∧
      ¬CoveringCoordinateBoundedAt
        HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout := by
  constructor
  · exact
      HyperbolicCoveringReadout.compact_hyperbolic_quotient_and_noncompact_cover_are_realized.1.1
  · rintro ⟨bound, bounded⟩
    have impossible := bounded (bound + 1)
    norm_num [HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout]
      at impossible

noncomputable def zeroDeckTranslationCover : HyperbolicCoveringReadout :=
  { HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout with
      deckTranslationStep := 0
      coveringCoordinateAt := fun _ => 0 }

theorem zero_deck_translation_does_not_generate_noncompact_cover :
    zeroDeckTranslationCover.NegativeCurvatureCompactQuotientAt ∧
      ¬zeroDeckTranslationCover.NoncompactCoverAt := by
  constructor
  · norm_num [HyperbolicCoveringReadout.NegativeCurvatureCompactQuotientAt,
      zeroDeckTranslationCover,
      HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout]
  · intro noncompact
    obtain ⟨sample, impossible⟩ := noncompact 0
    norm_num [zeroDeckTranslationCover] at impossible

def CoveringPastObstructionAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  0 < readout.coveringPastAffineLength ∧
    0 < readout.coveringPastExtensionObstruction

def QuotientPastObstructionAt
    (readout : HyperbolicCoveringReadout) : Prop :=
  0 < readout.quotientPastAffineLength ∧
    0 < readout.quotientPastExtensionObstruction

noncomputable def missingQuotientObstructionCover :
    HyperbolicCoveringReadout :=
  { HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout with
      quotientPastExtensionObstruction := 0 }

theorem covering_obstruction_without_descent_does_not_obstruct_the_quotient :
    CoveringPastObstructionAt missingQuotientObstructionCover ∧
      ¬QuotientPastObstructionAt missingQuotientObstructionCover := by
  norm_num [CoveringPastObstructionAt, QuotientPastObstructionAt,
    missingQuotientObstructionCover,
    HyperbolicCoveringReadout.originalCompactHyperbolicCoverReadout]

def positiveDensityAndCorrectSphereConvergences
    (model : ReducedPrintedLargeSphereConvergenceModel) : Prop :=
  0 < model.density ∧
    model.friedmannLeft = model.density ∧
      model.inwardConvergence = model.expansionTerm - model.radialTerm ∧
        model.outwardConvergence = model.expansionTerm + model.radialTerm

def bothPastNullConvergencesPositive
    (model : ReducedPrintedLargeSphereConvergenceModel) : Prop :=
  0 < model.inwardConvergence ∧ 0 < model.outwardConvergence

noncomputable def smallPositiveDensitySphere :
    ReducedPrintedLargeSphereConvergenceModel :=
  { expansionTerm := 1
    radialTerm := 2
    inwardConvergence := -1
    outwardConvergence := 3
    friedmannLeft := 3
    density := 3
    margin := 0 }

theorem positive_density_does_not_make_a_small_sphere_past_trapped :
    positiveDensityAndCorrectSphereConvergences smallPositiveDensitySphere ∧
      ¬bothPastNullConvergencesPositive smallPositiveDensitySphere := by
  norm_num [positiveDensityAndCorrectSphereConvergences,
    bothPastNullConvergencesPositive, smallPositiveDensitySphere]

theorem one_positive_past_null_convergence_does_not_make_a_trapped_sphere :
    0 < smallPositiveDensitySphere.outwardConvergence ∧
      ¬bothPastNullConvergencesPositive smallPositiveDensitySphere := by
  norm_num [bothPastNullConvergencesPositive, smallPositiveDensitySphere]

def NonStrictFiniteMarginAt
    (readout : FiniteConvergenceMarginReadout) : Prop :=
  0 < readout.convergenceMargin ∧
    0 ≤ readout.perturbationBound ∧
      readout.perturbationBound ≤ readout.convergenceMargin ∧
        readout.convergenceMargin ≤ readout.referenceInwardConvergence ∧
          readout.convergenceMargin ≤ readout.referenceOutwardConvergence ∧
            |readout.perturbedInwardConvergence -
                readout.referenceInwardConvergence| ≤
              readout.perturbationBound ∧
              |readout.perturbedOutwardConvergence -
                  readout.referenceOutwardConvergence| ≤
                readout.perturbationBound

def BothPerturbedConvergencesPositiveAt
    (readout : FiniteConvergenceMarginReadout) : Prop :=
  0 < readout.perturbedInwardConvergence ∧
    0 < readout.perturbedOutwardConvergence

noncomputable def marginSaturatedPerturbation :
    FiniteConvergenceMarginReadout :=
  { referenceInwardConvergence := 1
    referenceOutwardConvergence := 2
    perturbedInwardConvergence := 0
    perturbedOutwardConvergence := 1
    convergenceMargin := 1
    perturbationBound := 1 }

theorem perturbation_equal_to_the_margin_can_erase_strict_trapping :
    NonStrictFiniteMarginAt marginSaturatedPerturbation ∧
      ¬BothPerturbedConvergencesPositiveAt
        marginSaturatedPerturbation := by
  norm_num [NonStrictFiniteMarginAt, BothPerturbedConvergencesPositiveAt,
    marginSaturatedPerturbation]

theorem nonstrict_perturbation_bound_does_not_supply_source_margin :
    NonStrictFiniteMarginAt marginSaturatedPerturbation ∧
      ¬marginSaturatedPerturbation.SourceMarginAt := by
  norm_num [NonStrictFiniteMarginAt,
    FiniteConvergenceMarginReadout.SourceMarginAt,
    marginSaturatedPerturbation]

def InwardOnlyFiniteMarginAt
    (readout : FiniteConvergenceMarginReadout) : Prop :=
  0 < readout.convergenceMargin ∧
    0 ≤ readout.perturbationBound ∧
      readout.perturbationBound < readout.convergenceMargin ∧
        readout.convergenceMargin ≤ readout.referenceInwardConvergence ∧
          readout.convergenceMargin ≤ readout.referenceOutwardConvergence ∧
            |readout.perturbedInwardConvergence -
                readout.referenceInwardConvergence| ≤
              readout.perturbationBound

noncomputable def uncontrolledOutwardPerturbation :
    FiniteConvergenceMarginReadout :=
  { referenceInwardConvergence := 2
    referenceOutwardConvergence := 2
    perturbedInwardConvergence := 3 / 2
    perturbedOutwardConvergence := 0
    convergenceMargin := 1
    perturbationBound := 1 / 2 }

theorem controlling_one_null_family_does_not_control_the_other :
    InwardOnlyFiniteMarginAt uncontrolledOutwardPerturbation ∧
      ¬BothPerturbedConvergencesPositiveAt
        uncontrolledOutwardPerturbation := by
  norm_num [InwardOnlyFiniteMarginAt,
    BothPerturbedConvergencesPositiveAt,
    uncontrolledOutwardPerturbation]

def PositiveMatterDensityLowerBoundAt
    (readout : MatterFlowGlobalConditionReadout) : Prop :=
  0 < readout.positiveDensityLowerBound ∧
    ∀ sample : Nat,
      readout.positiveDensityLowerBound ≤ readout.matterDensityAt sample

def SelectedMatterFlowBoundAt
    (readout : MatterFlowGlobalConditionReadout) : Prop :=
  ∀ sample : Nat,
    |readout.normalFlowProductAt sample| ≤
      readout.normalFlowProductUpperBound

noncomputable def unboundedMatterFlowTilt :
    MatterFlowGlobalConditionReadout :=
  { MatterFlowGlobalConditionReadout.originalMatterFlowConditionReadout with
      normalFlowProductAt := fun sample => sample }

theorem positive_density_lower_bound_does_not_bound_matter_flow_tilt :
    PositiveMatterDensityLowerBoundAt unboundedMatterFlowTilt ∧
      ¬SelectedMatterFlowBoundAt unboundedMatterFlowTilt := by
  constructor
  · norm_num [PositiveMatterDensityLowerBoundAt, unboundedMatterFlowTilt,
      MatterFlowGlobalConditionReadout.originalMatterFlowConditionReadout]
  · intro bounded
    have impossible := bounded 3
    norm_num [unboundedMatterFlowTilt,
      MatterFlowGlobalConditionReadout.originalMatterFlowConditionReadout]
      at impossible

def MatterSurfaceNoncompactAt
    (readout : MatterFlowGlobalConditionReadout) : Prop :=
  ∀ bound : Nat, ∃ sample : Nat,
    bound < readout.noncompactSurfaceCoordinateAt sample

noncomputable def causalCoverWithCompactMatterSurface :
    MatterFlowGlobalConditionReadout :=
  { MatterFlowGlobalConditionReadout.originalMatterFlowConditionReadout with
      noncompactSurfaceCoordinateAt := fun _ => 0 }

theorem no_closed_timelike_lines_do_not_make_matter_surface_noncompact :
    causalCoverWithCompactMatterSurface.coveringClosedTimelikeLineCount = 0 ∧
      ¬MatterSurfaceNoncompactAt causalCoverWithCompactMatterSurface := by
  constructor
  · rfl
  · intro noncompact
    obtain ⟨sample, impossible⟩ := noncompact 0
    norm_num [causalCoverWithCompactMatterSurface] at impossible

def MatterSurfaceCompleteAt
    (readout : MatterFlowGlobalConditionReadout) : Prop :=
  readout.spacelikeSurfaceMissingCauchyLimitCount = 0

noncomputable def noncompactIncompleteMatterSurface :
    MatterFlowGlobalConditionReadout :=
  { MatterFlowGlobalConditionReadout.originalMatterFlowConditionReadout with
      spacelikeSurfaceMissingCauchyLimitCount := 1 }

theorem noncompact_matter_surface_does_not_imply_cauchy_completeness :
    MatterSurfaceNoncompactAt noncompactIncompleteMatterSurface ∧
      ¬MatterSurfaceCompleteAt noncompactIncompleteMatterSurface := by
  constructor
  · intro bound
    refine ⟨bound + 1, ?_⟩
    simp [noncompactIncompleteMatterSurface,
      MatterFlowGlobalConditionReadout.originalMatterFlowConditionReadout]
  · norm_num [MatterSurfaceCompleteAt, noncompactIncompleteMatterSurface]

structure ReducedCurvatureSingularityReadout where
  pastAffineLength : Real
  pastExtensionObstruction : Real
  curvatureScalarAt : Nat -> Real

def ReducedCurvatureSingularityReadout.PastIncompleteAt
    (readout : ReducedCurvatureSingularityReadout) : Prop :=
  0 < readout.pastAffineLength ∧ 0 < readout.pastExtensionObstruction

def ReducedCurvatureSingularityReadout.CurvatureUnboundedAt
    (readout : ReducedCurvatureSingularityReadout) : Prop :=
  ∀ bound : Nat, ∃ sample : Nat,
    (bound : Real) < |readout.curvatureScalarAt sample|

noncomputable def incompletePastWithBoundedCurvature :
    ReducedCurvatureSingularityReadout where
  pastAffineLength := 1
  pastExtensionObstruction := 1
  curvatureScalarAt := fun _ => 1

theorem past_incompleteness_does_not_establish_curvature_divergence :
    incompletePastWithBoundedCurvature.PastIncompleteAt ∧
      ¬incompletePastWithBoundedCurvature.CurvatureUnboundedAt := by
  constructor
  · norm_num [ReducedCurvatureSingularityReadout.PastIncompleteAt,
      incompletePastWithBoundedCurvature]
  · intro divergent
    obtain ⟨sample, impossible⟩ := divergent 1
    norm_num [incompletePastWithBoundedCurvature] at impossible

theorem hyperbolic_source_formula_does_not_include_closed_positive_curvature :
    RobertsonWalkerMetricFormulaReadout.SourceFormulaAt
        RobertsonWalkerMetricFormulaReadout.originalHyperbolicMetricReadout ∧
      ¬(RobertsonWalkerMetricFormulaReadout.originalHyperbolicMetricReadout.curvatureIndexValue =
          1) := by
  refine
    ⟨RobertsonWalkerMetricFormulaReadout.original_hyperbolic_robertson_walker_metric_is_nonvacuously_realized,
      ?_⟩
  norm_num [RobertsonWalkerMetricFormulaReadout.originalHyperbolicMetricReadout]

end Countermodels

end OpenUniverseFramework

end PhysicsLogic.Papers.HawkingOpenUniverses1965
