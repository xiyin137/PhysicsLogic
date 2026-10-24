import PhysicsLogic.Framework.TrappedSurfaceIncompleteness
import PhysicsLogic.Framework.TrappedSurfaceStability
import PhysicsLogic.Framework.CongruenceFocusing
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Penrose's 1965 Singularity Paper

This module parses Penrose's original argument from nonspherical collapse to a
closed future-trapped surface, finite-affine-parameter focusing under the null
energy condition, compactness of the future causal boundary under temporary
future null completeness, and the contradiction with a noncompact Cauchy
hypersurface.

The field equations, collapse calculation, optical-scalar calculation,
causal-boundary construction, and degree argument remain explicit
proposition-valued hypotheses. The checked conclusion is future null geodesic
incompleteness under the retained assumptions. It is not identified with
curvature divergence, black-hole existence, or cosmic censorship.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Penrose1965

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

structure PenroseTypes where
  Description : Type u
  Spacetime : Type u
  Hypersurface : Type u
  Surface : Type u
  Boundary : Type u
  Congruence : Type u
  Profile : Type u
  Direction : Type u
  Parameter : Type u
  Regime : Type u
  MatterModel : Type u
  EquationSystem : Type u
  CollapseModel : Type u

inductive PenroseIncompletenessTheory where
  | trappedSurfaceCollapseTheory

inductive PenroseIncompletenessWorld where
  | selectedCriticalNonsphericalCollapse

inductive PenroseFocusingTheory where
  | nullOpticalScalarTheory
deriving DecidableEq, Repr

inductive PenroseFocusingWorld where
  | selectedTrappedSurfaceNullCongruence
deriving DecidableEq, Repr

/--
Typed source route for Penrose's trapped-surface optical-scalar focusing
argument under the temporary future-null-completeness hypothesis.
-/
inductive PenroseCongruenceFocusingDerivation where
  | trappedSurfaceOpticalScalarFiniteAffineCaustic

/--
Typed source route for Penrose's controlled nonspherical-collapse stability
argument.
-/
inductive PenroseTrappedSurfaceStabilityDerivation where
  | controlledNonsphericalCollapseConstruction

/-- Typed source for Penrose's original future-null incompleteness proof. -/
inductive PenroseDirectionalNullIncompletenessDerivation where
  | futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction

/-- Source route joining controlled collapse to Penrose's global reductio. -/
inductive PenroseStabilityIncompletenessHandoffDerivation where
  | nonsphericalFutureTrappingOpticalCausticCompactBoundaryDegreeObstruction

/-!
Penrose p. 58: the advanced-coordinate Schwarzschild metric fixes the two
future radial null normals and the round-sphere area variations. This local
reference calculation is separate from nonspherical stability and global
null-geodesic incompleteness.
-/

namespace SchwarzschildReference

set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev RadialVector := Real × Real

def schwarzschildFactor (mass radius : Real) : Real := 1 - 2 * mass / radius

def radialMetric (mass radius : Real) (left right : RadialVector) : Real :=
  schwarzschildFactor mass radius * left.1 * right.1 -
    left.1 * right.2 - left.2 * right.1

abbrev CoordinateVector := RadialVector × (Real × Real)

def coordinateMetric (mass radius angle : Real) (left right : CoordinateVector) : Real :=
  radialMetric mass radius left.1 right.1 -
    radius ^ 2 * (left.2.1 * right.2.1 + Real.sin angle ^ 2 * left.2.2 * right.2.2)

def radialEmbedding (tangent : RadialVector) : CoordinateVector := (tangent, 0)

def angularEmbedding (tangent : Real × Real) : CoordinateVector := (0, tangent)

def outgoing (mass radius : Real) : RadialVector :=
  (1, schwarzschildFactor mass radius / 2)

def ingoing : RadialVector := (0, -1)

def futureAxis (mass radius : Real) : RadialVector := outgoing mass radius + ingoing

def FutureNullAt (mass radius : Real) (tangent : RadialVector) : Prop :=
  tangent ≠ 0 ∧ radialMetric mass radius tangent tangent = 0 ∧
    0 < radialMetric mass radius (futureAxis mass radius) tangent

def sphereArea (radius : Real) : Real := 4 * Real.pi * radius ^ 2

def angularAreaIntegral (radius : Real) : Real :=
  ∫ angle in (0 : Real)..Real.pi,
    ∫ _azimuth in (0 : Real)..(2 * Real.pi), radius ^ 2 * Real.sin angle

def transverseExpansion (radius : Real) (tangent : RadialVector) : Real :=
  deriv (fun parameter : Real => sphereArea (radius + parameter * tangent.2)) 0 /
    sphereArea radius

def rescale (factor : Real) (tangent : RadialVector) : RadialVector :=
  (factor * tangent.1, factor * tangent.2)

def FutureTrappedReferenceAt (mass radius : Real) : Prop :=
  0 < radius ∧ FutureNullAt mass radius (outgoing mass radius) ∧
    FutureNullAt mass radius ingoing ∧
      transverseExpansion radius (outgoing mass radius) < 0 ∧
        transverseExpansion radius ingoing < 0

theorem the_radial_metric_is_symmetric (mass radius : Real) (left right : RadialVector) :
    radialMetric mass radius left right = radialMetric mass radius right left := by
  unfold radialMetric
  ring

theorem the_radial_form_is_the_restriction_of_the_printed_metric
    (mass radius angle : Real) (left right : RadialVector) :
    coordinateMetric mass radius angle (radialEmbedding left) (radialEmbedding right) =
      radialMetric mass radius left right := by
  simp [coordinateMetric, radialEmbedding]

theorem the_radial_normals_are_orthogonal_to_every_angular_tangent
    (mass radius angle : Real) (radial angular : Real × Real) :
    coordinateMetric mass radius angle (radialEmbedding radial) (angularEmbedding angular) = 0 := by
  simp [coordinateMetric, radialMetric, radialEmbedding, angularEmbedding]

theorem the_round_angular_metric_is_spacelike_on_a_regular_chart
    (mass radius angle : Real) (positive : 0 < radius) (regular : Real.sin angle ≠ 0)
    (angular : Real × Real) (nonzero : angular ≠ 0) :
    coordinateMetric mass radius angle (angularEmbedding angular) (angularEmbedding angular) < 0 := by
  have transverse : 0 < angular.1 ^ 2 + Real.sin angle ^ 2 * angular.2 ^ 2 := by
    by_cases first : angular.1 = 0
    · have second : angular.2 ≠ 0 := by
        intro zero
        exact nonzero (Prod.ext first zero)
      simpa [first] using mul_pos (sq_pos_of_ne_zero regular) (sq_pos_of_ne_zero second)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero first)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have negative := neg_neg_of_pos (mul_pos (sq_pos_of_pos positive) transverse)
  convert negative using 1
  dsimp [coordinateMetric, radialMetric, angularEmbedding]
  ring

theorem the_round_area_is_the_actual_angular_integral (radius : Real) :
    angularAreaIntegral radius = sphereArea radius := by
  simp only [angularAreaIntegral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have integrand : (fun angle : Real => 2 * Real.pi * (radius ^ 2 * Real.sin angle)) =
      (fun angle : Real => (2 * Real.pi * radius ^ 2) * Real.sin angle) := by
    funext angle
    ring
  rw [integrand, intervalIntegral.integral_const_mul, integral_sin]
  norm_num [sphereArea]
  ring

theorem the_two_printed_null_directions_have_positive_cross_normalization (mass radius : Real) :
    radialMetric mass radius (outgoing mass radius) (outgoing mass radius) = 0 ∧
      radialMetric mass radius ingoing ingoing = 0 ∧
        radialMetric mass radius (outgoing mass radius) ingoing = 1 := by
  dsimp [radialMetric, outgoing, ingoing]
  constructor
  · ring
  constructor <;> ring

theorem the_common_time_axis_is_timelike_and_both_normals_are_future (mass radius : Real) :
    radialMetric mass radius (futureAxis mass radius) (futureAxis mass radius) = 2 ∧
      FutureNullAt mass radius (outgoing mass radius) ∧ FutureNullAt mass radius ingoing := by
  have pair := the_two_printed_null_directions_have_positive_cross_normalization mass radius
  refine ⟨?_, ⟨?_, pair.1, ?_⟩, ⟨?_, pair.2.1, ?_⟩⟩
  · dsimp [radialMetric, futureAxis, outgoing, ingoing]
    ring
  · intro zero
    have impossible := congrArg Prod.fst zero
    norm_num [outgoing] at impossible
  · dsimp [radialMetric, futureAxis, outgoing, ingoing]
    ring_nf
    norm_num
  · intro zero
    have impossible := congrArg Prod.snd zero
    norm_num [ingoing] at impossible
  · norm_num [radialMetric, futureAxis, outgoing, ingoing]

theorem positive_radius_gives_positive_round_area (radius : Real) (positive : 0 < radius) :
    0 < sphereArea radius := by
  unfold sphereArea
  positivity

theorem the_actual_round_area_variation (radius : Real) (tangent : RadialVector) :
    HasDerivAt (fun parameter : Real => sphereArea (radius + parameter * tangent.2))
      (8 * Real.pi * radius * tangent.2) 0 := by
  convert (((hasDerivAt_id (0 : Real)).mul_const tangent.2).const_add radius).pow 2
    |>.const_mul (4 * Real.pi) using 1
  dsimp [sphereArea]
  ring

theorem the_relative_area_variation_computes_the_expansion
    (radius : Real) (positive : 0 < radius) (tangent : RadialVector) :
    transverseExpansion radius tangent = 2 * tangent.2 / radius := by
  rw [transverseExpansion, (the_actual_round_area_variation radius tangent).deriv]
  unfold sphereArea
  field_simp [positive.ne', Real.pi_ne_zero]
  ring

theorem both_expansions_follow_from_the_same_metric_and_area
    (mass radius : Real) (positive : 0 < radius) :
    transverseExpansion radius (outgoing mass radius) = schwarzschildFactor mass radius / radius ∧
      transverseExpansion radius ingoing = -2 / radius := by
  rw [the_relative_area_variation_computes_the_expansion radius positive,
    the_relative_area_variation_computes_the_expansion radius positive]
  dsimp [outgoing, ingoing]
  constructor <;> ring

theorem rescaling_the_normal_rescales_the_actual_area_expansion
    (radius factor : Real) (positive : 0 < radius) (tangent : RadialVector) :
    transverseExpansion radius (rescale factor tangent) =
      factor * transverseExpansion radius tangent := by
  rw [the_relative_area_variation_computes_the_expansion radius positive,
    the_relative_area_variation_computes_the_expansion radius positive]
  dsimp [rescale]
  ring

theorem positive_normal_rescaling_preserves_strict_contraction
    (radius factor : Real) (radiusPositive : 0 < radius) (factorPositive : 0 < factor)
    (tangent : RadialVector) :
    transverseExpansion radius (rescale factor tangent) < 0 ↔
      transverseExpansion radius tangent < 0 := by
  rw [rescaling_the_normal_rescales_the_actual_area_expansion radius factor radiusPositive]
  constructor
  · intro scaled
    by_contra notNegative
    have nonnegative := mul_nonneg factorPositive.le (le_of_not_gt notNegative)
    linarith
  · exact mul_neg_of_pos_of_neg factorPositive

theorem both_future_normals_contract_exactly_inside_the_reference_radius
    (mass radius : Real) (positive : 0 < radius) :
    FutureTrappedReferenceAt mass radius ↔ radius < 2 * mass := by
  have normals := (the_common_time_axis_is_timelike_and_both_normals_are_future mass radius).2
  have expansions := both_expansions_follow_from_the_same_metric_and_area mass radius positive
  have factor : schwarzschildFactor mass radius < 0 ↔ radius < 2 * mass := by
    unfold schwarzschildFactor
    rw [sub_neg, lt_div_iff₀ positive, one_mul]
  constructor
  · intro trapped
    apply factor.mp
    have divided : schwarzschildFactor mass radius / radius < 0 := expansions.1 ▸ trapped.2.2.2.1
    simpa using (div_lt_iff₀ positive).mp divided
  · intro inside
    refine ⟨positive, normals.1, normals.2, ?_, ?_⟩
    · rw [expansions.1]
      exact div_neg_of_neg_of_pos (factor.mpr inside) positive
    · rw [expansions.2]
      exact div_neg_of_neg_of_pos (by norm_num) positive

theorem an_exterior_round_sphere_has_only_one_contracting_future_family :
    FutureNullAt 1 3 (outgoing 1 3) ∧ FutureNullAt 1 3 ingoing ∧
      transverseExpansion 3 ingoing < 0 ∧
        0 < transverseExpansion 3 (outgoing 1 3) ∧ ¬FutureTrappedReferenceAt 1 3 := by
  have normals := (the_common_time_axis_is_timelike_and_both_normals_are_future 1 3).2
  have expansions := both_expansions_follow_from_the_same_metric_and_area 1 3 (by norm_num)
  refine ⟨normals.1, normals.2, ?_, ?_, ?_⟩
  · norm_num [expansions.2]
  · norm_num [expansions.1, schwarzschildFactor]
  · rw [both_future_normals_contract_exactly_inside_the_reference_radius 1 3 (by norm_num)]
    norm_num

theorem the_reference_horizon_is_marginal_not_strictly_future_trapped :
    FutureNullAt 1 2 (outgoing 1 2) ∧ FutureNullAt 1 2 ingoing ∧
      transverseExpansion 2 (outgoing 1 2) = 0 ∧
        transverseExpansion 2 ingoing = -1 ∧ ¬FutureTrappedReferenceAt 1 2 := by
  have normals := (the_common_time_axis_is_timelike_and_both_normals_are_future 1 2).2
  have expansions := both_expansions_follow_from_the_same_metric_and_area 1 2 (by norm_num)
  refine ⟨normals.1, normals.2, ?_, ?_, ?_⟩
  · norm_num [expansions.1, schwarzschildFactor]
  · norm_num [expansions.2]
  · rw [both_future_normals_contract_exactly_inside_the_reference_radius 1 2 (by norm_num)]
    norm_num

theorem an_actual_interior_round_reference_is_strictly_future_trapped :
    FutureTrappedReferenceAt 2 3 := by
  rw [both_future_normals_contract_exactly_inside_the_reference_radius 2 3 (by norm_num)]
  norm_num

theorem reversing_an_exterior_normal_fakes_contraction_but_reverses_its_time_orientation :
    radialMetric 1 3 (rescale (-1) (outgoing 1 3)) (rescale (-1) (outgoing 1 3)) = 0 ∧
      transverseExpansion 3 (rescale (-1) (outgoing 1 3)) < 0 ∧
        transverseExpansion 3 ingoing < 0 ∧
          radialMetric 1 3 (futureAxis 1 3) (rescale (-1) (outgoing 1 3)) = -1 ∧
            ¬FutureNullAt 1 3 (rescale (-1) (outgoing 1 3)) := by
  have orientation : radialMetric 1 3 (futureAxis 1 3) (rescale (-1) (outgoing 1 3)) = -1 := by
    norm_num [radialMetric, futureAxis, rescale, outgoing, ingoing, schwarzschildFactor]
  refine ⟨?_, ?_, ?_, orientation, ?_⟩
  · norm_num [radialMetric, rescale, outgoing, schwarzschildFactor]
  · rw [the_relative_area_variation_computes_the_expansion 3 (by norm_num)]
    norm_num [rescale, outgoing, schwarzschildFactor]
  · exact an_exterior_round_sphere_has_only_one_contracting_future_family.2.2.1
  · intro future
    have impossible := future.2.2
    rw [orientation] at impossible
    norm_num at impossible

end

end SchwarzschildReference

/-!
The general surface uses a compact differentiable two-dimensional parameter
manifold, Lorentzian normal frames, and both initial area derivatives at
every point. Its realization as a selected embedded spacelike surface and
geodesic family remains an explicit interpretation, not a consequence of
readout data alone.
-/

namespace SurfaceGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Manifold

abbrev SurfaceCoordinate := PhysicsLogic.Framework.NullSurfaceGeometry.SurfaceCoordinate
abbrev NormalCoordinate := PhysicsLogic.Framework.NullSurfaceGeometry.NormalCoordinate
abbrev RoundPoint := PhysicsLogic.Framework.NullSurfaceGeometry.RoundPoint

def nullFrameMetric (left right : NormalCoordinate) : Real :=
  left 0 * right 1 + left 1 * right 0 - left 2 * right 2 - left 3 * right 3

abbrev NullSurfaceReadout := PhysicsLogic.Framework.NullSurfaceGeometry.NullSurfaceReadout

namespace NullSurfaceReadout

def metricAt (data : NullSurfaceReadout) (point : data.Point)
    (left right : NormalCoordinate) : Real :=
  nullFrameMetric (data.frameAt point left) (data.frameAt point right)

def ClosedSurfaceDomainAt (data : NullSurfaceReadout) : Prop :=
  letI := data.topology
  letI := data.charts
  Nonempty data.Point ∧ CompactSpace data.Point ∧ T2Space data.Point ∧
    IsManifold (𝓡 2) 1 data.Point

def initialAreaAt (data : NullSurfaceReadout) (point : data.Point) : Real :=
  data.areaNearAt point 0

def areaAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) (parameter : Real) : Real :=
  data.areaNearAt point (data.normalFlowAt point family parameter)

def InitialNormalAreaAt (data : NullSurfaceReadout) (point : data.Point) : Prop :=
  0 < data.initialAreaAt point ∧
    DifferentiableAt Real (data.areaNearAt point) 0 ∧
      ∀ family,
        data.normalFlowAt point family data.initialParameter = 0 ∧
          HasDerivAt (data.normalFlowAt point family) (data.normalAt point family) data.initialParameter

def RegularFutureGeometryAt (data : NullSurfaceReadout) : Prop :=
  data.ClosedSurfaceDomainAt ∧
    ∀ point,
      0 < data.metricAt point (data.futureTimeAt point) (data.futureTimeAt point) ∧
      (∀ first second : Real, (first, second) ≠ (0, 0) ->
        data.metricAt point
          (first • data.tangentAt point 0 + second • data.tangentAt point 1)
          (first • data.tangentAt point 0 + second • data.tangentAt point 1) < 0) ∧
      0 < data.metricAt point (data.normalAt point false) (data.normalAt point true) ∧
      (∀ family,
        data.metricAt point (data.normalAt point family) (data.normalAt point family) = 0 ∧
        0 < data.metricAt point (data.futureTimeAt point) (data.normalAt point family) ∧
          ∀ tangent, data.metricAt point (data.normalAt point family) (data.tangentAt point tangent) = 0) ∧
      data.InitialNormalAreaAt point

def expansionAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) : Real :=
  deriv (data.areaAt point family) data.initialParameter / data.initialAreaAt point

def convergenceAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) : Real :=
  -data.expansionAt point family / 2

def BothFutureFamiliesContractAt (data : NullSurfaceReadout) : Prop :=
  ∀ point family, data.expansionAt point family < 0

def SourceGeometryAt (data : NullSurfaceReadout) : Prop :=
  data.RegularFutureGeometryAt ∧ data.BothFutureFamiliesContractAt

theorem actual_trapping_has_a_nonempty_compact_two_surface
    (data : NullSurfaceReadout) (source : data.SourceGeometryAt) : data.ClosedSurfaceDomainAt :=
  source.1.1

theorem actual_trapping_has_both_future_null_normals_at_every_point
    (data : NullSurfaceReadout) (source : data.SourceGeometryAt) (point : data.Point) :
    0 < data.metricAt point (data.normalAt point false) (data.normalAt point true) ∧
      ∀ family,
        data.metricAt point (data.normalAt point family) (data.normalAt point family) = 0 ∧
          0 < data.metricAt point (data.futureTimeAt point) (data.normalAt point family) ∧
            data.expansionAt point family < 0 :=
  ⟨(source.1.2 point).2.2.1, fun family =>
    ⟨((source.1.2 point).2.2.2.1 family).1,
      ((source.1.2 point).2.2.2.1 family).2.1, source.2 point family⟩⟩

theorem actual_trapping_gives_positive_computed_convergence
    (data : NullSurfaceReadout) (source : data.SourceGeometryAt)
    (point : data.Point) (family : Bool) : 0 < data.convergenceAt point family := by
  unfold convergenceAt
  exact div_pos (neg_pos.mpr (source.2 point family)) (by norm_num)

theorem each_normal_curve_starts_at_the_same_surface_element
    (data : NullSurfaceReadout) (regular : data.RegularFutureGeometryAt)
    (point : data.Point) (family : Bool) :
    data.areaAt point family data.initialParameter = data.initialAreaAt point := by
  unfold areaAt initialAreaAt
  rw [((regular.2 point).2.2.2.2.2.2 family).1]

theorem the_area_profile_derivative_uses_the_actual_null_normal
    (data : NullSurfaceReadout) (regular : data.RegularFutureGeometryAt)
    (point : data.Point) (family : Bool) :
    HasDerivAt (data.areaAt point family)
      ((fderiv Real (data.areaNearAt point) 0) (data.normalAt point family))
      data.initialParameter :=
  PhysicsLogic.Framework.NullSurfaceGeometry.NullSurfaceReadout.the_area_profile_derivative_uses_its_actual_normal
    data .future regular point family

theorem the_expansion_is_the_directional_area_derivative_along_the_same_normal
    (data : NullSurfaceReadout) (regular : data.RegularFutureGeometryAt)
    (point : data.Point) (family : Bool) :
    data.expansionAt point family =
      (fderiv Real (data.areaNearAt point) 0) (data.normalAt point family) /
        data.initialAreaAt point := by
  rw [expansionAt, (the_area_profile_derivative_uses_the_actual_null_normal data regular point family).deriv]

theorem the_two_families_share_the_actual_initial_area
    (data : NullSurfaceReadout) (regular : data.RegularFutureGeometryAt) (point : data.Point) :
    data.areaAt point false data.initialParameter = data.areaAt point true data.initialParameter ∧
      0 < data.areaAt point false data.initialParameter := by
  have first := data.each_normal_curve_starts_at_the_same_surface_element regular point false
  have second := data.each_normal_curve_starts_at_the_same_surface_element regular point true
  exact ⟨first.trans second.symm, first.symm ▸ (regular.2 point).2.2.2.2.1⟩

theorem the_initial_area_derivative_is_negative_for_both_families
    (data : NullSurfaceReadout) (source : data.SourceGeometryAt)
    (point : data.Point) (family : Bool) :
    deriv (data.areaAt point family) data.initialParameter < 0 := by
  have positive := (source.1.2 point).2.2.2.2.1
  have expansion := source.2 point family
  change deriv (data.areaAt point family) data.initialParameter / data.initialAreaAt point < 0 at expansion
  simpa using (div_lt_iff₀ positive).mp expansion

theorem computed_convergence_is_the_actual_initial_square_root_area_transport
    (data : NullSurfaceReadout) (regular : data.RegularFutureGeometryAt)
    (point : data.Point) (family : Bool) :
    HasDerivAt (fun parameter => Real.sqrt (data.areaAt point family parameter))
      (-(Real.sqrt (data.initialAreaAt point) * data.convergenceAt point family))
      data.initialParameter := by
  have positive := (regular.2 point).2.2.2.2.1
  have initial := data.each_normal_curve_starts_at_the_same_surface_element regular point family
  have differentiable := (data.the_area_profile_derivative_uses_the_actual_null_normal regular point family).differentiableAt
  have derivative := differentiable.hasDerivAt.sqrt (show data.areaAt point family data.initialParameter ≠ 0 from by
    rw [initial]
    exact positive.ne')
  rw [initial] at derivative
  convert derivative using 1
  have rootPositive := Real.sqrt_pos.mpr positive
  have square := Real.sq_sqrt positive.le
  unfold convergenceAt expansionAt
  field_simp [positive.ne', rootPositive.ne']
  rw [square]
  ring

/-- Area expansion along the opposite actual normal, not a second assigned sign. -/
def pastExpansionAt (data : NullSurfaceReadout) (point : data.Point) (family : Bool) : Real :=
  (fderiv Real (data.areaNearAt point) 0) (-data.normalAt point family) / data.initialAreaAt point

def BothPastFamiliesContractAt (data : NullSurfaceReadout) : Prop :=
  ∀ point family, data.pastExpansionAt point family < 0

theorem reversing_the_actual_normal_reverses_its_directional_expansion
    (data : NullSurfaceReadout) (regular : data.RegularFutureGeometryAt)
    (point : data.Point) (family : Bool) :
    data.pastExpansionAt point family = -data.expansionAt point family := by
  rw [data.the_expansion_is_the_directional_area_derivative_along_the_same_normal regular point family]
  simp [pastExpansionAt, neg_div]

theorem actual_future_trapping_excludes_past_trapping
    (data : NullSurfaceReadout) (source : data.SourceGeometryAt) :
    ¬data.BothPastFamiliesContractAt := by
  obtain ⟨point⟩ := source.1.1.1
  intro past
  have future := source.2 point false
  have opposite := past point false
  rw [data.reversing_the_actual_normal_reverses_its_directional_expansion source.1 point false] at opposite
  linarith

/-- Transverse continuity across the actual compact surface, in each null family. -/
def ContinuousInitialConvergenceAt (data : NullSurfaceReadout) : Prop :=
  letI := data.topology
  ∀ family : Bool, Continuous (fun point => data.convergenceAt point family)

/-- One positive bound for both normal families at every surface point. -/
def UniformInitialConvergenceMarginAt (data : NullSurfaceReadout) : Prop :=
  ∃ margin : Real, 0 < margin ∧ ∀ point family, margin ≤ data.convergenceAt point family

theorem compactness_and_continuous_trapping_supply_a_uniform_positive_margin
    (data : NullSurfaceReadout) (trapped : data.SourceGeometryAt)
    (continuous : ContinuousInitialConvergenceAt data) :
    UniformInitialConvergenceMarginAt data :=
  PhysicsLogic.Framework.NullSurfaceGeometry.NullSurfaceReadout.compact_continuous_trapping_has_a_uniform_convergence_margin
    data .future trapped continuous

end NullSurfaceReadout

/-- A local double-null deformation of a round parameter sphere. The area
field is a density relative to normalized reference-sphere area, not the
total deformed area when the radial rates depend on the surface point. -/
def roundReadout (radius : Real) (radialRate : RoundPoint -> Bool -> Real) : NullSurfaceReadout where
  Point := RoundPoint
  topology := inferInstance
  charts := inferInstance
  frameAt := fun _ => LinearEquiv.refl Real NormalCoordinate
  futureTimeAt := fun _ => ![1, 1, 0, 0]
  tangentAt := fun _ index => if index = 0 then ![0, 0, 1, 0] else ![0, 0, 0, 1]
  normalAt := fun _ family => if family then ![0, 1, 0, 0] else ![1, 0, 0, 0]
  initialParameter := 0
  areaNearAt := fun point displacement =>
    4 * Real.pi * (radius + radialRate point false * displacement 0 +
      radialRate point true * displacement 1) ^ 2
  normalFlowAt := fun _ family parameter =>
    parameter • (if family then ![0, 1, 0, 0] else ![1, 0, 0, 0])

theorem the_round_parameter_surface_is_genuinely_compact_and_two_dimensional
    (radius : Real) (rate : RoundPoint -> Bool -> Real) :
    (roundReadout radius rate).ClosedSurfaceDomainAt := by
  change Nonempty RoundPoint ∧ CompactSpace RoundPoint ∧ T2Space RoundPoint ∧
    IsManifold (𝓡 2) 1 RoundPoint
  refine ⟨?_, inferInstance, inferInstance, inferInstance⟩
  exact (NormedSpace.sphere_nonempty.mpr (show (0 : Real) ≤ 1 by norm_num)).coe_sort

theorem the_round_readout_has_actual_regular_future_null_geometry
    (radius : Real) (positive : 0 < radius) (rate : RoundPoint -> Bool -> Real) :
    (roundReadout radius rate).RegularFutureGeometryAt := by
  refine ⟨the_round_parameter_surface_is_genuinely_compact_and_two_dimensional radius rate, ?_⟩
  dsimp only [NullSurfaceReadout.metricAt, roundReadout, LinearEquiv.refl_apply]
  intro point
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro first second nonzero
    have sumPositive : 0 < first ^ 2 + second ^ 2 := by
      by_cases h : first = 0
      · have secondNonzero : second ≠ 0 := by
          intro zero
          exact nonzero (by simp [h, zero])
        simpa [h] using sq_pos_of_ne_zero secondNonzero
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg second)
    norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
    nlinarith
  · norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro family
    refine ⟨?_, ?_, ?_⟩
    · cases family <;> norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
    · cases family <;> norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
    · intro tangent
      fin_cases tangent <;> cases family <;>
        norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
  · dsimp only [NullSurfaceReadout.InitialNormalAreaAt, NullSurfaceReadout.initialAreaAt, roundReadout]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.zero_apply, mul_zero, add_zero]
      positivity
    · fun_prop
    · intro family
      refine ⟨by simp, ?_⟩
      simpa using (hasDerivAt_id (0 : Real)).smul_const
        (if family then (![0, 1, 0, 0] : NormalCoordinate) else ![1, 0, 0, 0])

theorem the_round_area_profile_is_a_pullback_along_its_actual_normal_curve
    (radius : Real) (rate : RoundPoint -> Bool -> Real) (point : RoundPoint) (family : Bool) :
    (roundReadout radius rate).areaAt point family =
      fun parameter => 4 * Real.pi * (radius + parameter * rate point family) ^ 2 := by
  funext parameter
  cases family <;> simp [NullSurfaceReadout.areaAt, roundReadout] <;> ring

theorem the_round_initial_area_is_computed_from_the_same_local_area_field
    (radius : Real) (rate : RoundPoint -> Bool -> Real) (point : RoundPoint) :
    (roundReadout radius rate).initialAreaAt point = 4 * Real.pi * radius ^ 2 := by
  simp [NullSurfaceReadout.initialAreaAt, roundReadout]

theorem the_round_readout_expansion_is_computed_from_its_area
    (radius : Real) (positive : 0 < radius) (rate : RoundPoint -> Bool -> Real)
    (point : RoundPoint) (family : Bool) :
    (roundReadout radius rate).expansionAt point family = 2 * rate point family / radius := by
  have derivative : HasDerivAt (fun parameter : Real => 4 * Real.pi * (radius + parameter * rate point family) ^ 2)
      (8 * Real.pi * radius * rate point family) 0 := by
    convert (((hasDerivAt_id (0 : Real)).mul_const (rate point family)).const_add radius).pow 2
      |>.const_mul (4 * Real.pi) using 1
    dsimp
    ring
  rw [NullSurfaceReadout.expansionAt,
    the_round_area_profile_is_a_pullback_along_its_actual_normal_curve,
    the_round_initial_area_is_computed_from_the_same_local_area_field]
  change deriv (fun parameter : Real => 4 * Real.pi * (radius + parameter * rate point family) ^ 2) 0 /
    (4 * Real.pi * radius ^ 2) = _
  rw [derivative.deriv]
  field_simp [positive.ne', Real.pi_ne_zero]
  ring

end

namespace UniformConvergenceControls

noncomputable section

open Filter Set
open scoped Topology
open NullSurfaceReadout

def positiveHeight (point : RoundPoint) : Real :=
  let first := (point : EuclideanSpace Real (Fin 3)) 0
  if first = 1 then 1 else (1 - first) ^ 2

theorem the_height_is_positive_at_every_point (point : RoundPoint) : 0 < positiveHeight point := by
  dsimp [positiveHeight]
  split_ifs with same
  · norm_num
  · exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm same))

def areaRate (point : RoundPoint) (_family : Bool) : Real := -positiveHeight point

def pointwiseGeometry : NullSurfaceReadout := roundReadout 1 areaRate

theorem the_computed_convergence_is_the_positive_height (point : RoundPoint) (family : Bool) :
    pointwiseGeometry.convergenceAt point family = positiveHeight point := by
  change -(roundReadout 1 areaRate).expansionAt point family / 2 = _
  rw [the_round_readout_expansion_is_computed_from_its_area 1 (by norm_num)]
  simp [areaRate]

theorem the_whole_compact_surface_is_pointwise_future_trapped : pointwiseGeometry.SourceGeometryAt := by
  refine ⟨the_round_readout_has_actual_regular_future_null_geometry 1 (by norm_num) areaRate, ?_⟩
  intro point family
  change (roundReadout 1 areaRate).expansionAt point family < 0
  rw [the_round_readout_expansion_is_computed_from_its_area 1 (by norm_num)]
  have positive := the_height_is_positive_at_every_point point
  dsimp [areaRate]
  linarith

def rationalSpherePoint (parameter : Real) : RoundPoint := by
  let vector : EuclideanSpace Real (Fin 3) := WithLp.toLp 2
    ![(1 - parameter ^ 2) / (1 + parameter ^ 2), 2 * parameter / (1 + parameter ^ 2), 0]
  refine ⟨vector, ?_⟩
  have denominatorPositive : 0 < 1 + parameter ^ 2 := by positivity
  have squared : ‖vector‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [vector, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  change dist vector 0 = 1
  rw [dist_zero_right]
  nlinarith [norm_nonneg vector]

theorem the_rational_sphere_path_computes_the_small_height
    (parameter : Real) (nonzero : parameter ≠ 0) :
    positiveHeight (rationalSpherePoint parameter) =
      (2 * parameter ^ 2 / (1 + parameter ^ 2)) ^ 2 := by
  have denominatorPositive : 0 < 1 + parameter ^ 2 := by positivity
  have notNorth : (1 - parameter ^ 2) / (1 + parameter ^ 2) ≠ 1 := by
    intro equality
    have multiplied := (div_eq_iff denominatorPositive.ne').mp equality
    nlinarith [sq_pos_of_ne_zero nonzero]
  change (if (1 - parameter ^ 2) / (1 + parameter ^ 2) = 1 then 1
    else (1 - (1 - parameter ^ 2) / (1 + parameter ^ 2)) ^ 2) = _
  rw [if_neg notNorth]
  field_simp
  ring

theorem the_sphere_has_points_with_arbitrarily_small_positive_convergence
    (margin : Real) (positive : 0 < margin) :
    ∃ point : RoundPoint, 0 < positiveHeight point ∧ positiveHeight point < margin := by
  have continuous : Continuous (fun parameter : Real =>
      (2 * parameter ^ 2 / (1 + parameter ^ 2)) ^ 2) := by
    fun_prop (disch := intro parameter; positivity)
  have limit : Tendsto (fun parameter : Real => (2 * parameter ^ 2 / (1 + parameter ^ 2)) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have atZero : ContinuousAt (fun parameter : Real =>
        (2 * parameter ^ 2 / (1 + parameter ^ 2)) ^ 2) 0 := continuous.continuousAt
    simpa using atZero.tendsto.mono_left
      (show nhdsWithin (0 : Real) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have small := limit.eventually (eventually_lt_nhds positive)
  have above : ∀ᶠ parameter : Real in nhdsWithin 0 (Ioi 0), 0 < parameter := self_mem_nhdsWithin
  obtain ⟨parameter, below, parameterPositive⟩ := (small.and above).exists
  refine ⟨rationalSpherePoint parameter, the_height_is_positive_at_every_point _, ?_⟩
  rw [the_rational_sphere_path_computes_the_small_height parameter parameterPositive.ne']
  exact below

theorem pointwise_trapping_on_a_compact_surface_does_not_supply_a_uniform_margin :
    pointwiseGeometry.SourceGeometryAt ∧ ¬UniformInitialConvergenceMarginAt pointwiseGeometry := by
  refine ⟨the_whole_compact_surface_is_pointwise_future_trapped, ?_⟩
  rintro ⟨margin, positive, lower⟩
  obtain ⟨point, _pointPositive, small⟩ :=
    the_sphere_has_points_with_arbitrarily_small_positive_convergence margin positive
  have bounded := lower point false
  rw [the_computed_convergence_is_the_positive_height] at bounded
  exact (not_le_of_gt small) bounded

theorem the_counterexample_is_not_continuous_across_the_surface :
    ¬ContinuousInitialConvergenceAt pointwiseGeometry := by
  intro continuous
  exact pointwise_trapping_on_a_compact_surface_does_not_supply_a_uniform_margin.2
    (compactness_and_continuous_trapping_supply_a_uniform_positive_margin _
      the_whole_compact_surface_is_pointwise_future_trapped continuous)

theorem pointwise_inverse_convergence_bounds_need_not_be_uniform :
    (∀ point : RoundPoint, 0 < 1 / pointwiseGeometry.convergenceAt point false) ∧
      ∀ bound : Real, 0 < bound -> ∃ point : RoundPoint,
        bound < 1 / pointwiseGeometry.convergenceAt point false := by
  constructor
  · intro point
    rw [the_computed_convergence_is_the_positive_height]
    exact div_pos (by norm_num) (the_height_is_positive_at_every_point point)
  · intro bound positive
    obtain ⟨point, heightPositive, small⟩ :=
      the_sphere_has_points_with_arbitrarily_small_positive_convergence (1 / bound)
        (div_pos (by norm_num) positive)
    refine ⟨point, ?_⟩
    rw [the_computed_convergence_is_the_positive_height]
    apply (lt_div_iff₀ heightPositive).mpr
    simpa only [mul_comm] using (lt_div_iff₀ positive).mp small

end

end UniformConvergenceControls

namespace FamilyProfileControls

noncomputable section

open Filter Set
open scoped Topology

def referenceGeometry : NullSurfaceReadout := roundReadout 1 (fun _ _ => -1)

/-- This continuation agrees with a contracting linear scale near the
initial surface, but stays strictly positive after the halfway point. -/
def positiveTailRoot (parameter : Real) : Real :=
  if parameter ≤ 1 / 2 then 1 - parameter
  else (1 / 2) * Real.exp (-2 * (parameter - 1 / 2))

def areaProfile (family : Bool) (parameter : Real) : Real :=
  4 * Real.pi * (if family then positiveTailRoot parameter else 1 - parameter) ^ 2

def AllInitialAreaCurvesMatchAt : Prop :=
  ∀ (point : RoundPoint) (family : Bool),
    Filter.EventuallyEq (nhds (0 : Real)) (referenceGeometry.areaAt point family) (areaProfile family)

def EveryNormalProfileHasAFutureZeroAt : Prop :=
  ∀ family : Bool, ∃ parameter : Real, 0 < parameter ∧ areaProfile family parameter = 0

def SelectedFocusingWithAllInitialMatchesAt : Prop :=
  referenceGeometry.SourceGeometryAt ∧ referenceGeometry.ContinuousInitialConvergenceAt ∧
    AllInitialAreaCurvesMatchAt ∧ (∀ family, Continuous (areaProfile family)) ∧
      ∃ parameter : Real, 0 < parameter ∧ areaProfile false parameter = 0

theorem the_reference_has_two_future_contracting_normals_at_every_point :
    referenceGeometry.SourceGeometryAt := by
  refine ⟨the_round_readout_has_actual_regular_future_null_geometry 1 (by norm_num) _, ?_⟩
  intro point family
  change (roundReadout 1 (fun _ _ => -1)).expansionAt point family < 0
  rw [the_round_readout_expansion_is_computed_from_its_area 1 (by norm_num)]
  norm_num

theorem the_reference_convergence_is_continuous_across_the_surface :
    referenceGeometry.ContinuousInitialConvergenceAt := by
  intro family
  change Continuous (fun point : RoundPoint => referenceGeometry.convergenceAt point family)
  have constant : (fun point : RoundPoint => referenceGeometry.convergenceAt point family) = fun _ => 1 := by
    funext point
    change -(roundReadout 1 (fun _ _ => -1)).expansionAt point family / 2 = 1
    rw [the_round_readout_expansion_is_computed_from_its_area 1 (by norm_num)]
    norm_num
  rw [constant]
  exact continuous_const

theorem the_positive_tail_root_is_continuous : Continuous positiveTailRoot := by
  have first : Continuous (fun parameter : Real => 1 - parameter) := by fun_prop
  have second : Continuous (fun parameter : Real => (1 / 2) * Real.exp (-2 * (parameter - 1 / 2))) := by
    fun_prop
  apply first.if_le second continuous_id continuous_const
  intro parameter equality
  change parameter = (1 / 2 : Real) at equality
  rw [equality]
  norm_num

theorem both_actual_area_profiles_are_continuous (family : Bool) : Continuous (areaProfile family) := by
  cases family
  · change Continuous (fun parameter : Real => 4 * Real.pi * (1 - parameter) ^ 2)
    fun_prop
  · change Continuous (fun parameter : Real => 4 * Real.pi * positiveTailRoot parameter ^ 2)
    exact continuous_const.mul (the_positive_tail_root_is_continuous.pow 2)

theorem both_profiles_agree_locally_with_their_actual_normal_area_curves : AllInitialAreaCurvesMatchAt := by
  intro point family
  have near : ∀ᶠ parameter : Real in nhds 0, parameter < 1 / 2 :=
    eventually_lt_nhds (by norm_num)
  filter_upwards [near] with parameter small
  rw [show referenceGeometry.areaAt point family =
    (roundReadout 1 (fun _ _ => -1)).areaAt point family from rfl,
    the_round_area_profile_is_a_pullback_along_its_actual_normal_curve]
  cases family
  · simp only [areaProfile, Bool.false_eq_true, ite_false]
    ring
  · change 4 * Real.pi * (1 + parameter * (-1)) ^ 2 =
      4 * Real.pi * positiveTailRoot parameter ^ 2
    rw [positiveTailRoot, if_pos small.le]
    ring

theorem the_other_normal_area_stays_strictly_positive (parameter : Real) : 0 < areaProfile true parameter := by
  have rootPositive : 0 < positiveTailRoot parameter := by
    unfold positiveTailRoot
    split_ifs with before
    · linarith
    · positivity
  simp only [areaProfile, ite_true]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos rootPositive)

theorem one_focusing_profile_with_all_initial_matches_does_not_focus_the_other_family :
    SelectedFocusingWithAllInitialMatchesAt ∧ ¬EveryNormalProfileHasAFutureZeroAt := by
  refine ⟨⟨the_reference_has_two_future_contracting_normals_at_every_point,
    the_reference_convergence_is_continuous_across_the_surface,
    both_profiles_agree_locally_with_their_actual_normal_area_curves,
    both_actual_area_profiles_are_continuous, 1, by norm_num, ?_⟩, ?_⟩
  · norm_num [areaProfile]
  · intro every
    obtain ⟨parameter, _future, zero⟩ := every true
    exact (the_other_normal_area_stays_strictly_positive parameter).ne' zero

end

end FamilyProfileControls

end SurfaceGeometry

namespace SchwarzschildReference

set_option backward.isDefEq.respectTransparency false

noncomputable section

structure Data where
  mass : Real
  radius : Real

def Data.PhysicalAt (data : Data) : Prop := 0 < data.mass ∧ 0 < data.radius

def Data.InsideReferenceRadiusAt (data : Data) : Prop := data.radius < 2 * data.mass

def Data.radialRate (data : Data) (family : Bool) : Real :=
  if family then -1 else schwarzschildFactor data.mass data.radius / 2

def Data.toSurfaceGeometry (data : Data) : SurfaceGeometry.NullSurfaceReadout :=
  SurfaceGeometry.roundReadout data.radius (fun _ family => data.radialRate family)

def toNullCoordinates (mass radius angle : Real) (vector : CoordinateVector) :
    SurfaceGeometry.NormalCoordinate :=
  ![vector.1.1, schwarzschildFactor mass radius * vector.1.1 / 2 - vector.1.2,
    radius * vector.2.1, radius * Real.sin angle * vector.2.2]

def fromNullCoordinates (mass radius angle : Real) (vector : SurfaceGeometry.NormalCoordinate) :
    CoordinateVector :=
  ((vector 0, schwarzschildFactor mass radius * vector 0 / 2 - vector 1),
    (vector 2 / radius, vector 3 / (radius * Real.sin angle)))

theorem the_null_coordinate_map_preserves_the_printed_metric
    (mass radius angle : Real) (left right : CoordinateVector) :
    SurfaceGeometry.nullFrameMetric (toNullCoordinates mass radius angle left)
      (toNullCoordinates mass radius angle right) = coordinateMetric mass radius angle left right := by
  simp only [SurfaceGeometry.nullFrameMetric, toNullCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  dsimp [coordinateMetric, radialMetric]
  ring

theorem the_null_coordinate_map_recovers_every_reference_vector_on_a_regular_chart
    (mass radius angle : Real) (radiusNonzero : radius ≠ 0) (angleRegular : Real.sin angle ≠ 0)
    (vector : CoordinateVector) :
    fromNullCoordinates mass radius angle (toNullCoordinates mass radius angle vector) = vector := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · dsimp [fromNullCoordinates, toNullCoordinates]
      ring
  · apply Prod.ext <;>
      simp [fromNullCoordinates, toNullCoordinates, Matrix.cons_val_two, Matrix.cons_val_three,
        radiusNonzero, angleRegular]

theorem the_printed_normals_are_the_same_two_normals_in_the_surface_frame
    (data : Data) (angle : Real) (point : SurfaceGeometry.RoundPoint) :
    toNullCoordinates data.mass data.radius angle (radialEmbedding (outgoing data.mass data.radius)) =
        data.toSurfaceGeometry.normalAt point false ∧
      toNullCoordinates data.mass data.radius angle (radialEmbedding ingoing) =
        data.toSurfaceGeometry.normalAt point true := by
  constructor <;> funext index <;> fin_cases index <;>
    simp [toNullCoordinates, radialEmbedding, outgoing, ingoing, Data.toSurfaceGeometry,
      SurfaceGeometry.roundReadout, Matrix.cons_val_two, Matrix.cons_val_three]

theorem the_reference_surface_readout_retains_the_printed_metric_in_its_actual_null_frame
    (data : Data) (angle : Real) (point : SurfaceGeometry.RoundPoint) (left right : CoordinateVector) :
    data.toSurfaceGeometry.metricAt point (toNullCoordinates data.mass data.radius angle left)
      (toNullCoordinates data.mass data.radius angle right) =
        coordinateMetric data.mass data.radius angle left right := by
  exact the_null_coordinate_map_preserves_the_printed_metric data.mass data.radius angle left right

theorem the_reference_area_is_the_same_actual_angular_integral
    (data : Data) (point : SurfaceGeometry.RoundPoint) :
    data.toSurfaceGeometry.initialAreaAt point = angularAreaIntegral data.radius := by
  rw [the_round_area_is_the_actual_angular_integral]
  exact SurfaceGeometry.the_round_initial_area_is_computed_from_the_same_local_area_field _ _ point

theorem the_reference_readout_has_regular_geometry_at_positive_radius
    (data : Data) (positive : 0 < data.radius) : data.toSurfaceGeometry.RegularFutureGeometryAt :=
  SurfaceGeometry.the_round_readout_has_actual_regular_future_null_geometry data.radius positive _

theorem the_reference_expansions_are_computed_from_the_two_source_normals
    (data : Data) (positive : 0 < data.radius) (point : SurfaceGeometry.RoundPoint) :
    data.toSurfaceGeometry.expansionAt point false =
        transverseExpansion data.radius (outgoing data.mass data.radius) ∧
      data.toSurfaceGeometry.expansionAt point true = transverseExpansion data.radius ingoing := by
  have reference := both_expansions_follow_from_the_same_metric_and_area data.mass data.radius positive
  constructor
  · rw [reference.1]
    change (SurfaceGeometry.roundReadout data.radius _).expansionAt point false = _
    rw [SurfaceGeometry.the_round_readout_expansion_is_computed_from_its_area _ positive]
    dsimp [Data.radialRate]
    ring
  · rw [reference.2]
    change (SurfaceGeometry.roundReadout data.radius _).expansionAt point true = _
    rw [SurfaceGeometry.the_round_readout_expansion_is_computed_from_its_area _ positive]
    simp [Data.radialRate]

theorem the_reference_surface_is_future_trapped_exactly_inside_two_mass
    (data : Data) (positive : 0 < data.radius) :
    data.toSurfaceGeometry.SourceGeometryAt ↔ data.InsideReferenceRadiusAt := by
  have regular := the_reference_readout_has_regular_geometry_at_positive_radius data positive
  have criterion := both_future_normals_contract_exactly_inside_the_reference_radius data.mass data.radius positive
  have normals := (the_common_time_axis_is_timelike_and_both_normals_are_future data.mass data.radius).2
  constructor
  · intro trapped
    obtain ⟨point⟩ := regular.1.1
    change SurfaceGeometry.RoundPoint at point
    have computed := the_reference_expansions_are_computed_from_the_two_source_normals data positive point
    apply criterion.mp
    exact ⟨positive, normals.1, normals.2, computed.1 ▸ trapped.2 point false,
      computed.2 ▸ trapped.2 point true⟩
  · intro inside
    have reference := criterion.mpr inside
    refine ⟨regular, ?_⟩
    intro point family
    change SurfaceGeometry.RoundPoint at point
    have computed := the_reference_expansions_are_computed_from_the_two_source_normals data positive point
    cases family
    · rw [computed.1]
      exact reference.2.2.2.1
    · rw [computed.2]
      exact reference.2.2.2.2

theorem an_interior_metric_reference_realizes_nonvacuous_shared_normal_geometry
    (data : Data) (positive : 0 < data.radius) (inside : data.InsideReferenceRadiusAt) :
    data.toSurfaceGeometry.NonvacuousOrientedTrappingAt .future := by
  exact (the_reference_surface_is_future_trapped_exactly_inside_two_mass data positive).mpr inside

def interiorReference : Data := ⟨2, 3⟩

def Data.referenceExpansion (data : Data) (family : Bool) : Real :=
  2 * data.radialRate family / data.radius

theorem the_reference_expansion_is_the_same_computed_area_derivative
    (data : Data) (positive : 0 < data.radius) (point : SurfaceGeometry.RoundPoint) (family : Bool) :
    data.toSurfaceGeometry.expansionAt point family = data.referenceExpansion family :=
  SurfaceGeometry.the_round_readout_expansion_is_computed_from_its_area data.radius positive _ point family

theorem a_strictly_interior_reference_has_two_strict_expansion_margins
    (data : Data) (physical : data.PhysicalAt) (inside : data.InsideReferenceRadiusAt) :
    ∀ family, data.referenceExpansion family < 0 := by
  have geometry := (the_reference_surface_is_future_trapped_exactly_inside_two_mass data physical.2).mpr inside
  obtain ⟨point⟩ := geometry.1.1.1
  intro family
  rw [← the_reference_expansion_is_the_same_computed_area_derivative data physical.2 point family]
  exact geometry.2 point family

/-- A sufficient quantitative reconstruction of p. 58's small-departure
condition. The paper does not provide a metric-norm estimate establishing
this bound; that estimate remains the collapse calculation's input. -/
def ControlledAreaDepartureAt (reference : Data) (target : SurfaceGeometry.NullSurfaceReadout) : Prop :=
  ∃ fraction : Real, 0 ≤ fraction ∧ fraction < 1 ∧
    ∀ point family, |target.expansionAt point family - reference.referenceExpansion family| ≤
      fraction * (-reference.referenceExpansion family)

theorem controlled_area_departure_preserves_both_future_null_families
    (reference : Data) (physical : reference.PhysicalAt) (inside : reference.InsideReferenceRadiusAt)
    (target : SurfaceGeometry.NullSurfaceReadout) (regular : target.RegularFutureGeometryAt)
    (controlled : ControlledAreaDepartureAt reference target) : target.SourceGeometryAt := by
  obtain ⟨fraction, _nonnegative, small, estimate⟩ := controlled
  refine ⟨regular, ?_⟩
  intro point family
  have referenceNegative := a_strictly_interior_reference_has_two_strict_expansion_margins
    reference physical inside family
  have remaining := mul_neg_of_pos_of_neg (sub_pos.mpr small) referenceNegative
  have bound := (le_abs_self (target.expansionAt point family -
    reference.referenceExpansion family)).trans (estimate point family)
  nlinarith

theorem the_interior_reference_has_a_genuine_compact_trapped_surface :
    interiorReference.PhysicalAt ∧ interiorReference.toSurfaceGeometry.SourceGeometryAt := by
  refine ⟨by norm_num [Data.PhysicalAt, interiorReference], ?_⟩
  rw [the_reference_surface_is_future_trapped_exactly_inside_two_mass _ (by norm_num [interiorReference])]
  norm_num [Data.InsideReferenceRadiusAt, interiorReference]

theorem the_interior_reference_has_computed_area_and_convergences (point : SurfaceGeometry.RoundPoint) :
    interiorReference.toSurfaceGeometry.initialAreaAt point = 36 * Real.pi ∧
      interiorReference.toSurfaceGeometry.convergenceAt point false = 1 / 18 ∧
        interiorReference.toSurfaceGeometry.convergenceAt point true = 1 / 3 := by
  have computed := the_reference_expansions_are_computed_from_the_two_source_normals
    interiorReference (by norm_num [interiorReference]) point
  have expansions := both_expansions_follow_from_the_same_metric_and_area 2 3 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · change (SurfaceGeometry.roundReadout (3 : Real) _).initialAreaAt point = 36 * Real.pi
    rw [SurfaceGeometry.the_round_initial_area_is_computed_from_the_same_local_area_field]
    ring
  · rw [SurfaceGeometry.NullSurfaceReadout.convergenceAt, computed.1]
    norm_num [interiorReference, expansions.1, schwarzschildFactor]
  · rw [SurfaceGeometry.NullSurfaceReadout.convergenceAt, computed.2]
    norm_num [interiorReference, expansions.2]

end

end SchwarzschildReference

namespace SurfaceGeometry.Controls

set_option backward.isDefEq.respectTransparency false

noncomputable section

def exteriorReference : SchwarzschildReference.Data := ⟨1, 3⟩

def exteriorReadout : NullSurfaceReadout := exteriorReference.toSurfaceGeometry

def OneContractingFamilyAt : Prop :=
  exteriorReadout.RegularFutureGeometryAt ∧
    ∀ point, 0 < exteriorReadout.convergenceAt point true

theorem one_actual_contracting_future_family_does_not_trap_the_surface :
    OneContractingFamilyAt ∧ ¬exteriorReadout.SourceGeometryAt := by
  have regular := SchwarzschildReference.the_reference_readout_has_regular_geometry_at_positive_radius
    exteriorReference (by norm_num [exteriorReference])
  refine ⟨⟨regular, ?_⟩, ?_⟩
  · intro point
    have computed := SchwarzschildReference.the_reference_expansions_are_computed_from_the_two_source_normals
      exteriorReference (by norm_num [exteriorReference]) point
    have expansion := SchwarzschildReference.both_expansions_follow_from_the_same_metric_and_area 1 3 (by norm_num)
    change 0 < -exteriorReference.toSurfaceGeometry.expansionAt point true / 2
    rw [computed.2]
    norm_num [exteriorReference, expansion.2]
  · rw [exteriorReadout, SchwarzschildReference.the_reference_surface_is_future_trapped_exactly_inside_two_mass
      exteriorReference (by norm_num [exteriorReference])]
    norm_num [SchwarzschildReference.Data.InsideReferenceRadiusAt, exteriorReference]

def horizonReference : SchwarzschildReference.Data := ⟨2, 4⟩

def horizonReadout : NullSurfaceReadout := horizonReference.toSurfaceGeometry

def ActualMarginalReferenceAt : Prop :=
  horizonReference.PhysicalAt ∧ horizonReference.radius = 2 * horizonReference.mass ∧
    horizonReadout.RegularFutureGeometryAt ∧
      ∀ point,
        horizonReadout.expansionAt point false = 0 ∧ horizonReadout.expansionAt point true < 0

theorem the_actual_reference_horizon_is_marginal_not_future_trapped :
    ActualMarginalReferenceAt ∧ ¬horizonReadout.SourceGeometryAt := by
  have regular := SchwarzschildReference.the_reference_readout_has_regular_geometry_at_positive_radius
    horizonReference (by norm_num [horizonReference])
  refine ⟨⟨by norm_num [SchwarzschildReference.Data.PhysicalAt, horizonReference],
    by norm_num [horizonReference], regular, ?_⟩, ?_⟩
  · intro point
    have computed := SchwarzschildReference.the_reference_expansions_are_computed_from_the_two_source_normals
      horizonReference (by norm_num [horizonReference]) point
    have expansion := SchwarzschildReference.both_expansions_follow_from_the_same_metric_and_area 2 4 (by norm_num)
    change horizonReference.toSurfaceGeometry.expansionAt point false = 0 ∧
      horizonReference.toSurfaceGeometry.expansionAt point true < 0
    rw [computed.1, computed.2]
    norm_num [horizonReference, expansion.1, expansion.2, SchwarzschildReference.schwarzschildFactor]
  · rw [horizonReadout, SchwarzschildReference.the_reference_surface_is_future_trapped_exactly_inside_two_mass
      horizonReference (by norm_num [horizonReference])]
    norm_num [SchwarzschildReference.Data.InsideReferenceRadiusAt, horizonReference]

def northPoint : RoundPoint :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

def southPoint : RoundPoint := -northPoint

def varyingRate (point : RoundPoint) (family : Bool) : Real :=
  if family then -1 else -((point : EuclideanSpace Real (Fin 3)) 0)

def sampledReadout : NullSurfaceReadout := roundReadout 1 varyingRate

def BothFamiliesContractAtNorth : Prop :=
  sampledReadout.RegularFutureGeometryAt ∧
    ∀ family, sampledReadout.expansionAt northPoint family < 0

theorem the_same_compact_surface_contracts_at_north_but_expands_at_south :
    BothFamiliesContractAtNorth ∧ 0 < sampledReadout.expansionAt southPoint false := by
  refine ⟨⟨the_round_readout_has_actual_regular_future_null_geometry 1 (by norm_num) varyingRate, ?_⟩, ?_⟩
  · intro family
    change (roundReadout 1 varyingRate).expansionAt northPoint family < 0
    rw [the_round_readout_expansion_is_computed_from_its_area 1 (by norm_num)]
    cases family <;> norm_num [varyingRate, northPoint, EuclideanSpace.single_apply]
  · change 0 < (roundReadout 1 varyingRate).expansionAt southPoint false
    rw [the_round_readout_expansion_is_computed_from_its_area 1 (by norm_num)]
    norm_num [varyingRate, southPoint, northPoint, EuclideanSpace.single_apply]

theorem checking_both_families_at_one_surface_point_does_not_establish_trapping :
    BothFamiliesContractAtNorth ∧ ¬sampledReadout.SourceGeometryAt := by
  refine ⟨the_same_compact_surface_contracts_at_north_but_expands_at_south.1, ?_⟩
  intro trapped
  exact (not_lt_of_gt the_same_compact_surface_contracts_at_north_but_expands_at_south.2)
    (trapped.2 southPoint false)

def pastParameterizedOutgoing : NullSurfaceReadout :=
  { exteriorReadout with normalFlowAt := fun point family parameter =>
      exteriorReadout.normalFlowAt point family (if family then parameter else -parameter) }

def reversedRate (_point : RoundPoint) (family : Bool) : Real :=
  if family then -1 else -SchwarzschildReference.schwarzschildFactor 1 3 / 2

theorem reversing_the_outgoing_clock_changes_the_actual_pulled_back_area
    (point : RoundPoint) (family : Bool) :
    pastParameterizedOutgoing.areaAt point family = (roundReadout 3 reversedRate).areaAt point family := by
  funext parameter
  cases family <;>
    simp [NullSurfaceReadout.areaAt, pastParameterizedOutgoing, exteriorReadout, exteriorReference,
      SchwarzschildReference.Data.toSurfaceGeometry, SchwarzschildReference.Data.radialRate,
      roundReadout, reversedRate]; ring

theorem the_past_parameterized_outgoing_curve_has_two_negative_area_rates :
    pastParameterizedOutgoing.BothFutureFamiliesContractAt := by
  intro point family
  change RoundPoint at point
  rw [NullSurfaceReadout.expansionAt, reversing_the_outgoing_clock_changes_the_actual_pulled_back_area]
  have area : pastParameterizedOutgoing.initialAreaAt point = (roundReadout 3 reversedRate).initialAreaAt point := by
    simp [NullSurfaceReadout.initialAreaAt, pastParameterizedOutgoing, exteriorReadout,
      exteriorReference, SchwarzschildReference.Data.toSurfaceGeometry, roundReadout]
  rw [area]
  change (roundReadout 3 reversedRate).expansionAt point family < 0
  rw [the_round_readout_expansion_is_computed_from_its_area 3 (by norm_num)]
  cases family <;> norm_num [reversedRate, SchwarzschildReference.schwarzschildFactor]

theorem the_reversed_outgoing_curve_has_the_opposite_actual_tangent (point : RoundPoint) :
    HasDerivAt (pastParameterizedOutgoing.normalFlowAt point false)
      (-pastParameterizedOutgoing.normalAt point false) 0 := by
  change HasDerivAt (fun parameter : Real => -parameter • (![1, 0, 0, 0] : NormalCoordinate))
    (-(![1, 0, 0, 0] : NormalCoordinate)) 0
  simpa using (hasDerivAt_id (0 : Real)).neg.smul_const (![1, 0, 0, 0] : NormalCoordinate)

def FutureNormalsWithPastOutgoingClockAt : Prop :=
  exteriorReadout.RegularFutureGeometryAt ∧
    pastParameterizedOutgoing.ClosedSurfaceDomainAt ∧
    (∀ point family,
      pastParameterizedOutgoing.normalAt point family = exteriorReadout.normalAt point family) ∧
    (∀ point, HasDerivAt (pastParameterizedOutgoing.normalFlowAt point false)
      (-pastParameterizedOutgoing.normalAt point false) 0) ∧
      pastParameterizedOutgoing.BothFutureFamiliesContractAt

theorem future_normal_labels_do_not_fix_a_reversed_area_curve :
    FutureNormalsWithPastOutgoingClockAt ∧ ¬pastParameterizedOutgoing.RegularFutureGeometryAt := by
  have regular := SchwarzschildReference.the_reference_readout_has_regular_geometry_at_positive_radius
    exteriorReference (by norm_num [exteriorReference])
  refine ⟨⟨regular, regular.1, fun _ _ => rfl,
    the_reversed_outgoing_curve_has_the_opposite_actual_tangent,
    the_past_parameterized_outgoing_curve_has_two_negative_area_rates⟩, ?_⟩
  intro alleged
  have declared := ((alleged.2 northPoint).2.2.2.2.2.2 false).2
  have actual := the_reversed_outgoing_curve_has_the_opposite_actual_tangent northPoint
  have incompatible := congrArg (fun tangent : NormalCoordinate => tangent 0) (declared.unique actual)
  change (1 : Real) = -1 at incompatible
  norm_num at incompatible

open SchwarzschildReference

def otherMassReference : Data := ⟨3, 3⟩

theorem both_equal_area_references_have_actual_future_trapped_geometry :
    interiorReference.toSurfaceGeometry.SourceGeometryAt ∧
      otherMassReference.toSurfaceGeometry.SourceGeometryAt := by
  refine ⟨the_interior_reference_has_a_genuine_compact_trapped_surface.2, ?_⟩
  rw [the_reference_surface_is_future_trapped_exactly_inside_two_mass _ (by norm_num [otherMassReference])]
  norm_num [Data.InsideReferenceRadiusAt, otherMassReference]

theorem the_two_references_have_the_same_actual_initial_area (point : RoundPoint) :
    interiorReference.toSurfaceGeometry.initialAreaAt point =
      otherMassReference.toSurfaceGeometry.initialAreaAt point := by
  change (roundReadout 3 _).initialAreaAt point = (roundReadout 3 _).initialAreaAt point
  rw [the_round_initial_area_is_computed_from_the_same_local_area_field,
    the_round_initial_area_is_computed_from_the_same_local_area_field]

def SameInitialAreaPhysicalReferencesAt : Prop :=
  interiorReference.PhysicalAt ∧ otherMassReference.PhysicalAt ∧
    interiorReference.toSurfaceGeometry.SourceGeometryAt ∧
    otherMassReference.toSurfaceGeometry.SourceGeometryAt ∧
    ∀ point, interiorReference.toSurfaceGeometry.initialAreaAt point =
      otherMassReference.toSurfaceGeometry.initialAreaAt point

theorem equal_initial_area_does_not_identify_the_local_null_area_curve :
    SameInitialAreaPhysicalReferencesAt ∧
      ¬Filter.EventuallyEq (nhds (0 : Real))
        (interiorReference.toSurfaceGeometry.areaAt northPoint false)
        (otherMassReference.toSurfaceGeometry.areaAt northPoint false) := by
  refine ⟨⟨the_interior_reference_has_a_genuine_compact_trapped_surface.1,
    by norm_num [Data.PhysicalAt, otherMassReference],
    both_equal_area_references_have_actual_future_trapped_geometry.1,
    both_equal_area_references_have_actual_future_trapped_geometry.2,
    the_two_references_have_the_same_actual_initial_area⟩, ?_⟩
  intro equalCurves
  have derivatives := equalCurves.deriv_eq
  have expansions : interiorReference.toSurfaceGeometry.expansionAt northPoint false =
      otherMassReference.toSurfaceGeometry.expansionAt northPoint false := by
    unfold NullSurfaceReadout.expansionAt
    change deriv (interiorReference.toSurfaceGeometry.areaAt northPoint false) 0 /
        interiorReference.toSurfaceGeometry.initialAreaAt northPoint =
      deriv (otherMassReference.toSurfaceGeometry.areaAt northPoint false) 0 /
        otherMassReference.toSurfaceGeometry.initialAreaAt northPoint
    rw [derivatives, the_two_references_have_the_same_actual_initial_area]
  rw [the_reference_expansion_is_the_same_computed_area_derivative _ (by norm_num [interiorReference]),
    the_reference_expansion_is_the_same_computed_area_derivative _ (by norm_num [otherMassReference])] at expansions
  norm_num [Data.referenceExpansion, Data.radialRate, schwarzschildFactor,
    interiorReference, otherMassReference] at expansions

def marginalDepartureReference : Data := ⟨3 / 2, 3⟩

def ReferenceWithClosedRelativeBudgetAt : Prop :=
  interiorReference.PhysicalAt ∧ interiorReference.InsideReferenceRadiusAt ∧
    marginalDepartureReference.toSurfaceGeometry.RegularFutureGeometryAt ∧
    ∀ point family,
      |marginalDepartureReference.toSurfaceGeometry.expansionAt point family -
        interiorReference.referenceExpansion family| ≤ -interiorReference.referenceExpansion family

theorem a_closed_full_margin_budget_can_reach_an_actual_marginal_surface :
    ReferenceWithClosedRelativeBudgetAt ∧ ¬marginalDepartureReference.toSurfaceGeometry.SourceGeometryAt := by
  refine ⟨⟨the_interior_reference_has_a_genuine_compact_trapped_surface.1,
    by norm_num [Data.InsideReferenceRadiusAt, interiorReference],
    the_reference_readout_has_regular_geometry_at_positive_radius _ (by norm_num [marginalDepartureReference]), ?_⟩, ?_⟩
  · intro point family
    rw [the_reference_expansion_is_the_same_computed_area_derivative _ (by norm_num [marginalDepartureReference])]
    cases family <;> norm_num [Data.referenceExpansion, Data.radialRate, schwarzschildFactor,
      marginalDepartureReference, interiorReference]
  · rw [the_reference_surface_is_future_trapped_exactly_inside_two_mass _ (by norm_num [marginalDepartureReference])]
    norm_num [Data.InsideReferenceRadiusAt, marginalDepartureReference]

def quarterVariation (point : RoundPoint) : Real :=
  (point.val 0) ^ 2 / (4 * (1 + (point.val 0) ^ 2))

theorem the_actual_point_dependent_variation_has_a_uniform_quarter_bound (point : RoundPoint) :
    0 ≤ quarterVariation point ∧ quarterVariation point ≤ 1 / 4 := by
  have denominator : 0 < 4 * (1 + (point.val 0) ^ 2) := by positivity
  refine ⟨by unfold quarterVariation; positivity, ?_⟩
  unfold quarterVariation
  apply (div_le_iff₀ denominator).mpr
  nlinarith

def controlledRates (point : RoundPoint) (family : Bool) : Real :=
  interiorReference.radialRate family * (1 + quarterVariation point)

def controlledReadout : NullSurfaceReadout := roundReadout 3 controlledRates

theorem the_controlled_expansion_is_computed_from_the_nonconstant_area_curve
    (point : RoundPoint) (family : Bool) :
    controlledReadout.expansionAt point family =
      interiorReference.referenceExpansion family * (1 + quarterVariation point) := by
  change (roundReadout 3 controlledRates).expansionAt point family = _
  rw [the_round_readout_expansion_is_computed_from_its_area _ (by norm_num)]
  dsimp [controlledRates, Data.referenceExpansion, interiorReference]
  ring

theorem the_point_dependent_surface_realizes_strict_relative_control :
    ControlledAreaDepartureAt interiorReference controlledReadout := by
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro point family
  rw [the_controlled_expansion_is_computed_from_the_nonconstant_area_curve]
  have negative := a_strictly_interior_reference_has_two_strict_expansion_margins
    interiorReference the_interior_reference_has_a_genuine_compact_trapped_surface.1
    (by norm_num [Data.InsideReferenceRadiusAt, interiorReference]) family
  have bound := the_actual_point_dependent_variation_has_a_uniform_quarter_bound point
  have difference : interiorReference.referenceExpansion family * (1 + quarterVariation point) -
      interiorReference.referenceExpansion family =
      interiorReference.referenceExpansion family * quarterVariation point := by ring
  rw [difference, abs_mul, abs_of_neg negative, abs_of_nonneg bound.1]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left bound.2 (neg_nonneg.mpr negative.le)

theorem the_controlled_point_dependent_surface_is_future_trapped :
    controlledReadout.SourceGeometryAt :=
  controlled_area_departure_preserves_both_future_null_families
    interiorReference the_interior_reference_has_a_genuine_compact_trapped_surface.1
    (by norm_num [Data.InsideReferenceRadiusAt, interiorReference]) controlledReadout
    (the_round_readout_has_actual_regular_future_null_geometry 3 (by norm_num) controlledRates)
    the_point_dependent_surface_realizes_strict_relative_control

def equatorPoint : RoundPoint := ⟨EuclideanSpace.single 1 1, by simp⟩

theorem the_surface_area_deformation_is_genuinely_point_dependent :
    controlledReadout.expansionAt northPoint false = -1 / 8 ∧
      controlledReadout.expansionAt equatorPoint false = -1 / 9 := by
  rw [the_controlled_expansion_is_computed_from_the_nonconstant_area_curve,
    the_controlled_expansion_is_computed_from_the_nonconstant_area_curve]
  norm_num [Data.referenceExpansion, Data.radialRate, schwarzschildFactor, interiorReference,
    quarterVariation, northPoint, equatorPoint, EuclideanSpace.single_apply]


end

end SurfaceGeometry.Controls


/-- The general trapped-surface readout has no Schwarzschild-radius assumption. -/
abbrev TrappedSurfaceNullGeometryReadout := SurfaceGeometry.NullSurfaceReadout

namespace TrappedSurfaceNullGeometryReadout

theorem future_trapped_surface_requires_both_negative_null_expansions
    (readout : TrappedSurfaceNullGeometryReadout)
    (geometry : readout.SourceGeometryAt) :
    ∀ point family, readout.expansionAt point family < 0 :=
  geometry.2

noncomputable def originalFutureTrappedSurfaceReadout : TrappedSurfaceNullGeometryReadout :=
  SchwarzschildReference.interiorReference.toSurfaceGeometry

theorem original_two_family_trapped_surface_is_nonvacuously_realized :
    originalFutureTrappedSurfaceReadout.SourceGeometryAt :=
  SchwarzschildReference.the_interior_reference_has_a_genuine_compact_trapped_surface.2

end TrappedSurfaceNullGeometryReadout

/--
Penrose's p. 59 interpolation runs from `s = 1` on the compact boundary to
`s = 0` on the Cauchy surface. Signed preimage counts make degree one and
noncompactness genuinely operational rather than named topology predicates.
-/
structure CauchyProjectionDegreeReadout where
  boundaryInterpolationParameter : Real
  cauchyInterpolationParameter : Real
  compactImageCoordinateBound : Real
  cauchyCoordinateValueAt : Nat -> Real
  positivePreimageCountNearBoundary : Nat
  negativePreimageCountNearBoundary : Nat
  degreeNearBoundary : Int
  positivePreimageCountAt : Nat -> Nat
  negativePreimageCountAt : Nat -> Nat
  degreeOnCauchyAt : Nat -> Int

namespace CauchyProjectionDegreeReadout

def OriginalInterpolationEndpointsAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  readout.boundaryInterpolationParameter = 1 ∧
    readout.cauchyInterpolationParameter = 0

def NoncompactCauchyCoordinatesAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  ∀ bound : Real, ∃ sample : Nat,
    bound < |readout.cauchyCoordinateValueAt sample|

def BoundaryLocallyOneToOneAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  readout.positivePreimageCountNearBoundary = 1 ∧
    readout.negativePreimageCountNearBoundary = 0 ∧
      readout.degreeNearBoundary = 1

def SignedCauchyDegreeAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  ∀ sample : Nat,
    readout.degreeOnCauchyAt sample =
      (readout.positivePreimageCountAt sample : Int) -
        (readout.negativePreimageCountAt sample : Int)

def DegreeTransportToCauchyAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  ∀ sample : Nat,
    readout.degreeOnCauchyAt sample = readout.degreeNearBoundary

def CompactProjectionImageAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  0 ≤ readout.compactImageCoordinateBound ∧
    ∀ sample : Nat,
      0 < readout.positivePreimageCountAt sample +
          readout.negativePreimageCountAt sample ->
        |readout.cauchyCoordinateValueAt sample| ≤
          readout.compactImageCoordinateBound

def SourceTransportAt
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  readout.OriginalInterpolationEndpointsAt ∧
    readout.NoncompactCauchyCoordinatesAt ∧
      readout.BoundaryLocallyOneToOneAt ∧
        readout.SignedCauchyDegreeAt ∧
          readout.DegreeTransportToCauchyAt

theorem compact_degree_one_projection_contradicts_noncompact_cauchy_surface
    (readout : CauchyProjectionDegreeReadout)
    (transport : readout.SourceTransportAt)
    (compactImage : readout.CompactProjectionImageAt) : False := by
  obtain ⟨sample, outsideBound⟩ :=
    transport.2.1 readout.compactImageCoordinateBound
  have unitDegree : readout.degreeOnCauchyAt sample = 1 := by
    rw [transport.2.2.2.2 sample, transport.2.2.1.2.2]
  have signedDegree := transport.2.2.2.1 sample
  have hasPreimage :
      0 < readout.positivePreimageCountAt sample +
        readout.negativePreimageCountAt sample := by
    omega
  have insideBound := compactImage.2 sample hasPreimage
  linarith

noncomputable def originalCauchyDegreeTransportReadout :
    CauchyProjectionDegreeReadout where
  boundaryInterpolationParameter := 1
  cauchyInterpolationParameter := 0
  compactImageCoordinateBound := 5
  cauchyCoordinateValueAt := fun sample => (sample : Real)
  positivePreimageCountNearBoundary := 1
  negativePreimageCountNearBoundary := 0
  degreeNearBoundary := 1
  positivePreimageCountAt := fun _ => 1
  negativePreimageCountAt := fun _ => 0
  degreeOnCauchyAt := fun _ => 1

theorem original_degree_transport_is_nonvacuously_realized :
    originalCauchyDegreeTransportReadout.SourceTransportAt := by
  refine ⟨by norm_num [OriginalInterpolationEndpointsAt,
      originalCauchyDegreeTransportReadout], ?_,
    by norm_num [BoundaryLocallyOneToOneAt,
      originalCauchyDegreeTransportReadout], ?_, ?_⟩
  · intro bound
    obtain ⟨sample, exceeds⟩ := exists_nat_gt bound
    refine ⟨sample, ?_⟩
    have nonnegative : (0 : Real) ≤ (sample : Real) := by
      exact_mod_cast Nat.zero_le sample
    change bound < |(sample : Real)|
    simpa [abs_of_nonneg nonnegative] using exceeds
  · intro sample
    norm_num [originalCauchyDegreeTransportReadout]
  · intro sample
    rfl

end CauchyProjectionDegreeReadout

/--
Paper-local physical data and relations. No proposition field stores a proof
of one of the desired paper conclusions.
-/
structure CollapseFramework (T : PenroseTypes) where
  collapseDescription : T.Description
  selectedSpacetime : T.Spacetime
  initialCauchySurface : T.Hypersurface
  selectedTrappedSurface : T.Surface
  futureCausalBoundary : T.Boundary
  futureDirection : T.Direction
  initialAffineParameter : T.Parameter
  causticAffineParameter : T.Parameter
  selectedRegime : T.Regime
  selectedMatter : T.MatterModel
  selectedEquations : T.EquationSystem
  sphericalReference : T.CollapseModel
  nonsphericalCollapse : T.CollapseModel
  sphericalReferenceSpacetime : T.Spacetime
  sphericalReferenceTrappedSurface : T.Surface
  affineParameterValue : T.Parameter → ℝ
  nullCrossSectionalAreaValueAt : T.Profile → ℝ → ℝ
  convergenceValueAt : T.Congruence → T.Direction → ℝ → ℝ
  shearModulusSquaredValueAt :
    T.Congruence → T.Spacetime → ℝ → T.Regime → ℝ
  nullRicciContractionValueAt :
    T.Congruence → T.Spacetime → ℝ → T.Regime → ℝ
  surfaceGeometryAt : T.Surface -> T.Spacetime -> T.Regime -> TrappedSurfaceNullGeometryReadout
  surfaceProfileAt : (surface : T.Surface) -> (spacetime : T.Spacetime) -> (regime : T.Regime) ->
    (surfaceGeometryAt surface spacetime regime).Point -> Bool -> T.Profile
  surfaceCongruenceAt : (surface : T.Surface) -> (spacetime : T.Spacetime) -> (regime : T.Regime) ->
    (surfaceGeometryAt surface spacetime regime).Point -> Bool -> T.Congruence
  sphericalReferenceData : SchwarzschildReference.Data
  selectedSurfacePoint :
    (surfaceGeometryAt selectedTrappedSurface selectedSpacetime selectedRegime).Point
  selectedNullFamily : Bool
  cauchyProjectionDegreeReadout : CauchyProjectionDegreeReadout
  trappedSurfaceGeometryRepresentsAt :
    TrappedSurfaceNullGeometryReadout -> T.Surface ->
      T.Spacetime -> T.Direction -> T.Regime -> Prop
  cauchyProjectionDegreeRepresentsAt :
    CauchyProjectionDegreeReadout -> T.Boundary ->
      T.Hypersurface -> T.Spacetime -> T.Regime -> Prop
  regularAffineParameterAt :
    T.Congruence → T.Direction → ℝ → T.Regime → Prop

  validAt : T.Description → T.Regime → Prop

  exactSphericalCollapseModel : T.CollapseModel → Prop
  exactRotatingCollapseModel : T.CollapseModel → Prop
  assumesHighSymmetry : T.CollapseModel → Prop
  includesGravitationalRadiation : T.CollapseModel → Prop
  settlesGenericNonsymmetricCollapse : T.CollapseModel → Prop
  qualitativelyResemblesReference :
    T.CollapseModel → T.CollapseModel → T.Regime → Prop
  collapseModelRealizedBy :
    T.CollapseModel → T.Spacetime → T.Regime → Prop

  equationsGovernMatter :
    T.EquationSystem → T.MatterModel → T.Spacetime → T.Regime → Prop
  equationsOfStateGovern :
    T.MatterModel → T.Spacetime → T.Regime → Prop
  criticalCollapseConditionReached :
    T.CollapseModel → T.Spacetime → T.Regime → Prop
  deviationsFromSphericalSymmetryControlled :
    T.CollapseModel → T.CollapseModel → T.Regime → Prop
  trappedSurfaceConstructionCalculated :
    T.CollapseModel → T.Surface → T.Spacetime → T.Regime → Prop

  nonsingularLorentzian : T.Spacetime → T.Regime → Prop
  timeOriented : T.Spacetime → T.Regime → Prop
  cauchyHypersurfaceIn :
    T.Hypersurface → T.Spacetime → T.Regime → Prop
  hypersurfaceNoncompact : T.Hypersurface → Prop
  nullEnergyCondition : T.Spacetime → T.Regime → Prop
  localEnergyNonnegative :
    T.MatterModel → T.Spacetime → T.Regime → Prop
  nullCompleteToward :
    T.Spacetime → T.Direction → T.Regime → Prop
  nullCongruenceInSpacetimeAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  nullCongruenceGeodesicTowardAt :
    T.Congruence → T.Direction → T.Spacetime → T.Regime → Prop
  congruenceOrthogonalToSurfaceTowardAt :
    T.Congruence → T.Surface → T.Direction → T.Spacetime → T.Regime → Prop
  surfaceIsCongruenceSectionAt :
    T.Surface → T.Congruence → T.Parameter → T.Regime → Prop
  profileRepresentsNullCrossSectionalAreaAt :
    T.Profile → T.Surface → T.Congruence → T.Parameter → T.Regime → Prop
  opticalScalarEquationCalculatedAt :
    T.Profile → T.Congruence → T.Spacetime → T.Regime → Prop
  nullShearSquaredNonnegativeAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  nullEnergyConditionControlsRicciTermAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  nullRicciTermNonnegativeAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  causticEncounteredAt :
    T.Congruence → T.Direction → T.Parameter → T.Regime → Prop
  congruenceFocusesAt :
    T.Congruence → T.Direction → T.Parameter → T.Regime → Prop
  causalBoundaryOf :
    T.Boundary → T.Surface → T.Direction → T.Spacetime → T.Regime → Prop
  boundaryCompact : T.Boundary → Prop

  negativeLocalEnergyOccurs :
    T.MatterModel → T.Spacetime → T.Regime → Prop
  fieldEquationsViolated :
    T.EquationSystem → T.Spacetime → T.Regime → Prop
  spacetimeConceptFailsAtHighCurvature :
    T.Spacetime → T.Regime → Prop
  physicalAlternativesExhaustAssessment :
    T.Spacetime → T.Regime → Prop

  curvatureDivergenceCalculated :
    T.Spacetime → T.Regime → Prop
  blackHoleExistenceEstablished :
    T.Spacetime → T.Regime → Prop
  visibleSingularityQuestionSettled :
    T.Spacetime → T.Regime → Prop

namespace CollapseFramework

variable {T : PenroseTypes}

/-- The optical and trapping routes use this exact selected surface readout. -/
def trappedSurfaceNullGeometryReadout (framework : CollapseFramework T) :
    TrappedSurfaceNullGeometryReadout :=
  framework.surfaceGeometryAt framework.selectedTrappedSurface framework.selectedSpacetime
    framework.selectedRegime

def normalAreaProfile (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool) : T.Profile :=
  framework.surfaceProfileAt framework.selectedTrappedSurface framework.selectedSpacetime
    framework.selectedRegime point family

def normalCongruence (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool) : T.Congruence :=
  framework.surfaceCongruenceAt framework.selectedTrappedSurface framework.selectedSpacetime
    framework.selectedRegime point family

/-- The named scalar example is a member of the same family used globally. -/
def nullCrossSectionalArea (framework : CollapseFramework T) : T.Profile :=
  framework.normalAreaProfile framework.selectedSurfacePoint framework.selectedNullFamily

def orthogonalFutureNullCongruence (framework : CollapseFramework T) : T.Congruence :=
  framework.normalCongruence framework.selectedSurfacePoint framework.selectedNullFamily

def normalFrameworkAt (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool)
    (causticParameter : T.Parameter) : CollapseFramework T :=
  { framework with
    selectedSurfacePoint := point
    selectedNullFamily := family
    causticAffineParameter := causticParameter }

/-- Future affine separation uses the actual affine coordinate. -/
def finiteAffineParameterSeparationToward (framework : CollapseFramework T)
    (initial terminal : T.Parameter) (direction : T.Direction) : Prop :=
  direction = framework.futureDirection ∧
    framework.affineParameterValue initial < framework.affineParameterValue terminal

/-- Vanishing is zero of the represented real area curve, not an assigned flag. -/
def profileVanishesAt (framework : CollapseFramework T) (profile : T.Profile)
    (_congruence : T.Congruence) (parameter : T.Parameter) (_regime : T.Regime) : Prop :=
  framework.nullCrossSectionalAreaValueAt profile (framework.affineParameterValue parameter) = 0

/-- One finite bound for all actual normal profiles, with geometric caustics
kept distinct from area zeros. Ambient/geodesic interpretation remains explicit. -/
def UniformNormalCausticsAt (framework : CollapseFramework T)
    (surface : T.Surface) (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  let geometry := framework.surfaceGeometryAt surface spacetime regime
  geometry.ClosedSurfaceDomainAt ∧
    ∃ terminal : Real, geometry.initialParameter < terminal ∧
    ∀ (point : geometry.Point) (family : Bool),
      let profile := framework.surfaceProfileAt surface spacetime regime point family
      let congruence := framework.surfaceCongruenceAt surface spacetime regime point family
      framework.nullCongruenceInSpacetimeAt congruence spacetime regime ∧
      framework.nullCongruenceGeodesicTowardAt congruence framework.futureDirection spacetime regime ∧
      framework.congruenceOrthogonalToSurfaceTowardAt congruence surface framework.futureDirection
        spacetime regime ∧
      framework.profileRepresentsNullCrossSectionalAreaAt profile surface congruence
        framework.initialAffineParameter regime ∧
      ∃ parameter : T.Parameter,
        framework.affineParameterValue parameter ∈ Set.Ioc geometry.initialParameter terminal ∧
        framework.profileVanishesAt profile congruence parameter regime ∧
        framework.causticEncounteredAt congruence framework.futureDirection parameter regime ∧
        framework.congruenceFocusesAt congruence framework.futureDirection parameter regime

def orthogonalNullCongruencesFocusAtFiniteAffineParameter (framework : CollapseFramework T)
    (surface : T.Surface) (direction : T.Direction) (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  direction = framework.futureDirection ∧ framework.UniformNormalCausticsAt surface spacetime regime

/-- The ambient interpretation is an explicit geometric input; regularity is
checked on the represented compact two-surface and its actual normal curves. -/
def closedSpacelikeSurfaceIn (framework : CollapseFramework T)
    (surface : T.Surface) (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  framework.trappedSurfaceGeometryRepresentsAt
      (framework.surfaceGeometryAt surface spacetime regime)
      surface spacetime framework.futureDirection regime ∧
    (framework.surfaceGeometryAt surface spacetime regime).RegularFutureGeometryAt

/-- This paper-local relation interprets the selected future direction only. -/
def trappedToward (framework : CollapseFramework T) (surface : T.Surface)
    (direction : T.Direction) (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  direction = framework.futureDirection ∧
    (framework.surfaceGeometryAt surface spacetime regime).BothFutureFamiliesContractAt

def profilePositiveAt (framework : CollapseFramework T)
    (profile : T.Profile) (parameter : T.Parameter) (_regime : T.Regime) : Prop :=
  0 < framework.nullCrossSectionalAreaValueAt profile (framework.affineParameterValue parameter)

/-- The selected closed surface has both future null-normal families trapped. -/
def SelectedFutureTrappedSurfaceGeometryAt
    (framework : CollapseFramework T) : Prop :=
  framework.trappedSurfaceGeometryRepresentsAt
      framework.trappedSurfaceNullGeometryReadout
        framework.selectedTrappedSurface framework.selectedSpacetime
          framework.futureDirection framework.selectedRegime ∧
    framework.trappedSurfaceNullGeometryReadout.SourceGeometryAt

/-- Match the affine origin and the actual local area curve. No convergence
value or sign is included in this identification. -/
def InitialAreaReadoutMatchesNormalProfileAt (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool) : Prop :=
  framework.trappedSurfaceNullGeometryReadout.initialParameter =
      framework.affineParameterValue framework.initialAffineParameter ∧
    Filter.EventuallyEq
      (nhds framework.trappedSurfaceNullGeometryReadout.initialParameter)
      (framework.trappedSurfaceNullGeometryReadout.areaAt
        point family)
      (framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family))

def InitialAreaReadoutMatchesSelectedProfileAt (framework : CollapseFramework T) : Prop :=
  framework.InitialAreaReadoutMatchesNormalProfileAt framework.selectedSurfacePoint framework.selectedNullFamily

theorem selected_geometry_establishes_both_shared_trapping_predicates
    (framework : CollapseFramework T) (source : framework.SelectedFutureTrappedSurfaceGeometryAt) :
    framework.closedSpacelikeSurfaceIn framework.selectedTrappedSurface framework.selectedSpacetime
        framework.selectedRegime ∧
      framework.trappedToward framework.selectedTrappedSurface framework.futureDirection
        framework.selectedSpacetime framework.selectedRegime :=
  ⟨⟨source.1, source.2.1⟩, rfl, source.2.2⟩

theorem the_normal_profile_has_the_same_positive_initial_area
    (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool) (source : framework.SelectedFutureTrappedSurfaceGeometryAt)
    (identification : framework.InitialAreaReadoutMatchesNormalProfileAt point family) :
    framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family)
        (framework.affineParameterValue framework.initialAffineParameter) =
      framework.trappedSurfaceNullGeometryReadout.initialAreaAt point ∧
    framework.profilePositiveAt (framework.normalAreaProfile point family) framework.initialAffineParameter
      framework.selectedRegime := by
  have same := identification.2.eq_of_nhds
  rw [framework.trappedSurfaceNullGeometryReadout.each_normal_curve_starts_at_the_same_surface_element
    source.2.1 point family] at same
  rw [identification.1] at same
  refine ⟨same.symm, ?_⟩
  change 0 < framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family)
    (framework.affineParameterValue framework.initialAffineParameter)
  rw [same.symm]
  exact (source.2.1.2 point).2.2.2.2.1

theorem the_selected_profile_has_the_same_positive_initial_area
    (framework : CollapseFramework T) (source : framework.SelectedFutureTrappedSurfaceGeometryAt)
    (identification : framework.InitialAreaReadoutMatchesSelectedProfileAt) :
    framework.nullCrossSectionalAreaValueAt framework.nullCrossSectionalArea
        (framework.affineParameterValue framework.initialAffineParameter) =
      framework.trappedSurfaceNullGeometryReadout.initialAreaAt framework.selectedSurfacePoint ∧
    framework.profilePositiveAt framework.nullCrossSectionalArea framework.initialAffineParameter
      framework.selectedRegime :=
  framework.the_normal_profile_has_the_same_positive_initial_area
    framework.selectedSurfacePoint framework.selectedNullFamily source identification

/-- The compact-boundary hypothesis supplies a bounded projection image. -/
def SelectedCauchyDegreeProjectionAt
    (framework : CollapseFramework T) : Prop :=
  framework.cauchyProjectionDegreeRepresentsAt
      framework.cauchyProjectionDegreeReadout framework.futureCausalBoundary
        framework.initialCauchySurface framework.selectedSpacetime
          framework.selectedRegime ∧
    framework.cauchyProjectionDegreeReadout.SourceTransportAt ∧
      (framework.boundaryCompact framework.futureCausalBoundary ->
        framework.cauchyProjectionDegreeReadout.CompactProjectionImageAt)

/-! ## Printed optical-scalar focusing equation -/

/-- Penrose's A^(1/2) for the selected infinitesimal null cross section,
read as a real-valued function of affine parameter. -/
noncomputable def nullAreaSquareRootValueAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (affineParameter : ℝ) : ℝ :=
  Real.sqrt
    (framework.nullCrossSectionalAreaValueAt profile affineParameter)

/-- First affine derivative of the square-root area in the printed
optical-scalar chain. -/
noncomputable def nullAreaSquareRootFirstAffineDerivativeValueAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (affineParameter : ℝ) : ℝ :=
  deriv (framework.nullAreaSquareRootValueAt profile) affineParameter

/-- Second affine derivative on the left side of Penrose's p. 59 equation. -/
noncomputable def nullAreaSquareRootSecondAffineDerivativeValueAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (affineParameter : ℝ) : ℝ :=
  deriv
    (fun affineParameter' =>
      framework.nullAreaSquareRootFirstAffineDerivativeValueAt
        profile affineParameter')
    affineParameter

/-- Initial null contraction is a negative actual affine derivative, not an
independently assignable label. The affine coordinate is future-directed. -/
def initialNullExpansionNegativeAt
    (framework : CollapseFramework T) (profile : T.Profile)
    (congruence : T.Congruence) (direction : T.Direction)
    (parameter : T.Parameter) (regime : T.Regime) : Prop :=
  framework.regularAffineParameterAt congruence direction
      (framework.affineParameterValue parameter) regime ∧
    framework.nullAreaSquareRootFirstAffineDerivativeValueAt profile
      (framework.affineParameterValue parameter) < 0

def nonpositiveAreaSecondVariationTowardAt
    (framework : CollapseFramework T) (profile : T.Profile)
    (congruence : T.Congruence) (direction : T.Direction) (regime : T.Regime) : Prop :=
  ∀ parameter, framework.regularAffineParameterAt congruence direction parameter regime →
    framework.nullAreaSquareRootSecondAffineDerivativeValueAt profile parameter ≤ 0

/-- The product A^(1/2) rho whose affine derivative is the middle member
of Penrose's p. 59 equality chain. -/
noncomputable def areaRootTimesConvergenceValueAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (direction : T.Direction) (affineParameter : ℝ) : ℝ :=
  framework.nullAreaSquareRootValueAt profile affineParameter *
    framework.convergenceValueAt congruence direction affineParameter

/-- Affine derivative of A^(1/2) rho in the printed equality chain. -/
noncomputable def areaRootTimesConvergenceFirstAffineDerivativeValueAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (direction : T.Direction) (affineParameter : ℝ) : ℝ :=
  deriv
    (framework.areaRootTimesConvergenceValueAt
      profile congruence direction)
    affineParameter

/-- Penrose's Phi = -1/2 R_{mu nu} l^mu l^nu, kept as the actual
Ricci-contraction value rather than an untyped sign label. -/
noncomputable def nullRicciFocusingValueAt
    (framework : CollapseFramework T)
    (congruence : T.Congruence) (spacetime : T.Spacetime)
    (affineParameter : ℝ) (regime : T.Regime) : ℝ :=
  -(1 / 2 : ℝ) *
    framework.nullRicciContractionValueAt
      congruence spacetime affineParameter regime

/-- Regularity needed for Penrose's displayed affine derivatives to denote
actual derivatives on the nonsingular generator segment before a caustic. -/
def PrintedOpticalScalarRegularityAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (direction : T.Direction) (regime : T.Regime) : Prop :=
  ∀ affineParameter,
    framework.regularAffineParameterAt
        congruence direction affineParameter regime →
      DifferentiableAt ℝ
          (framework.nullAreaSquareRootValueAt profile)
          affineParameter ∧
        DifferentiableAt ℝ
            (fun affineParameter' =>
              framework.nullAreaSquareRootFirstAffineDerivativeValueAt
                profile affineParameter')
            affineParameter ∧
          DifferentiableAt ℝ
            (framework.areaRootTimesConvergenceValueAt
              profile congruence direction)
            affineParameter

/--
Original journal p. 59: along each regular future null generator,

[(A^(1/2))']' = -(A^(1/2) rho)' =
  -A^(1/2) (|sigma|^2 + Phi) <= 0,

with Phi = -1/2 R_{mu nu} l^mu l^nu >= 0; trappedness gives rho > 0
at the initial surface. The area/convergence transport relation
(A^(1/2))' = -A^(1/2) rho fixes the first derivative as well: the printed
second-order chain alone would leave an arbitrary integration constant.
This raw calculation supplies the derivative equalities, shear and Ricci
signs, and regular domain. Nonpositive second variation and positive initial
convergence are derived separately; neither is an independent calculation input.
The optical equation itself remains an explicit imported calculation.
-/
def PrintedOpticalScalarEvolutionAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (direction : T.Direction) (initialParameter : T.Parameter)
    (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  framework.PrintedOpticalScalarRegularityAt
      profile congruence direction regime ∧
    (∀ affineParameter,
      framework.regularAffineParameterAt
          congruence direction affineParameter regime →
        0 <
            framework.nullCrossSectionalAreaValueAt
              profile affineParameter ∧
          framework.nullAreaSquareRootSecondAffineDerivativeValueAt
              profile affineParameter =
            -framework.areaRootTimesConvergenceFirstAffineDerivativeValueAt
              profile congruence direction affineParameter ∧
          -framework.areaRootTimesConvergenceFirstAffineDerivativeValueAt
              profile congruence direction affineParameter =
            -(framework.nullAreaSquareRootValueAt profile affineParameter *
                (framework.shearModulusSquaredValueAt
                    congruence spacetime affineParameter regime +
                  framework.nullRicciFocusingValueAt
                    congruence spacetime affineParameter regime)) ∧
          0 ≤
              framework.shearModulusSquaredValueAt
                congruence spacetime affineParameter regime ∧
          0 ≤
              framework.nullRicciFocusingValueAt
                congruence spacetime affineParameter regime ∧
          framework.nullAreaSquareRootFirstAffineDerivativeValueAt
                profile affineParameter =
              -framework.areaRootTimesConvergenceValueAt
                profile congruence direction affineParameter) ∧
      framework.regularAffineParameterAt
        congruence direction
          (framework.affineParameterValue initialParameter) regime

/-- The printed focusing statement combines optical evolution with the
positive initial convergence derived from the actual trapped surface. -/
def PrintedOpticalScalarFocusingFormulaAt
    (framework : CollapseFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (direction : T.Direction) (initialParameter : T.Parameter)
    (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  framework.PrintedOpticalScalarEvolutionAt
      profile congruence direction initialParameter spacetime regime ∧
    0 < framework.convergenceValueAt congruence direction
      (framework.affineParameterValue initialParameter)

def AllNormalPrintedOpticalScalarFocusingFormulasAt (framework : CollapseFramework T) : Prop :=
  ∀ (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool),
    framework.PrintedOpticalScalarFocusingFormulaAt (framework.normalAreaProfile point family)
      (framework.normalCongruence point family) framework.futureDirection framework.initialAffineParameter
      framework.selectedSpacetime framework.selectedRegime

theorem optical_equations_and_source_signs_give_nonpositive_second_variation
    (framework : CollapseFramework T) (profile : T.Profile)
    (congruence : T.Congruence) (direction : T.Direction)
    (initialParameter : T.Parameter) (spacetime : T.Spacetime) (regime : T.Regime)
    (evolution : framework.PrintedOpticalScalarEvolutionAt
      profile congruence direction initialParameter spacetime regime) :
    framework.nonpositiveAreaSecondVariationTowardAt profile congruence direction regime := by
  intro parameter regular
  obtain ⟨_positive, firstEquality, secondEquality, shear, ricci, _transport⟩ :=
    evolution.2.1 parameter regular
  rw [firstEquality, secondEquality]
  exact neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg shear ricci))

theorem printed_optical_formula_implies_initial_contraction
    (framework : CollapseFramework T) (profile : T.Profile)
    (congruence : T.Congruence) (direction : T.Direction)
    (initialParameter : T.Parameter) (spacetime : T.Spacetime) (regime : T.Regime)
    (formula : framework.PrintedOpticalScalarFocusingFormulaAt
      profile congruence direction initialParameter spacetime regime) :
    framework.initialNullExpansionNegativeAt profile congruence direction initialParameter regime := by
  refine ⟨formula.1.2.2, ?_⟩
  obtain ⟨areaPositive, _, _, _, _, transport⟩ :=
    formula.1.2.1 (framework.affineParameterValue initialParameter) formula.1.2.2
  rw [transport]
  exact neg_neg_of_pos (mul_pos (Real.sqrt_pos.mpr areaPositive) formula.2)

theorem printed_optical_formula_implies_nonpositive_second_variation
    (framework : CollapseFramework T) (profile : T.Profile)
    (congruence : T.Congruence) (direction : T.Direction)
    (initialParameter : T.Parameter) (spacetime : T.Spacetime) (regime : T.Regime)
    (formula : framework.PrintedOpticalScalarFocusingFormulaAt
      profile congruence direction initialParameter spacetime regime) :
    framework.nonpositiveAreaSecondVariationTowardAt profile congruence direction regime :=
  framework.optical_equations_and_source_signs_give_nonpositive_second_variation
    profile congruence direction initialParameter spacetime regime formula.1

/-- Mathematical continuation through the focusing bound, with optical
regularity required only before area collapse. This is not inferred merely
from the name of a geodesic-completeness predicate. -/
def ActualNormalAreaContinuationToFocusingBoundAt (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool) : Prop :=
  let initial := framework.affineParameterValue framework.initialAffineParameter
  let convergence := framework.convergenceValueAt (framework.normalCongruence point family)
    framework.futureDirection initial
  let terminal := initial + 1 / convergence
  ContinuousOn (framework.nullAreaSquareRootValueAt (framework.normalAreaProfile point family))
      (Set.Icc initial terminal) ∧
    (∀ parameter ∈ Set.Icc initial terminal,
      0 ≤ framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family) parameter) ∧
      ∀ parameter ∈ Set.Ioo initial terminal,
        0 < framework.nullAreaSquareRootValueAt (framework.normalAreaProfile point family) parameter →
          framework.regularAffineParameterAt (framework.normalCongruence point family)
            framework.futureDirection parameter framework.selectedRegime

def ActualNullAreaContinuationToFocusingBound (framework : CollapseFramework T) : Prop :=
  framework.ActualNormalAreaContinuationToFocusingBoundAt framework.selectedSurfacePoint framework.selectedNullFamily

def validityContext
    (framework : CollapseFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.validAt

def toTrappedSurfaceIncompletenessContext
    (framework : CollapseFramework T) :
    TrappedSurfaceIncompletenessContext
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime where
  selectedDescription := framework.collapseDescription
  selectedSpacetime := framework.selectedSpacetime
  selectedCauchy := framework.initialCauchySurface
  selectedSurface := framework.selectedTrappedSurface
  selectedBoundary := framework.futureCausalBoundary
  selectedDirection := framework.futureDirection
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

def incompletenessModel
    (framework : CollapseFramework T) :
    TrappedSurfaceIncompletenessCalculationModel
      T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
        T.Direction T.Regime :=
  framework.toTrappedSurfaceIncompletenessContext.calculationModel

theorem incompleteness_model_retains_paper_semantics
    (framework : CollapseFramework T) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.SelectedTrappedSurfaceIncompletenessSemanticsAt
        framework.incompletenessModel :=
  rfl

def toTrappedSurfaceStabilityContext
    (framework : CollapseFramework T) :
    TrappedSurfaceStabilityContext
      T.Description T.CollapseModel T.Spacetime T.Surface T.Direction
        T.Regime where
  selectedDescription := framework.collapseDescription
  selectedReferenceConfiguration := framework.sphericalReference
  selectedTargetConfiguration := framework.nonsphericalCollapse
  selectedReferenceSpacetime := framework.sphericalReferenceSpacetime
  selectedTargetSpacetime := framework.selectedSpacetime
  selectedReferenceSurface := framework.sphericalReferenceTrappedSurface
  selectedTargetSurface := framework.selectedTrappedSurface
  selectedDirection := framework.futureDirection
  selectedRegime := framework.selectedRegime
  validity := framework.validityContext
  configurationRealizedBy := framework.collapseModelRealizedBy
  closedSpacelikeSurfaceIn := framework.closedSpacelikeSurfaceIn
  trappedToward := framework.trappedToward
  controlledDepartureFrom :=
    framework.deviationsFromSphericalSymmetryControlled

def toCongruenceFocusingContext
    (framework : CollapseFramework T) :
    CongruenceFocusingContext
      T.Description T.Congruence T.Surface T.Profile T.Direction
        T.Parameter T.Regime where
  selectedDescription := framework.collapseDescription
  selectedCongruence := framework.orthogonalFutureNullCongruence
  selectedInitialSection := framework.selectedTrappedSurface
  selectedTransverseProfile := framework.nullCrossSectionalArea
  selectedDirection := framework.futureDirection
  selectedInitialParameter := framework.initialAffineParameter
  selectedFocusParameter := framework.causticAffineParameter
  selectedRegime := framework.selectedRegime
  validity := framework.validityContext
  congruenceInDescriptionAt := fun congruence _description regime =>
    framework.nullCongruenceInSpacetimeAt
      congruence framework.selectedSpacetime regime
  sectionOfCongruenceAt := framework.surfaceIsCongruenceSectionAt
  profileRepresentsTransverseSizeAt :=
    framework.profileRepresentsNullCrossSectionalAreaAt
  profilePositiveAt := framework.profilePositiveAt
  initiallyContractingTowardAt :=
    framework.initialNullExpansionNegativeAt
  nonpositiveSecondVariationTowardAt :=
    framework.nonpositiveAreaSecondVariationTowardAt
  finiteParameterSeparationToward :=
    framework.finiteAffineParameterSeparationToward
  profileVanishesAt := framework.profileVanishesAt
  congruenceFocusesAt := framework.congruenceFocusesAt

def focusingModel
    (framework : CollapseFramework T) :
    CongruenceFocusingModel
      T.Description T.Congruence T.Surface T.Profile T.Direction
        T.Parameter T.Regime :=
  framework.toCongruenceFocusingContext.selectedModel

theorem focusing_model_retains_paper_semantics
    (framework : CollapseFramework T) :
    framework.toCongruenceFocusingContext
      |>.SelectedCongruenceFocusingSemanticsAt
        framework.focusingModel :=
  rfl

def toCongruenceFocusingInterpretation
    (framework : CollapseFramework T) :
    CongruenceFocusingInterpretation
      PenroseFocusingTheory PenroseFocusingWorld
        T.Description T.Congruence T.Surface T.Profile T.Direction
          T.Parameter T.Regime where
  theoryUsesFocusingModel := fun theory model =>
    theory = .nullOpticalScalarTheory ∧
      model = framework.focusingModel ∧
        framework.nullCongruenceGeodesicTowardAt
            framework.orthogonalFutureNullCongruence
              framework.futureDirection framework.selectedSpacetime
                framework.selectedRegime
  focusingModelRepresentsWorld := fun model world =>
    model = framework.focusingModel ∧
      world = .selectedTrappedSurfaceNullCongruence ∧
        framework.nullCongruenceInSpacetimeAt
            framework.orthogonalFutureNullCongruence
              framework.selectedSpacetime framework.selectedRegime ∧
          framework.congruenceOrthogonalToSurfaceTowardAt
              framework.orthogonalFutureNullCongruence
                framework.selectedTrappedSurface framework.futureDirection
                  framework.selectedSpacetime framework.selectedRegime ∧
            framework.profileRepresentsNullCrossSectionalAreaAt
              framework.nullCrossSectionalArea
                framework.selectedTrappedSurface
                  framework.orthogonalFutureNullCongruence
                    framework.initialAffineParameter framework.selectedRegime
  theoryClaim := fun _ model claim =>
    framework.toCongruenceFocusingContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toCongruenceFocusingContext.ClaimHoldsAt model claim

/--
Penrose's interpretation distinguishes the trapped-surface reductio, the
gravitational collapse theory using it, and the selected nonspherical
collapse situation.

Primary-source anchors: journal p. 58 for the field-equation-controlled
collapse and trapped-surface construction; pp. 58-59 for the regular global
spacetime assumptions and future-directed incompleteness route.
-/
def toTrappedSurfaceIncompletenessInterpretation
    (framework : CollapseFramework T) :
    TrappedSurfaceIncompletenessInterpretation
      PenroseIncompletenessTheory PenroseIncompletenessWorld
        T.Description T.Spacetime T.Hypersurface T.Surface T.Boundary
          T.Direction T.Regime where
  theoryUsesIncompletenessModel := fun theory model =>
    theory = .trappedSurfaceCollapseTheory ∧
      model = framework.incompletenessModel ∧
        framework.equationsGovernMatter
            framework.selectedEquations framework.selectedMatter
              framework.selectedSpacetime framework.selectedRegime ∧
          framework.localEnergyNonnegative
              framework.selectedMatter framework.selectedSpacetime
                framework.selectedRegime ∧
            framework.criticalCollapseConditionReached
                framework.nonsphericalCollapse framework.selectedSpacetime
                  framework.selectedRegime ∧
              framework.trappedSurfaceConstructionCalculated
                framework.nonsphericalCollapse framework.selectedTrappedSurface
                  framework.selectedSpacetime framework.selectedRegime
  incompletenessModelRepresentsWorld := fun model world =>
    model = framework.incompletenessModel ∧
      world = .selectedCriticalNonsphericalCollapse ∧
        framework.nonsingularLorentzian
            framework.selectedSpacetime framework.selectedRegime ∧
          framework.timeOriented
              framework.selectedSpacetime framework.selectedRegime ∧
            framework.cauchyHypersurfaceIn
                framework.initialCauchySurface framework.selectedSpacetime
                  framework.selectedRegime ∧
              framework.hypersurfaceNoncompact
                  framework.initialCauchySurface ∧
                framework.closedSpacelikeSurfaceIn
                    framework.selectedTrappedSurface framework.selectedSpacetime
                      framework.selectedRegime ∧
                  framework.trappedToward
                    framework.selectedTrappedSurface framework.futureDirection
                      framework.selectedSpacetime framework.selectedRegime
  theoryClaim := fun _ model claim =>
    framework.toTrappedSurfaceIncompletenessContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toTrappedSurfaceIncompletenessContext.ClaimHoldsAt model claim

def SymmetryMotivationSetup
    (framework : CollapseFramework T) : Prop :=
  framework.exactSphericalCollapseModel framework.sphericalReference ∧
    framework.assumesHighSymmetry framework.sphericalReference ∧
    ¬framework.includesGravitationalRadiation framework.sphericalReference ∧
    framework.qualitativelyResemblesReference
      framework.nonsphericalCollapse framework.sphericalReference
        framework.selectedRegime

def SymmetryScopeAssessment
    (framework : CollapseFramework T) : Prop :=
  framework.SymmetryMotivationSetup →
    ¬framework.settlesGenericNonsymmetricCollapse
      framework.sphericalReference

theorem symmetric_exact_solutions_do_not_settle_generic_collapse
    (framework : CollapseFramework T)
    (setup : framework.SymmetryMotivationSetup)
    (assessment : framework.SymmetryScopeAssessment) :
    ¬framework.settlesGenericNonsymmetricCollapse
      framework.sphericalReference :=
  assessment setup

def CollapseAndMatterSetup
    (framework : CollapseFramework T) : Prop :=
  framework.validAt
      framework.collapseDescription framework.selectedRegime ∧
    framework.equationsGovernMatter
      framework.selectedEquations framework.selectedMatter
        framework.selectedSpacetime framework.selectedRegime ∧
    framework.equationsOfStateGovern
      framework.selectedMatter framework.selectedSpacetime
        framework.selectedRegime ∧
    framework.localEnergyNonnegative
      framework.selectedMatter framework.selectedSpacetime
        framework.selectedRegime ∧
    framework.criticalCollapseConditionReached
      framework.nonsphericalCollapse framework.selectedSpacetime
        framework.selectedRegime ∧
    framework.deviationsFromSphericalSymmetryControlled
      framework.nonsphericalCollapse framework.sphericalReference
        framework.selectedRegime ∧
    framework.collapseModelRealizedBy
      framework.nonsphericalCollapse framework.selectedSpacetime
        framework.selectedRegime

/-- The source calculation supplies a represented regular target and a
strict relative bound on both actual expansions, not target trappedness. -/
def ControlledNonsphericalAreaDepartureAt (framework : CollapseFramework T) : Prop :=
  framework.sphericalReferenceData.PhysicalAt ∧
    framework.sphericalReferenceData.InsideReferenceRadiusAt ∧
    framework.trappedSurfaceGeometryRepresentsAt framework.trappedSurfaceNullGeometryReadout
      framework.selectedTrappedSurface framework.selectedSpacetime framework.futureDirection framework.selectedRegime ∧
    framework.trappedSurfaceNullGeometryReadout.RegularFutureGeometryAt ∧
      SchwarzschildReference.ControlledAreaDepartureAt framework.sphericalReferenceData
        framework.trappedSurfaceNullGeometryReadout

theorem controlled_nonspherical_area_data_derives_selected_trapping
    (framework : CollapseFramework T) (data : framework.ControlledNonsphericalAreaDepartureAt) :
    framework.SelectedFutureTrappedSurfaceGeometryAt :=
  ⟨data.2.2.1, SchwarzschildReference.controlled_area_departure_preserves_both_future_null_families
    framework.sphericalReferenceData data.1 data.2.1
    framework.trappedSurfaceNullGeometryReadout data.2.2.2.1 data.2.2.2.2⟩

def TrappedSurfaceConstruction
    (framework : CollapseFramework T) : Prop :=
  framework.CollapseAndMatterSetup →
    framework.trappedSurfaceConstructionCalculated
        framework.nonsphericalCollapse framework.selectedTrappedSurface
          framework.selectedSpacetime framework.selectedRegime ∧
      framework.nullEnergyCondition
          framework.selectedSpacetime framework.selectedRegime ∧
        framework.ControlledNonsphericalAreaDepartureAt

theorem critical_nonspherical_collapse_produces_a_future_trapped_surface
    (framework : CollapseFramework T)
    (setup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.trappedSurfaceConstructionCalculated
        framework.nonsphericalCollapse framework.selectedTrappedSurface
          framework.selectedSpacetime framework.selectedRegime ∧
      framework.closedSpacelikeSurfaceIn
        framework.selectedTrappedSurface framework.selectedSpacetime
          framework.selectedRegime ∧
      framework.trappedToward
        framework.selectedTrappedSurface framework.futureDirection
          framework.selectedSpacetime framework.selectedRegime ∧
      framework.nullEnergyCondition
          framework.selectedSpacetime framework.selectedRegime ∧
        framework.SelectedFutureTrappedSurfaceGeometryAt := by
  obtain ⟨constructed, energy, controlled⟩ := calculation setup
  have geometry := framework.controlled_nonspherical_area_data_derives_selected_trapping controlled
  obtain ⟨closed, trapped⟩ :=
    framework.selected_geometry_establishes_both_shared_trapping_predicates geometry
  exact ⟨constructed, closed, trapped, energy, geometry⟩

theorem trapped_surface_construction_retains_both_future_null_expansions
    (framework : CollapseFramework T)
    (setup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.SelectedFutureTrappedSurfaceGeometryAt :=
  framework.controlled_nonspherical_area_data_derives_selected_trapping (calculation setup).2.2

def stabilityCalculationModel
    (framework : CollapseFramework T) :
    TrappedSurfaceStabilityCalculationModel
      T.Description T.CollapseModel T.Spacetime T.Surface T.Direction
        T.Regime :=
  framework.toTrappedSurfaceStabilityContext.calculationModel

theorem stability_model_retains_paper_semantics
    (framework : CollapseFramework T) :
    framework.toTrappedSurfaceStabilityContext
      |>.SelectedTrappedSurfaceStabilitySemanticsAt
        framework.stabilityCalculationModel :=
  rfl

def SphericalReferenceTrappedSurfaceSetup
    (framework : CollapseFramework T) : Prop :=
  framework.exactSphericalCollapseModel framework.sphericalReference ∧
    framework.validAt framework.collapseDescription framework.selectedRegime ∧
    framework.collapseModelRealizedBy framework.sphericalReference
      framework.sphericalReferenceSpacetime framework.selectedRegime ∧
    framework.sphericalReferenceData.PhysicalAt ∧
    framework.sphericalReferenceData.InsideReferenceRadiusAt ∧
    framework.surfaceGeometryAt framework.sphericalReferenceTrappedSurface
      framework.sphericalReferenceSpacetime framework.selectedRegime =
        framework.sphericalReferenceData.toSurfaceGeometry ∧
    framework.trappedSurfaceGeometryRepresentsAt
      (framework.surfaceGeometryAt framework.sphericalReferenceTrappedSurface
        framework.sphericalReferenceSpacetime framework.selectedRegime)
      framework.sphericalReferenceTrappedSurface framework.sphericalReferenceSpacetime
      framework.futureDirection framework.selectedRegime

theorem spherical_metric_reference_realizes_shared_trapped_surface_setup
    (framework : CollapseFramework T) (reference : framework.SphericalReferenceTrappedSurfaceSetup) :
    framework.toTrappedSurfaceStabilityContext.ReferenceTrappedSurfaceSetupAt
      framework.stabilityCalculationModel := by
  obtain ⟨_spherical, valid, realized, physical, inside, same, represents⟩ := reference
  have geometry :
      (framework.surfaceGeometryAt framework.sphericalReferenceTrappedSurface
        framework.sphericalReferenceSpacetime framework.selectedRegime).SourceGeometryAt := by
    rw [same]
    exact (SchwarzschildReference.the_reference_surface_is_future_trapped_exactly_inside_two_mass
      framework.sphericalReferenceData physical.2).mpr inside
  exact ⟨rfl, valid, realized, ⟨represents, geometry.1⟩, rfl, geometry.2⟩

/--
Raw source premises for Penrose's stability explanation. They retain the
spherical reference, controlled nonspherical collapse setup, and
trapped-surface construction, but no shared established stability endpoint or
downstream incompleteness result.
-/
def penroseTrappedSurfaceStabilityDerivationObtains
    (framework : CollapseFramework T) :
    PenroseTrappedSurfaceStabilityDerivation -> Prop
  | .controlledNonsphericalCollapseConstruction =>
      framework.SphericalReferenceTrappedSurfaceSetup ∧
        framework.CollapseAndMatterSetup ∧
          framework.TrappedSurfaceConstruction

theorem collapse_setup_realizes_shared_controlled_target
    (framework : CollapseFramework T)
    (setup : framework.CollapseAndMatterSetup) :
    framework.toTrappedSurfaceStabilityContext
      |>.ControlledTargetSetupAt
        framework.stabilityCalculationModel := by
  rcases setup with
    ⟨_valid, _equations, _equationOfState, _localEnergy, _critical,
      controlled, targetRealization⟩
  exact ⟨rfl, targetRealization, controlled⟩

theorem penrose_inputs_realize_selected_stability_setup
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup) :
    framework.toTrappedSurfaceStabilityContext
      |>.SelectedTrappedSurfaceStabilitySetupAt
        framework.stabilityCalculationModel := by
  have target :=
    framework.collapse_setup_realizes_shared_controlled_target collapseSetup
  have source := framework.spherical_metric_reference_realizes_shared_trapped_surface_setup reference
  exact ⟨source.1, source.2, target.2⟩

theorem trapped_surface_construction_realizes_shared_stability_calculation
    (framework : CollapseFramework T)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.StabilityCalculationAt
        framework.stabilityCalculationModel := by
  intro _reference _target
  have result :=
    framework.critical_nonspherical_collapse_produces_a_future_trapped_surface collapseSetup calculation
  exact ⟨result.2.1, result.2.2.1⟩

theorem penrose_inputs_make_shared_stability_route_applicable
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.TrappedSurfaceStabilityRouteApplicableAt
        framework.stabilityCalculationModel :=
  framework.toTrappedSurfaceStabilityContext
    |>.setup_and_stability_calculation_make_route_applicable
      (framework.spherical_metric_reference_realizes_shared_trapped_surface_setup reference)
      (framework.collapse_setup_realizes_shared_controlled_target
        collapseSetup)
      (framework
        |>.trapped_surface_construction_realizes_shared_stability_calculation
          collapseSetup calculation)

/--
Penrose's raw reference, collapse, and construction inputs realize the
ordinary shared structural stability explanation without consuming an
established endpoint.
-/
theorem
    penrose_inputs_realize_structural_trapped_surface_stability_explanation
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.DirectStructuralTrappedSurfaceStabilityExplanationAt
        framework.stabilityCalculationModel :=
  framework.toTrappedSurfaceStabilityContext
    |>.applicable_route_realizes_structural_trapped_surface_stability_explanation
      (framework.penrose_inputs_make_shared_stability_route_applicable
        reference collapseSetup calculation)

/--
The typed Penrose source reconstructs the raw shared stability route rather
than storing an established endpoint or ordinary explanation.
-/
theorem
    penrose_stability_source_derivation_makes_shared_route_applicable
    (framework : CollapseFramework T)
    (source :
      framework.penroseTrappedSurfaceStabilityDerivationObtains
        .controlledNonsphericalCollapseConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.TrappedSurfaceStabilityRouteApplicableAt
        framework.stabilityCalculationModel := by
  rcases source with ⟨reference, collapseSetup, calculation⟩
  exact
    framework.penrose_inputs_make_shared_stability_route_applicable
      reference collapseSetup calculation

/--
Penrose's typed controlled-collapse derivation realizes the source-sensitive
shared stability explanation without consuming the ordinary explanation or
the downstream incompleteness composition.
-/
theorem
    controlled_nonspherical_collapse_source_inputs_realize_source_structural_trapped_surface_stability_explanation
    (framework : CollapseFramework T)
    (source :
      framework.penroseTrappedSurfaceStabilityDerivationObtains
        .controlledNonsphericalCollapseConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
        framework.stabilityCalculationModel
          .controlledNonsphericalCollapseConstruction
            framework.penroseTrappedSurfaceStabilityDerivationObtains :=
  framework.toTrappedSurfaceStabilityContext
    |>.source_derivation_and_applicable_route_realize_source_structural_trapped_surface_stability_explanation
      framework.stabilityCalculationModel
      .controlledNonsphericalCollapseConstruction
      framework.penroseTrappedSurfaceStabilityDerivationObtains source
      (framework
        |>.penrose_stability_source_derivation_makes_shared_route_applicable
          source)

theorem controlled_nonspherical_collapse_realizes_shared_trapped_surface_stability
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.EstablishedTrappedSurfaceStabilityAt
        framework.stabilityCalculationModel :=
  framework.toTrappedSurfaceStabilityContext
    |>.applicable_route_establishes_trapped_surface_stability
      (framework.penrose_inputs_make_shared_stability_route_applicable
        reference collapseSetup calculation)

theorem controlled_nonspherical_collapse_exhibits_nonvacuous_shared_trapped_surface_stability
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.stabilityCalculationModel
      |>.NonvacuousTrappedSurfaceStabilityAt :=
  framework.toTrappedSurfaceStabilityContext
    |>.established_stability_exhibits_nonvacuous_trapped_surface_stability
      (framework
        |>.controlled_nonspherical_collapse_realizes_shared_trapped_surface_stability
          reference collapseSetup calculation)

inductive PenroseStabilityTheory where
  | controlledNonsphericalCollapse
deriving DecidableEq

inductive PenroseStabilityWorld where
  | selectedControlledCollapse
deriving DecidableEq

def PenroseStabilityModelMatches
    (framework : CollapseFramework T)
    (model :
      TrappedSurfaceStabilityCalculationModel
        T.Description T.CollapseModel T.Spacetime T.Surface T.Direction
          T.Regime) : Prop :=
  model = framework.stabilityCalculationModel

def toTrappedSurfaceStabilityInterpretation
    (framework : CollapseFramework T) :
    TrappedSurfaceStabilityInterpretation
      PenroseStabilityTheory PenroseStabilityWorld
        T.Description T.CollapseModel T.Spacetime T.Surface T.Direction
          T.Regime where
  theoryUsesStabilityModel := fun theory model =>
    theory = .controlledNonsphericalCollapse ∧
      framework.PenroseStabilityModelMatches model ∧
        framework.CollapseAndMatterSetup ∧
          framework.exactSphericalCollapseModel framework.sphericalReference
  stabilityModelRepresentsWorld := fun model world =>
    world = .selectedControlledCollapse ∧
      framework.PenroseStabilityModelMatches model ∧
        framework.SphericalReferenceTrappedSurfaceSetup ∧
          framework.CollapseAndMatterSetup
  theoryClaim := fun _ model claim =>
    framework.toTrappedSurfaceStabilityContext
      |>.StabilityClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toTrappedSurfaceStabilityContext
      |>.StabilityClaimHoldsAt model claim

theorem penrose_stability_model_inputs_establish_theory_model_grounding
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup) :
    framework.toTrappedSurfaceStabilityContext
      |>.TheoryModelGroundingAt
        framework.toTrappedSurfaceStabilityInterpretation
          .controlledNonsphericalCollapse .selectedControlledCollapse
            framework.stabilityCalculationModel := by
  have modelMatches :
      framework.PenroseStabilityModelMatches
        framework.stabilityCalculationModel :=
    rfl
  have theoryUse :
      framework.toTrappedSurfaceStabilityInterpretation
        |>.theoryUsesStabilityModel
          .controlledNonsphericalCollapse
            framework.stabilityCalculationModel :=
    ⟨rfl, modelMatches, collapseSetup, reference.1⟩
  have representation :
      framework.toTrappedSurfaceStabilityInterpretation
        |>.stabilityModelRepresentsWorld
          framework.stabilityCalculationModel .selectedControlledCollapse :=
    ⟨rfl, modelMatches, reference, collapseSetup⟩
  exact
    framework.toTrappedSurfaceStabilityContext
      |>.theory_model_inputs_establish_grounding
        framework.toTrappedSurfaceStabilityInterpretation
        (framework.penrose_inputs_realize_selected_stability_setup
          reference collapseSetup)
        theoryUse representation
        (by intro _ conclusion; exact conclusion)
        (by intro _ conclusion; exact conclusion)

theorem controlled_nonspherical_collapse_establishes_grounded_stability
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (calculation : framework.TrappedSurfaceConstruction) :
    framework.toTrappedSurfaceStabilityContext
      |>.TheoryModelGroundedTrappedSurfaceStabilityAt
        framework.toTrappedSurfaceStabilityInterpretation
          .controlledNonsphericalCollapse .selectedControlledCollapse
            framework.stabilityCalculationModel := by
  have established :=
    framework
      |>.controlled_nonspherical_collapse_realizes_shared_trapped_surface_stability
        reference collapseSetup calculation
  exact
    framework.toTrappedSurfaceStabilityContext
      |>.established_stability_and_grounding_establish_grounded_stability
        established
        (framework
          |>.penrose_stability_model_inputs_establish_theory_model_grounding
            reference collapseSetup)

theorem grounded_penrose_stability_transfers_every_shared_claim
    (framework : CollapseFramework T)
    (grounded :
      framework.toTrappedSurfaceStabilityContext
        |>.TheoryModelGroundedTrappedSurfaceStabilityAt
          framework.toTrappedSurfaceStabilityInterpretation
          .controlledNonsphericalCollapse .selectedControlledCollapse
          framework.stabilityCalculationModel) :
    ∀ claim : TrappedSurfaceStabilityClaim,
      (framework.toTrappedSurfaceStabilityContext.toTheoryModelContext
        framework.toTrappedSurfaceStabilityInterpretation
        |>.theoryEntails
          (TrappedSurfaceStabilityContext.stabilityTheoryAt
            PenroseStabilityTheory.controlledNonsphericalCollapse
            framework.stabilityCalculationModel)
          claim ()) ∧
        (framework.toTrappedSurfaceStabilityContext.toTheoryModelContext
          framework.toTrappedSurfaceStabilityInterpretation
          |>.trueIn
            (TrappedSurfaceStabilityContext.stabilityWorldAt
              PenroseStabilityWorld.selectedControlledCollapse
              framework.stabilityCalculationModel)
            claim ()) :=
  framework.toTrappedSurfaceStabilityContext
    |>.grounded_stability_transfers_all_claims grounded

def GlobalCausalSetup
    (framework : CollapseFramework T) : Prop :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.GlobalCausalSetupAt
      framework.incompletenessModel

def FutureTrappedSurfaceSetup
    (framework : CollapseFramework T) : Prop :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.TrappedSurfaceSetupAt
      framework.incompletenessModel

theorem shared_trapped_setup_retains_the_actual_selected_surface_geometry
    (framework : CollapseFramework T) (trapped : framework.FutureTrappedSurfaceSetup) :
    framework.SelectedFutureTrappedSurfaceGeometryAt :=
  ⟨trapped.2.1.1, trapped.2.1.2, trapped.2.2.2⟩

def SharedCongruenceSetup
    (framework : CollapseFramework T) : Prop :=
  framework.toCongruenceFocusingContext.CongruenceSetupAt
    framework.focusingModel

def SharedFocusingEvolution
    (framework : CollapseFramework T) : Prop :=
  framework.toCongruenceFocusingContext.FocusingEvolutionAt
    framework.focusingModel

def SharedFiniteCollapseCalculation
    (framework : CollapseFramework T) : Prop :=
  framework.toCongruenceFocusingContext
    |>.FiniteParameterCollapseCalculationAt
      framework.focusingModel

def SharedCollapseInterpretation
    (framework : CollapseFramework T) : Prop :=
  framework.toCongruenceFocusingContext.CollapseInterpretationAt
    framework.focusingModel

/--
The trapped surface selects future-directed orthogonal null generators and a
positive cross-sectional area profile at the initial affine parameter.
-/
def OrthogonalNullCongruenceSetupCalculation
    (framework : CollapseFramework T) : Prop :=
  ∀ (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool),
    framework.FutureTrappedSurfaceSetup →
    framework.nullCongruenceInSpacetimeAt
        (framework.normalCongruence point family)
          framework.selectedSpacetime framework.selectedRegime ∧
      framework.nullCongruenceGeodesicTowardAt
          (framework.normalCongruence point family)
            framework.futureDirection framework.selectedSpacetime
              framework.selectedRegime ∧
        framework.congruenceOrthogonalToSurfaceTowardAt
            (framework.normalCongruence point family)
              framework.selectedTrappedSurface framework.futureDirection
                framework.selectedSpacetime framework.selectedRegime ∧
          framework.surfaceIsCongruenceSectionAt
              framework.selectedTrappedSurface
                (framework.normalCongruence point family)
                  framework.initialAffineParameter
                    framework.selectedRegime ∧
            framework.profileRepresentsNullCrossSectionalAreaAt
                (framework.normalAreaProfile point family)
                  framework.selectedTrappedSurface
                    (framework.normalCongruence point family)
                      framework.initialAffineParameter
                        framework.selectedRegime ∧
              framework.InitialAreaReadoutMatchesNormalProfileAt point family

/--
The local optical-scalar calculation. The null energy condition controls the
Ricci term; shear contributes with the same focusing sign; trappedness gives
initial contraction. Both shared evolution predicates are now defined by the
actual affine derivatives and derived from the source formula.
-/
def OpticalScalarEvolutionCalculation
    (framework : CollapseFramework T) : Prop :=
  ∀ (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool),
    framework.FutureTrappedSurfaceSetup →
    framework.nullEnergyCondition
        framework.selectedSpacetime framework.selectedRegime →
      framework.opticalScalarEquationCalculatedAt
          (framework.normalAreaProfile point family)
            (framework.normalCongruence point family)
              framework.selectedSpacetime framework.selectedRegime ∧
        (framework.PrintedOpticalScalarEvolutionAt
            (framework.normalAreaProfile point family)
              (framework.normalCongruence point family)
                framework.futureDirection framework.initialAffineParameter
                  framework.selectedSpacetime framework.selectedRegime ∧
          framework.InitialAreaReadoutMatchesNormalProfileAt point family) ∧
        framework.nullShearSquaredNonnegativeAt
            (framework.normalCongruence point family)
              framework.selectedSpacetime framework.selectedRegime ∧
          framework.nullEnergyConditionControlsRicciTermAt
              (framework.normalCongruence point family)
                framework.selectedSpacetime framework.selectedRegime ∧
            framework.nullRicciTermNonnegativeAt
                (framework.normalCongruence point family)
                  framework.selectedSpacetime framework.selectedRegime

/--
Under the temporary completeness hypothesis, the concave, initially
contracting area profile reaches zero at finite affine parameter.
-/
def SelectedFiniteAffineAreaCollapseCalculation
    (framework : CollapseFramework T) : Prop :=
  framework.SharedCongruenceSetup →
    framework.SharedFocusingEvolution →
      framework.nullCompleteToward
          framework.selectedSpacetime framework.futureDirection
            framework.selectedRegime →
        framework.finiteAffineParameterSeparationToward
            framework.initialAffineParameter
              framework.causticAffineParameter framework.futureDirection ∧
          framework.profileVanishesAt
            framework.nullCrossSectionalArea
              framework.orthogonalFutureNullCongruence
                framework.causticAffineParameter framework.selectedRegime

/-- Completeness also supplies analytic continuation for every actual normal
profile. This second component does not assume that any profile reaches zero. -/
def FiniteAffineAreaCollapseCalculation (framework : CollapseFramework T) : Prop :=
  framework.SelectedFiniteAffineAreaCollapseCalculation ∧
    (framework.nullCompleteToward framework.selectedSpacetime framework.futureDirection
      framework.selectedRegime ->
      ∀ (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool),
        framework.ActualNormalAreaContinuationToFocusingBoundAt point family)

def AreaCollapseCausticInterpretation
    (framework : CollapseFramework T) : Prop :=
  ∀ (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool)
    (parameter : T.Parameter),
    framework.profileVanishesAt
      (framework.normalAreaProfile point family)
        (framework.normalCongruence point family)
          parameter framework.selectedRegime →
    framework.causticEncounteredAt
        (framework.normalCongruence point family)
          framework.futureDirection parameter
            framework.selectedRegime ∧
      framework.congruenceFocusesAt
        (framework.normalCongruence point family)
          framework.futureDirection parameter
            framework.selectedRegime

/--
The source relation retains Penrose's global setup, trapped surface,
temporary completeness premise, null-congruence selection, optical-scalar
calculation, finite-affine collapse, and caustic interpretation. It contains
no focusing or incompleteness proof.
-/
def PenroseCongruenceFocusingDerivationObtains
    (framework : CollapseFramework T) :
    PenroseCongruenceFocusingDerivation → Prop
  | .trappedSurfaceOpticalScalarFiniteAffineCaustic =>
      framework.GlobalCausalSetup ∧
        framework.FutureTrappedSurfaceSetup ∧
          framework.nullCompleteToward
              framework.selectedSpacetime framework.futureDirection
                framework.selectedRegime ∧
            framework.OrthogonalNullCongruenceSetupCalculation ∧
              framework.OpticalScalarEvolutionCalculation ∧
                framework.FiniteAffineAreaCollapseCalculation ∧
                  framework.AreaCollapseCausticInterpretation

/--
Transverse regularity and the real affine-coordinate representation needed
for the whole family. This supplies neither a zero of an area curve nor a
finished family-focusing conclusion. Compactness and the indexed optical
calculation derive a common finite bound.
-/
def OrthogonalFamilyFocusingInterpretation (framework : CollapseFramework T) : Prop :=
  framework.trappedSurfaceNullGeometryReadout.ContinuousInitialConvergenceAt ∧
    ∀ parameter : Real,
      framework.affineParameterValue framework.initialAffineParameter < parameter ->
        ∃ represented : T.Parameter, framework.affineParameterValue represented = parameter

theorem penrose_inputs_realize_shared_congruence_setup
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation) :
    framework.SharedCongruenceSetup := by
  rcases selection framework.selectedSurfacePoint framework.selectedNullFamily trapped with
    ⟨inSpacetime, _geodesic, _orthogonal, selectedSection,
      represented, identification⟩
  have positive := (framework.the_selected_profile_has_the_same_positive_initial_area
    (framework.shared_trapped_setup_retains_the_actual_selected_surface_geometry trapped) identification).2
  exact
    ⟨global.2.1, inSpacetime, selectedSection, represented, positive⟩

/-- Derivative uniqueness identifies the optical rho with the convergence
computed from the represented surface, once both curves share their affine
origin and agree locally. No rho identity is supplied as an input. -/
theorem each_initial_optical_convergence_is_computed_from_its_surface_normal
    (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool)
    (geometry : framework.SelectedFutureTrappedSurfaceGeometryAt)
    (evolution : framework.PrintedOpticalScalarEvolutionAt
      (framework.normalAreaProfile point family) (framework.normalCongruence point family)
      framework.futureDirection framework.initialAffineParameter
      framework.selectedSpacetime framework.selectedRegime)
    (identification : framework.InitialAreaReadoutMatchesNormalProfileAt point family) :
    framework.convergenceValueAt (framework.normalCongruence point family) framework.futureDirection
        (framework.affineParameterValue framework.initialAffineParameter) =
      framework.trappedSurfaceNullGeometryReadout.convergenceAt
        point family := by
  have geometric :=
    framework.trappedSurfaceNullGeometryReadout.computed_convergence_is_the_actual_initial_square_root_area_transport
      geometry.2.1 point family
  have profiles : Filter.EventuallyEq
      (nhds framework.trappedSurfaceNullGeometryReadout.initialParameter)
      (framework.nullAreaSquareRootValueAt (framework.normalAreaProfile point family))
      (fun parameter => Real.sqrt (framework.trappedSurfaceNullGeometryReadout.areaAt
        point family parameter)) := by
    filter_upwards [identification.2] with parameter same
    exact congrArg Real.sqrt same.symm
  have actual := geometric.congr_of_eventuallyEq profiles
  rw [identification.1] at actual
  have regular := evolution.2.2
  obtain ⟨_positive, _first, _second, _shear, _ricci, transport⟩ :=
    evolution.2.1 (framework.affineParameterValue framework.initialAffineParameter) regular
  have optical := (evolution.1 (framework.affineParameterValue framework.initialAffineParameter) regular).1.hasDerivAt
  change HasDerivAt (framework.nullAreaSquareRootValueAt (framework.normalAreaProfile point family))
    (framework.nullAreaSquareRootFirstAffineDerivativeValueAt (framework.normalAreaProfile point family)
      (framework.affineParameterValue framework.initialAffineParameter))
    (framework.affineParameterValue framework.initialAffineParameter) at optical
  rw [transport] at optical
  have coefficients := actual.unique optical
  change -(Real.sqrt (framework.trappedSurfaceNullGeometryReadout.initialAreaAt point) *
      framework.trappedSurfaceNullGeometryReadout.convergenceAt point family) =
    -(Real.sqrt (framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family)
        (framework.affineParameterValue framework.initialAffineParameter)) *
      framework.convergenceValueAt (framework.normalCongruence point family) framework.futureDirection
        (framework.affineParameterValue framework.initialAffineParameter)) at coefficients
  rw [(framework.the_normal_profile_has_the_same_positive_initial_area point family geometry identification).1] at coefficients
  have rootPositive := Real.sqrt_pos.mpr
    (geometry.2.1.2 point).2.2.2.2.1
  exact (mul_left_cancel₀ rootPositive.ne' (neg_inj.mp coefficients)).symm

theorem the_initial_optical_convergence_is_computed_from_the_selected_surface
    (framework : CollapseFramework T)
    (geometry : framework.SelectedFutureTrappedSurfaceGeometryAt)
    (evolution : framework.PrintedOpticalScalarEvolutionAt
      framework.nullCrossSectionalArea framework.orthogonalFutureNullCongruence
      framework.futureDirection framework.initialAffineParameter
      framework.selectedSpacetime framework.selectedRegime)
    (identification : framework.InitialAreaReadoutMatchesSelectedProfileAt) :
    framework.convergenceValueAt framework.orthogonalFutureNullCongruence framework.futureDirection
        (framework.affineParameterValue framework.initialAffineParameter) =
      framework.trappedSurfaceNullGeometryReadout.convergenceAt
        framework.selectedSurfacePoint framework.selectedNullFamily :=
  framework.each_initial_optical_convergence_is_computed_from_its_surface_normal
    framework.selectedSurfacePoint framework.selectedNullFamily geometry evolution identification

/-- The checked branch retains the literal optical chain and derives initial
rho > 0 from both future families on the same represented surface. -/
theorem optical_scalar_evolution_retains_printed_focusing_formula
    (framework : CollapseFramework T)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (energy : framework.nullEnergyCondition framework.selectedSpacetime framework.selectedRegime)
    (calculation : framework.OpticalScalarEvolutionCalculation) :
    framework.PrintedOpticalScalarFocusingFormulaAt
      framework.nullCrossSectionalArea framework.orthogonalFutureNullCongruence
      framework.futureDirection framework.initialAffineParameter
      framework.selectedSpacetime framework.selectedRegime := by
  obtain ⟨_equation, ⟨evolution, identification⟩, _shear, _ricciBridge, _ricci⟩ :=
    calculation framework.selectedSurfacePoint framework.selectedNullFamily trapped energy
  have geometry := framework.shared_trapped_setup_retains_the_actual_selected_surface_geometry trapped
  refine ⟨evolution, ?_⟩
  rw [framework.the_initial_optical_convergence_is_computed_from_the_selected_surface
    geometry evolution identification]
  exact framework.trappedSurfaceNullGeometryReadout.actual_trapping_gives_positive_computed_convergence
    geometry.2 framework.selectedSurfacePoint framework.selectedNullFamily

/-- The source equality chain and initial convergence hold for every normal,
not just the named scalar example. -/
theorem optical_scalar_evolution_retains_every_normal_focusing_formula
    (framework : CollapseFramework T)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (energy : framework.nullEnergyCondition framework.selectedSpacetime framework.selectedRegime)
    (calculation : framework.OpticalScalarEvolutionCalculation) :
    framework.AllNormalPrintedOpticalScalarFocusingFormulasAt := by
  intro point family
  exact (framework.normalFrameworkAt point family framework.causticAffineParameter)
    |>.optical_scalar_evolution_retains_printed_focusing_formula trapped energy calculation

theorem optical_scalar_calculation_realizes_shared_focusing_evolution
    (framework : CollapseFramework T)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (energy : framework.nullEnergyCondition framework.selectedSpacetime framework.selectedRegime)
    (calculation : framework.OpticalScalarEvolutionCalculation) :
    framework.SharedFocusingEvolution := by
  have printed := framework.optical_scalar_evolution_retains_printed_focusing_formula trapped energy calculation
  exact
    ⟨framework.printed_optical_formula_implies_initial_contraction _ _ _ _ _ _ printed,
      framework.printed_optical_formula_implies_nonpositive_second_variation _ _ _ _ _ _ printed⟩

/-- The actual scalar caustic bound. Identifying this real zero with a selected
typed caustic, or using it in the global incompleteness argument, still needs
the paper's geometric interpretation and continuation inputs. -/
theorem actual_null_area_reaches_zero_before_inverse_convergence
    (framework : CollapseFramework T)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (energy : framework.nullEnergyCondition framework.selectedSpacetime framework.selectedRegime)
    (calculation : framework.OpticalScalarEvolutionCalculation)
    (continuation : framework.ActualNullAreaContinuationToFocusingBound) :
    ∃ parameter ∈ Set.Ioc
        (framework.affineParameterValue framework.initialAffineParameter)
        (framework.affineParameterValue framework.initialAffineParameter +
          1 / framework.convergenceValueAt framework.orthogonalFutureNullCongruence
            framework.futureDirection
            (framework.affineParameterValue framework.initialAffineParameter)),
      framework.nullCrossSectionalAreaValueAt framework.nullCrossSectionalArea parameter = 0 := by
  let scale := framework.nullAreaSquareRootValueAt framework.nullCrossSectionalArea
  let initial := framework.affineParameterValue framework.initialAffineParameter
  let convergence := framework.convergenceValueAt framework.orthogonalFutureNullCongruence
    framework.futureDirection initial
  have formula := framework.optical_scalar_evolution_retains_printed_focusing_formula
    trapped energy calculation
  have initialRegular := formula.1.2.2
  obtain ⟨areaPositive, _, _, _, _, transport⟩ := formula.1.2.1 initial initialRegular
  have derivative : HasDerivAt scale (-(scale initial * convergence)) initial := by
    have actual := (formula.1.1 initial initialRegular).1.hasDerivAt
    rw [show deriv scale initial = -(scale initial * convergence) from transport] at actual
    exact actual
  have evolution : TransverseScale.PositiveRegionEvolutionOn scale initial
      (initial + 1 / convergence) := by
    refine ⟨continuation.1, ?_⟩
    intro parameter inside positive
    have regular := continuation.2.2 parameter inside positive
    have smooth := formula.1.1 parameter regular
    have nonpositive := framework.printed_optical_formula_implies_nonpositive_second_variation
      _ _ _ _ _ _ formula parameter regular
    exact ⟨smooth.1, smooth.2.1, nonpositive⟩
  obtain ⟨parameter, member, zero⟩ :=
    TransverseScale.positive_convergence_gives_finite_zero scale initial convergence
      (Real.sqrt_pos.mpr areaPositive) formula.2 derivative evolution
  refine ⟨parameter, member, ?_⟩
  exact (Real.sqrt_eq_zero (continuation.2.1 parameter ⟨member.1.le, member.2⟩)).mp zero

/-- The same actual scalar argument is applied to each indexed normal,
without assuming a zero or extrapolating the selected example. -/
theorem each_normal_area_reaches_zero_before_its_inverse_convergence
    (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (energy : framework.nullEnergyCondition framework.selectedSpacetime framework.selectedRegime)
    (calculation : framework.OpticalScalarEvolutionCalculation)
    (continuation : framework.ActualNormalAreaContinuationToFocusingBoundAt point family) :
    ∃ parameter ∈ Set.Ioc
        (framework.affineParameterValue framework.initialAffineParameter)
        (framework.affineParameterValue framework.initialAffineParameter +
          1 / framework.convergenceValueAt (framework.normalCongruence point family)
            framework.futureDirection (framework.affineParameterValue framework.initialAffineParameter)),
      framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family) parameter = 0 := by
  exact (framework.normalFrameworkAt point family framework.causticAffineParameter)
    |>.actual_null_area_reaches_zero_before_inverse_convergence trapped energy calculation continuation

theorem complete_generator_realizes_shared_finite_collapse_calculation
    (framework : CollapseFramework T)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (calculation : framework.FiniteAffineAreaCollapseCalculation) :
    framework.SharedFiniteCollapseCalculation := by
  intro setup evolution
  exact calculation.1 setup evolution complete

theorem area_caustic_interpretation_realizes_shared_collapse_interpretation
    (framework : CollapseFramework T)
    (interpretation : framework.AreaCollapseCausticInterpretation) :
    framework.SharedCollapseInterpretation := by
  intro collapsed
  exact (interpretation framework.selectedSurfacePoint framework.selectedNullFamily
    framework.causticAffineParameter collapsed).2

/-- The original optical-scalar inputs make the shared focusing route usable. -/
theorem penrose_source_inputs_make_shared_focusing_route_applicable
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation) :
    framework.toCongruenceFocusingContext
      |>.CongruenceFocusingRouteApplicableAt framework.focusingModel := by
  have sharedSetup :=
    framework.penrose_inputs_realize_shared_congruence_setup
      global trapped selection
  have sharedEvolution :=
    framework.optical_scalar_calculation_realizes_shared_focusing_evolution
      trapped global.2.2.2.2.2.2 evolution
  have sharedCollapse :=
    framework.complete_generator_realizes_shared_finite_collapse_calculation
      complete collapse
  have sharedInterpretation :=
    framework.area_caustic_interpretation_realizes_shared_collapse_interpretation
      caustic
  exact
    framework.toCongruenceFocusingContext
      |>.setup_evolution_calculation_and_interpretation_make_route_applicable
        framework.focusing_model_retains_paper_semantics
          sharedSetup sharedEvolution sharedCollapse sharedInterpretation

/--
Penrose's trapped-surface optical-scalar inputs execute the shared route to
give the ordinary conditional finite-affine focusing explanation without
requiring paper provenance or consuming a focusing or incompleteness endpoint.
-/
theorem trapped_surface_source_inputs_realize_structural_congruence_focusing
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation) :
    framework.toCongruenceFocusingContext
      |>.DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
        framework.focusingModel := by
  have route :=
    framework.penrose_source_inputs_make_shared_focusing_route_applicable
      global trapped complete selection evolution collapse caustic
  exact
    framework.toCongruenceFocusingContext
      |>.applicable_route_realizes_structural_congruence_focusing
        framework.focusingModel route

/--
Penrose's typed trapped-surface optical-scalar derivation refines the ordinary
explanation without identifying it with Raychaudhuri's timelike volume route.
-/
theorem
    trapped_surface_source_inputs_realize_source_structural_congruence_focusing
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation) :
    framework.toCongruenceFocusingContext
      |>.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
        framework.focusingModel
        .trappedSurfaceOpticalScalarFiniteAffineCaustic
        framework.PenroseCongruenceFocusingDerivationObtains := by
  have route :=
    framework.penrose_source_inputs_make_shared_focusing_route_applicable
      global trapped complete selection evolution collapse caustic
  exact
    framework.toCongruenceFocusingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_congruence_focusing
        framework.focusingModel
        PenroseCongruenceFocusingDerivation.trappedSurfaceOpticalScalarFiniteAffineCaustic
        framework.PenroseCongruenceFocusingDerivationObtains
        ⟨global, trapped, complete, selection, evolution, collapse, caustic⟩
        route

theorem penrose_optical_scalar_route_realizes_shared_congruence_focusing
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation) :
    framework.toCongruenceFocusingContext
      |>.EstablishedCongruenceFocusingAt
        framework.focusingModel := by
  have setup :=
    framework.penrose_inputs_realize_shared_congruence_setup
      global trapped selection
  have sharedEvolution :=
    framework
      |>.optical_scalar_calculation_realizes_shared_focusing_evolution
        trapped global.2.2.2.2.2.2 evolution
  have sharedCollapse :=
    framework
      |>.complete_generator_realizes_shared_finite_collapse_calculation
        complete collapse
  have sharedInterpretation :=
    framework
      |>.area_caustic_interpretation_realizes_shared_collapse_interpretation
        caustic
  have collapsed := sharedCollapse setup sharedEvolution
  exact
    ⟨framework.focusing_model_retains_paper_semantics,
      setup, sharedEvolution, collapsed.1, collapsed.2,
      sharedInterpretation collapsed.2⟩

theorem penrose_optical_scalar_route_exhibits_nonvacuous_shared_congruence_focusing
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation) :
    framework.focusingModel
      |>.NonvacuousFiniteParameterCongruenceFocusingAt :=
  (framework.penrose_optical_scalar_route_realizes_shared_congruence_focusing
    global trapped complete selection evolution collapse caustic).2

theorem established_penrose_focusing_realizes_every_shared_claim
    (framework : CollapseFramework T)
    (established :
      framework.toCongruenceFocusingContext
        |>.EstablishedCongruenceFocusingAt
          framework.focusingModel) :
    ∀ claim,
      framework.toCongruenceFocusingContext.ClaimHoldsAt
        framework.focusingModel claim :=
  framework.toCongruenceFocusingContext
    |>.established_focusing_realizes_every_shared_claim established

theorem penrose_focusing_model_inputs_establish_theory_model_grounding
    (framework : CollapseFramework T)
    (setup : framework.SharedCongruenceSetup)
    (geodesic :
      framework.nullCongruenceGeodesicTowardAt
        framework.orthogonalFutureNullCongruence
          framework.futureDirection framework.selectedSpacetime
            framework.selectedRegime)
    (orthogonal :
      framework.congruenceOrthogonalToSurfaceTowardAt
        framework.orthogonalFutureNullCongruence
          framework.selectedTrappedSurface framework.futureDirection
            framework.selectedSpacetime framework.selectedRegime) :
    framework.toCongruenceFocusingContext.TheoryModelGroundingAt
      framework.toCongruenceFocusingInterpretation
        .nullOpticalScalarTheory .selectedTrappedSurfaceNullCongruence
          framework.focusingModel := by
  let model := framework.focusingModel
  have theoryUse :
      framework.toCongruenceFocusingInterpretation
        |>.theoryUsesFocusingModel .nullOpticalScalarTheory model :=
    ⟨rfl, rfl, geodesic⟩
  have worldRepresentation :
      framework.toCongruenceFocusingInterpretation
        |>.focusingModelRepresentsWorld
          model .selectedTrappedSurfaceNullCongruence :=
    ⟨rfl, rfl, setup.2.1, orthogonal, setup.2.2.2.1⟩
  apply
    framework.toCongruenceFocusingContext
      |>.theory_model_inputs_establish_grounding
        framework.toCongruenceFocusingInterpretation
          .nullOpticalScalarTheory .selectedTrappedSurfaceNullCongruence model
  · exact ⟨framework.focusing_model_retains_paper_semantics, setup⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem penrose_optical_scalar_route_establishes_grounded_shared_focusing
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (complete :
      framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation) :
    framework.toCongruenceFocusingContext
      |>.TheoryModelGroundedCongruenceFocusingAt
        framework.toCongruenceFocusingInterpretation
          .nullOpticalScalarTheory .selectedTrappedSurfaceNullCongruence
            framework.focusingModel := by
  have established :=
    framework.penrose_optical_scalar_route_realizes_shared_congruence_focusing
      global trapped complete selection evolution collapse caustic
  have selected := selection framework.selectedSurfacePoint framework.selectedNullFamily trapped
  have setup :=
    framework.penrose_inputs_realize_shared_congruence_setup
      global trapped selection
  exact
    framework.toCongruenceFocusingContext
      |>.established_focusing_and_grounding_establish_grounded_focusing
        framework.toCongruenceFocusingInterpretation established
        (framework
          |>.penrose_focusing_model_inputs_establish_theory_model_grounding
            setup selected.2.1 selected.2.2.1)

theorem grounded_penrose_focusing_transfers_every_shared_claim
    (framework : CollapseFramework T)
    (grounded :
      framework.toCongruenceFocusingContext
        |>.TheoryModelGroundedCongruenceFocusingAt
          framework.toCongruenceFocusingInterpretation
          .nullOpticalScalarTheory .selectedTrappedSurfaceNullCongruence
            framework.focusingModel) :
    ∀ claim,
      (framework.toCongruenceFocusingContext
        |>.toTheoryModelContext framework.toCongruenceFocusingInterpretation
        |>.theoryEntails
          (CongruenceFocusingContext.theoryAt
            PenroseFocusingTheory.nullOpticalScalarTheory
            framework.focusingModel)
          claim ()) ∧
        (framework.toCongruenceFocusingContext
          |>.toTheoryModelContext framework.toCongruenceFocusingInterpretation
          |>.trueIn
            (CongruenceFocusingContext.worldAt
              PenroseFocusingWorld.selectedTrappedSurfaceNullCongruence
              framework.focusingModel)
            claim ()) :=
  framework.toCongruenceFocusingContext
    |>.grounded_focusing_transfers_every_claim_to_theory_and_world
      framework.toCongruenceFocusingInterpretation grounded

def NullFocusingCalculation
    (framework : CollapseFramework T) : Prop :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.FocusingUnderCompletenessAt
      framework.incompletenessModel

/-- A computed normal-area zero and its geometric interpretation execute the
shared single-congruence route at that normal and that actual affine time. -/
theorem each_normal_zero_realizes_shared_congruence_focusing
    (framework : CollapseFramework T)
    (point : framework.trappedSurfaceNullGeometryReadout.Point) (family : Bool)
    (parameter : T.Parameter)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation)
    (later : framework.affineParameterValue framework.initialAffineParameter <
      framework.affineParameterValue parameter)
    (zero : framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point family)
      (framework.affineParameterValue parameter) = 0) :
    (framework.normalFrameworkAt point family parameter).toCongruenceFocusingContext
      |>.EstablishedCongruenceFocusingAt (framework.normalFrameworkAt point family parameter).focusingModel := by
  let normal := framework.normalFrameworkAt point family parameter
  have setup : normal.SharedCongruenceSetup :=
    normal.penrose_inputs_realize_shared_congruence_setup global trapped selection
  have optical : normal.SharedFocusingEvolution :=
    normal.optical_scalar_calculation_realizes_shared_focusing_evolution
      trapped global.2.2.2.2.2.2 evolution
  have collapse : normal.SharedFiniteCollapseCalculation := by
    intro _setup _evolution
    exact ⟨⟨rfl, later⟩, zero⟩
  have interpretation : normal.SharedCollapseInterpretation := by
    intro vanished
    exact (caustic point family parameter vanished).2
  have applicable := normal.toCongruenceFocusingContext
    |>.setup_evolution_calculation_and_interpretation_make_route_applicable
      normal.focusing_model_retains_paper_semantics setup optical collapse interpretation
  exact normal.toCongruenceFocusingContext.applicable_route_establishes_finite_parameter_focusing applicable

theorem optical_scalar_route_supplies_null_focusing_calculation
    (framework : CollapseFramework T)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation)
    (family : framework.OrthogonalFamilyFocusingInterpretation) :
    framework.NullFocusingCalculation := by
  intro global trapped complete
  have globalSetup : framework.GlobalCausalSetup := ⟨rfl, global⟩
  have trappedSetup : framework.FutureTrappedSurfaceSetup := ⟨rfl, trapped⟩
  have geometry := framework.shared_trapped_setup_retains_the_actual_selected_surface_geometry trappedSetup
  obtain ⟨margin, marginPositive, lower⟩ := framework.trappedSurfaceNullGeometryReadout
    |>.compactness_and_continuous_trapping_supply_a_uniform_positive_margin geometry.2 family.1
  obtain ⟨_inSpacetime, _geodesic, _orthogonal, _section, _represented, selectedClock⟩ :=
    selection framework.selectedSurfacePoint framework.selectedNullFamily trappedSetup
  let initial := framework.affineParameterValue framework.initialAffineParameter
  refine ⟨rfl, geometry.2.1.1, initial + 1 / margin, ?_, ?_⟩
  · change framework.trappedSurfaceNullGeometryReadout.initialParameter < initial + 1 / margin
    rw [selectedClock.1]
    exact lt_add_of_pos_right _ (one_div_pos.mpr marginPositive)
  · intro point normalFamily
    obtain ⟨inSpacetime, geodesic, orthogonal, _section, represented, identification⟩ :=
      selection point normalFamily trappedSetup
    have optical := evolution point normalFamily trappedSetup globalSetup.2.2.2.2.2.2
    have convergence := framework.each_initial_optical_convergence_is_computed_from_its_surface_normal
      point normalFamily geometry optical.2.1.1 identification
    have marginBound : margin ≤ framework.convergenceValueAt (framework.normalCongruence point normalFamily)
        framework.futureDirection initial := by
      dsimp [initial]
      rw [convergence]
      exact lower point normalFamily
    have inverseBound := one_div_le_one_div_of_le marginPositive marginBound
    obtain ⟨parameter, inside, zero⟩ :=
      framework.each_normal_area_reaches_zero_before_its_inverse_convergence point normalFamily
        trappedSetup globalSetup.2.2.2.2.2.2 evolution (collapse.2 complete point normalFamily)
    obtain ⟨typedParameter, coordinate⟩ := family.2 parameter inside.1
    have later : framework.affineParameterValue framework.initialAffineParameter <
        framework.affineParameterValue typedParameter := by simpa only [coordinate] using inside.1
    have typedZero : framework.nullCrossSectionalAreaValueAt (framework.normalAreaProfile point normalFamily)
        (framework.affineParameterValue typedParameter) = 0 := by simpa only [coordinate] using zero
    have established := framework.each_normal_zero_realizes_shared_congruence_focusing
      point normalFamily typedParameter globalSetup trappedSetup selection evolution caustic later typedZero
    have collapseAndFocus := (framework.normalFrameworkAt point normalFamily typedParameter)
      |>.toCongruenceFocusingContext.established_focusing_exposes_collapse_and_focus established
    have causticResult := caustic point normalFamily typedParameter collapseAndFocus.2.1
    refine ⟨inSpacetime, geodesic, orthogonal, represented, typedParameter,
      ⟨?_, ?_⟩, collapseAndFocus.2.1, causticResult.1, collapseAndFocus.2.2⟩
    · change framework.trappedSurfaceNullGeometryReadout.initialParameter <
        framework.affineParameterValue typedParameter
      rw [selectedClock.1]
      exact collapseAndFocus.1.2
    · rw [coordinate]
      exact inside.2.trans (add_le_add (le_refl initial) inverseBound)

def CompactBoundaryCalculation
    (framework : CollapseFramework T) : Prop :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.CompactBoundaryUnderCompletenessAt
      framework.incompletenessModel

def NoncompactCauchyDegreeObstruction
    (framework : CollapseFramework T) : Prop :=
  framework.SelectedCauchyDegreeProjectionAt

/-- The original signed-degree mechanism derives the neutral topology bridge. -/
theorem original_degree_projection_realizes_shared_topology_obstruction
    (framework : CollapseFramework T)
    (degree : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.NoncompactCauchyTopologyObstructionAt
        framework.incompletenessModel := by
  intro _global _trapped _causalBoundary compactBoundary
  exact
    framework.cauchyProjectionDegreeReadout
      |>.compact_degree_one_projection_contradicts_noncompact_cauchy_surface
        degree.2.1 (degree.2.2 compactBoundary)

/-- Direct physical setup selected by Penrose's original future reductio. -/
def OriginalFutureIncompletenessSourceSetup
    (framework : CollapseFramework T) : Prop :=
  framework.GlobalCausalSetup ∧ framework.FutureTrappedSurfaceSetup

/--
Penrose's source calculation retains the granular optical-scalar route plus
the compact-boundary and degree-obstruction steps. It contains no
incompleteness output or established shared result.
-/
def OriginalFutureIncompletenessSourceCalculation
    (framework : CollapseFramework T) : Prop :=
  framework.OrthogonalNullCongruenceSetupCalculation ∧
    framework.OpticalScalarEvolutionCalculation ∧
      framework.FiniteAffineAreaCollapseCalculation ∧
        framework.AreaCollapseCausticInterpretation ∧
          framework.OrthogonalFamilyFocusingInterpretation ∧
            framework.CompactBoundaryCalculation ∧
              framework.NoncompactCauchyDegreeObstruction

/-- Exact source realization relation for Penrose's original reductio. -/
def PenroseDirectionalNullIncompletenessDerivationObtains
    (framework : CollapseFramework T) :
    PenroseDirectionalNullIncompletenessDerivation → Prop
  | .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction =>
      framework.OriginalFutureIncompletenessSourceSetup ∧
        framework.OriginalFutureIncompletenessSourceCalculation

/--
Penrose's shared stability context and incompleteness context use the same
paper-local closed-surface and trapping predicates. The established
controlled-deformation route is therefore admissible as the trapped-surface
input to the global theorem, while supplying none of its later reductio
premises.
-/
theorem established_penrose_stability_is_admissible_for_incompleteness_trapping
    (framework : CollapseFramework T) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        framework.toTrappedSurfaceStabilityContext
          framework.stabilityCalculationModel := by
  intro _stabilityRoute target
  exact ⟨rfl, target⟩

theorem stable_penrose_inputs_make_shared_incompleteness_route_applicable
    (framework : CollapseFramework T)
    (stability :
      framework.toTrappedSurfaceStabilityContext
        |>.EstablishedTrappedSurfaceStabilityAt
          framework.stabilityCalculationModel)
    (global : framework.GlobalCausalSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        framework.incompletenessModel :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.compatible_stability_and_reductio_inputs_make_route_applicable
      framework.toTrappedSurfaceStabilityContext stability
        framework.established_penrose_stability_is_admissible_for_incompleteness_trapping
          global focusing compactBoundary
            (framework.original_degree_projection_realizes_shared_topology_obstruction
              topology)

theorem stable_penrose_route_realizes_shared_trapped_surface_incompleteness
    (framework : CollapseFramework T)
    (stability :
      framework.toTrappedSurfaceStabilityContext
        |>.EstablishedTrappedSurfaceStabilityAt
          framework.stabilityCalculationModel)
    (global : framework.GlobalCausalSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.EstablishedTrappedSurfaceIncompletenessAt
        framework.incompletenessModel :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.compatible_stability_and_reductio_inputs_establish_incompleteness
      framework.toTrappedSurfaceStabilityContext stability
        framework.established_penrose_stability_is_admissible_for_incompleteness_trapping
          global focusing compactBoundary
            (framework.original_degree_projection_realizes_shared_topology_obstruction
              topology)

/--
The complete source-order robustness route: the spherical reference and
controlled nonspherical construction first establish target trapping, and
only then do the independent global, focusing, boundary, and topology inputs
establish future null incompleteness.
-/
theorem controlled_nonspherical_stability_composes_into_shared_incompleteness
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (stabilityCalculation : framework.TrappedSurfaceConstruction)
    (global : framework.GlobalCausalSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.EstablishedTrappedSurfaceIncompletenessAt
        framework.incompletenessModel := by
  have stability :=
    framework
      |>.controlled_nonspherical_collapse_realizes_shared_trapped_surface_stability
        reference collapseSetup stabilityCalculation
  exact
    framework.stable_penrose_route_realizes_shared_trapped_surface_incompleteness
      stability global focusing compactBoundary topology

/--
The source-order collapse route retains stable trapping as direct content of
the incompleteness endpoint, rather than only as the ancestry of the trapped
surface premise consumed by the reductio.
-/
theorem
    controlled_nonspherical_stability_exhibits_nonvacuous_stability_supported_incompleteness
    (framework : CollapseFramework T)
    (reference : framework.SphericalReferenceTrappedSurfaceSetup)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (stabilityCalculation : framework.TrappedSurfaceConstruction)
    (global : framework.GlobalCausalSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
        framework.toTrappedSurfaceStabilityContext
          framework.stabilityCalculationModel := by
  have stability :=
    framework
      |>.controlled_nonspherical_collapse_realizes_shared_trapped_surface_stability
        reference collapseSetup stabilityCalculation
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.compatible_stability_and_reductio_inputs_exhibit_nonvacuous_stability_supported_incompleteness
        framework.toTrappedSurfaceStabilityContext stability
        framework.established_penrose_stability_is_admissible_for_incompleteness_trapping
          global focusing compactBoundary
            (framework.original_degree_projection_realizes_shared_topology_obstruction
              topology)

theorem penrose_inputs_make_shared_incompleteness_route_applicable
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        framework.incompletenessModel :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.setup_and_bridges_make_incompleteness_route_applicable
      global trapped focusing compactBoundary
        (framework.original_degree_projection_realizes_shared_topology_obstruction
          topology)

theorem penrose_route_realizes_shared_trapped_surface_incompleteness
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.EstablishedTrappedSurfaceIncompletenessAt
        framework.incompletenessModel :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.applicable_route_establishes_directional_null_incompleteness
      (framework.penrose_inputs_make_shared_incompleteness_route_applicable
        global trapped focusing compactBoundary topology)

/--
Penrose's regular future development, noncompact Cauchy surface, future-trapped
surface, finite focusing, compact causal boundary, and degree obstruction
directly realize the shared structural explanation of future null
incompleteness. No curvature singularity or black-hole conclusion is added.

Primary-source anchor: journal pp. 57-58, especially assumptions (i)-(v), the
finite-affine-parameter caustic calculation, compactness of the generated
boundary, and contradiction with noncompact Cauchy topology.
-/
theorem penrose_inputs_realize_structural_incompleteness_explanation
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
        framework.incompletenessModel :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.applicable_route_realizes_structural_directional_null_incompleteness
      (framework.penrose_inputs_make_shared_incompleteness_route_applicable
        global trapped focusing compactBoundary topology)

/--
Penrose's granular optical-scalar inputs, compact-boundary calculation, and
degree obstruction make the shared reductio applicable before any terminal
incompleteness result or ordinary explanation is available.
-/
theorem penrose_original_source_inputs_make_shared_incompleteness_route_applicable
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation)
    (family : framework.OrthogonalFamilyFocusingInterpretation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        framework.incompletenessModel := by
  have focusing :=
    framework.optical_scalar_route_supplies_null_focusing_calculation
      selection evolution collapse caustic family
  exact
    framework.penrose_inputs_make_shared_incompleteness_route_applicable
      global trapped focusing compactBoundary topology

/--
Penrose's original future-directed optical-scalar/topology proof realizes a
source-sensitive explanation distinct from Hawking's later cosmological
large-sphere construction and imported use of this reductio.
-/
theorem
    penrose_original_reductio_realizes_source_structural_incompleteness_explanation
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (selection : framework.OrthogonalNullCongruenceSetupCalculation)
    (evolution : framework.OpticalScalarEvolutionCalculation)
    (collapse : framework.FiniteAffineAreaCollapseCalculation)
    (caustic : framework.AreaCollapseCausticInterpretation)
    (family : framework.OrthogonalFamilyFocusingInterpretation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        framework.incompletenessModel
          .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction
            framework.PenroseDirectionalNullIncompletenessDerivationObtains := by
  have route :=
    framework.penrose_original_source_inputs_make_shared_incompleteness_route_applicable
      global trapped selection evolution collapse caustic family
        compactBoundary topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.source_derivation_and_applicable_route_realize_source_structural_directional_null_incompleteness
        .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction
          framework.PenroseDirectionalNullIncompletenessDerivationObtains
            ⟨⟨global, trapped⟩,
              ⟨selection, evolution, collapse, caustic, family,
                compactBoundary, topology⟩⟩ route

/--
Penrose's original joining argument retains both historical derivations, the
literal optical-scalar equality chain, the controlled nonspherical
construction, and the conditional focusing, compact-boundary, and degree
obstruction. Compactness is not asserted as an actual realized boundary fact.
-/
def penroseStabilityIncompletenessHandoffDerivationObtains
    (framework : CollapseFramework T) :
    PenroseStabilityIncompletenessHandoffDerivation → Prop
  | .nonsphericalFutureTrappingOpticalCausticCompactBoundaryDegreeObstruction =>
      framework.penroseTrappedSurfaceStabilityDerivationObtains
          .controlledNonsphericalCollapseConstruction ∧
        framework.PenroseDirectionalNullIncompletenessDerivationObtains
            .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction ∧
          framework.PrintedOpticalScalarFocusingFormulaAt
              framework.nullCrossSectionalArea
                framework.orthogonalFutureNullCongruence
                  framework.futureDirection framework.initialAffineParameter
                    framework.selectedSpacetime framework.selectedRegime ∧
            framework.trappedSurfaceConstructionCalculated
                framework.nonsphericalCollapse framework.selectedTrappedSurface
                  framework.selectedSpacetime framework.selectedRegime ∧
              framework.deviationsFromSphericalSymmetryControlled
                  framework.nonsphericalCollapse framework.sphericalReference
                    framework.selectedRegime ∧
                framework.GlobalCausalSetup ∧
                  framework.NullFocusingCalculation ∧
                    framework.CompactBoundaryCalculation ∧
                      framework.NoncompactCauchyDegreeObstruction

/--
Penrose's controlled future-trapped collapse and original optical/topological
reductio realize source-sensitive stability-supported incompleteness. The
exact p. 59 optical equation survives the handoff, while the caustic and
compact-boundary steps remain conditional on the discharged completeness
assumption.
-/
theorem
    controlled_future_collapse_and_optical_degree_reductio_realize_source_sensitive_incompleteness
    (framework : CollapseFramework T)
    (stabilitySource :
      framework.penroseTrappedSurfaceStabilityDerivationObtains
        .controlledNonsphericalCollapseConstruction)
    (reductioSource :
      framework.PenroseDirectionalNullIncompletenessDerivationObtains
        .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        framework.toTrappedSurfaceStabilityContext
          framework.stabilityCalculationModel framework.incompletenessModel
            .controlledNonsphericalCollapseConstruction
              framework.penroseTrappedSurfaceStabilityDerivationObtains
            .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction
              framework.PenroseDirectionalNullIncompletenessDerivationObtains
            .nonsphericalFutureTrappingOpticalCausticCompactBoundaryDegreeObstruction
              framework.penroseStabilityIncompletenessHandoffDerivationObtains := by
  obtain ⟨reference, collapseSetup, construction⟩ := stabilitySource
  obtain
    ⟨⟨global, trapped⟩,
      ⟨selection, evolution, collapse, caustic, family,
        compactBoundary, topology⟩⟩ := reductioSource
  have realizedStability :
      framework.penroseTrappedSurfaceStabilityDerivationObtains
        .controlledNonsphericalCollapseConstruction :=
    ⟨reference, collapseSetup, construction⟩
  have realizedReductio :
      framework.PenroseDirectionalNullIncompletenessDerivationObtains
        .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction :=
    ⟨⟨global, trapped⟩,
      ⟨selection, evolution, collapse, caustic, family,
        compactBoundary, topology⟩⟩
  have focusing :=
    framework.optical_scalar_route_supplies_null_focusing_calculation
      selection evolution collapse caustic family
  have printed :=
    framework.optical_scalar_evolution_retains_printed_focusing_formula
      trapped global.2.2.2.2.2.2 evolution
  have constructed := construction collapseSetup
  have supported :=
    framework
      |>.controlled_nonspherical_stability_exhibits_nonvacuous_stability_supported_incompleteness
        reference collapseSetup construction global focusing compactBoundary
          topology
  have stabilityExplanation :=
    framework
      |>.controlled_nonspherical_collapse_source_inputs_realize_source_structural_trapped_surface_stability_explanation
        realizedStability
  have incompletenessExplanation :=
    framework
      |>.penrose_original_reductio_realizes_source_structural_incompleteness_explanation
        global trapped selection evolution collapse caustic family
          compactBoundary topology
  apply
    framework.toTrappedSurfaceIncompletenessContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_stability_supported_incompleteness
        framework.toTrappedSurfaceStabilityContext
        .controlledNonsphericalCollapseConstruction
        framework.penroseTrappedSurfaceStabilityDerivationObtains
        .futureTrappedSurfaceOpticalScalarCompactBoundaryDegreeObstruction
        framework.PenroseDirectionalNullIncompletenessDerivationObtains
        .nonsphericalFutureTrappingOpticalCausticCompactBoundaryDegreeObstruction
        framework.penroseStabilityIncompletenessHandoffDerivationObtains
  · exact framework.stability_model_retains_paper_semantics
  · exact framework.incompleteness_model_retains_paper_semantics
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact supported
  · exact stabilityExplanation
  · exact incompletenessExplanation
  · exact
      ⟨realizedStability, realizedReductio, printed, constructed.1,
        collapseSetup.2.2.2.2.2.1, global, focusing, compactBoundary,
        topology⟩

theorem
    penrose_route_exhibits_nonvacuous_shared_directional_null_incompleteness
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.NonvacuousDirectionalNullIncompletenessAt
        framework.incompletenessModel :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.established_route_exhibits_nonvacuous_directional_null_incompleteness
      (framework.penrose_route_realizes_shared_trapped_surface_incompleteness
        global trapped focusing compactBoundary topology)

theorem established_penrose_incompleteness_realizes_every_shared_claim
    (framework : CollapseFramework T)
    (established :
      framework.toTrappedSurfaceIncompletenessContext
        |>.EstablishedTrappedSurfaceIncompletenessAt
          framework.incompletenessModel) :
    ∀ claim,
      framework.toTrappedSurfaceIncompletenessContext
        |>.ClaimHoldsAt
          framework.incompletenessModel claim :=
  framework.toTrappedSurfaceIncompletenessContext
    |>.established_incompleteness_realizes_every_shared_claim established

/--
Penrose's selected collapse model, global causal hypotheses, and constructed
future-trapped surface realize the exact setup required by the shared
incompleteness semantics. No focusing, compact-boundary, topology, or
incompleteness output is used here.
-/
theorem penrose_inputs_realize_selected_incompleteness_setup
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.SelectedTrappedSurfaceIncompletenessSetupAt
        framework.incompletenessModel :=
  ⟨framework.incompleteness_model_retains_paper_semantics,
    global.2, trapped.2⟩

/--
The governed nonspherical-collapse construction and the regular represented
spacetime supply explicit theory/model and model/world grounding without
assuming the focusing, compact-boundary, topology, or incompleteness route.
-/
theorem incompleteness_model_inputs_establish_theory_model_grounding
    (framework : CollapseFramework T)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (trappedCalculation : framework.TrappedSurfaceConstruction)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TheoryModelGroundingAt
        framework.toTrappedSurfaceIncompletenessInterpretation
        .trappedSurfaceCollapseTheory
        .selectedCriticalNonsphericalCollapse
        framework.incompletenessModel := by
  have selectedSetup :=
    framework.penrose_inputs_realize_selected_incompleteness_setup
      global trapped
  have constructionResult :=
    framework.critical_nonspherical_collapse_produces_a_future_trapped_surface collapseSetup trappedCalculation
  rcases collapseSetup with
    ⟨_valid, equations, _equationOfState, localEnergy, critical,
      _controlledDeviation, _targetRealization⟩
  rcases constructionResult with
    ⟨constructed, _closedFromCalculation, _trappedFromCalculation,
      _energyFromCalculation⟩
  rcases global with
    ⟨_selectedGlobal, _validGlobal, nonsingular, oriented, cauchyIn,
      noncompact, _energyGlobal⟩
  rcases trapped with
    ⟨_selectedTrapped, closed, trappedToward⟩
  have theoryUse :
      framework.toTrappedSurfaceIncompletenessInterpretation
        |>.theoryUsesIncompletenessModel
          .trappedSurfaceCollapseTheory framework.incompletenessModel :=
    ⟨rfl, rfl, equations, localEnergy, critical, constructed⟩
  have represents :
      framework.toTrappedSurfaceIncompletenessInterpretation
        |>.incompletenessModelRepresentsWorld
          framework.incompletenessModel
          .selectedCriticalNonsphericalCollapse :=
    ⟨rfl, rfl, nonsingular, oriented, cauchyIn, noncompact, closed,
      trappedToward⟩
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

theorem penrose_route_establishes_theory_model_grounded_incompleteness
    (framework : CollapseFramework T)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (trappedCalculation : framework.TrappedSurfaceConstruction)
    (global : framework.GlobalCausalSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    framework.toTrappedSurfaceIncompletenessContext
      |>.TheoryModelGroundedTrappedSurfaceIncompletenessAt
        framework.toTrappedSurfaceIncompletenessInterpretation
        .trappedSurfaceCollapseTheory
        .selectedCriticalNonsphericalCollapse
        framework.incompletenessModel := by
  have trappedResult :=
    framework.critical_nonspherical_collapse_produces_a_future_trapped_surface
      collapseSetup trappedCalculation
  have trapped : framework.FutureTrappedSurfaceSetup :=
    ⟨rfl, trappedResult.2.1, trappedResult.2.2.1⟩
  have established :=
    framework.penrose_route_realizes_shared_trapped_surface_incompleteness
      global trapped focusing compactBoundary topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.established_incompleteness_and_grounding_establish_theory_model_grounded_incompleteness
        framework.toTrappedSurfaceIncompletenessInterpretation
        established
        (framework
          |>.incompleteness_model_inputs_establish_theory_model_grounding
            collapseSetup trappedCalculation global trapped)

theorem grounded_penrose_incompleteness_transfers_every_shared_claim
    (framework : CollapseFramework T)
    (collapseSetup : framework.CollapseAndMatterSetup)
    (trappedCalculation : framework.TrappedSurfaceConstruction)
    (global : framework.GlobalCausalSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    ∀ claim,
      (framework.toTrappedSurfaceIncompletenessContext
          |>.toTheoryModelContext
            framework.toTrappedSurfaceIncompletenessInterpretation
          |>.theoryEntails
            (TrappedSurfaceIncompletenessContext.theoryAt
              PenroseIncompletenessTheory.trappedSurfaceCollapseTheory
              framework.incompletenessModel)
            claim ()) ∧
        (framework.toTrappedSurfaceIncompletenessContext
          |>.toTheoryModelContext
            framework.toTrappedSurfaceIncompletenessInterpretation
          |>.trueIn
            (TrappedSurfaceIncompletenessContext.worldAt
              PenroseIncompletenessWorld.selectedCriticalNonsphericalCollapse
              framework.incompletenessModel)
            claim ()) := by
  have grounded :=
    framework.penrose_route_establishes_theory_model_grounded_incompleteness
      collapseSetup trappedCalculation global focusing compactBoundary
        topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.grounded_incompleteness_transfers_complete_route_to_theory_and_world
        grounded

theorem trapped_surface_and_global_assumptions_force_future_null_incompleteness
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction) :
    ¬framework.nullCompleteToward
      framework.selectedSpacetime framework.futureDirection
        framework.selectedRegime := by
  have established :=
    framework.penrose_route_realizes_shared_trapped_surface_incompleteness
      global trapped focusing compactBoundary topology
  exact
    framework.toTrappedSurfaceIncompletenessContext
      |>.established_route_is_directional_null_incompleteness established

def PhysicalAlternativesAssessment
    (framework : CollapseFramework T) : Prop :=
  framework.FutureTrappedSurfaceSetup →
    framework.negativeLocalEnergyOccurs
        framework.selectedMatter framework.selectedSpacetime
          framework.selectedRegime ∨
      framework.fieldEquationsViolated
        framework.selectedEquations framework.selectedSpacetime
          framework.selectedRegime ∨
      ¬framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime ∨
      framework.spacetimeConceptFailsAtHighCurvature
        framework.selectedSpacetime framework.selectedRegime

theorem trapped_collapse_supports_the_papers_physical_alternatives
    (framework : CollapseFramework T)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (assessment : framework.PhysicalAlternativesAssessment)
    (exhaustive :
      framework.physicalAlternativesExhaustAssessment
        framework.selectedSpacetime framework.selectedRegime) :
    (framework.negativeLocalEnergyOccurs
          framework.selectedMatter framework.selectedSpacetime
            framework.selectedRegime ∨
        framework.fieldEquationsViolated
          framework.selectedEquations framework.selectedSpacetime
            framework.selectedRegime ∨
        ¬framework.nullCompleteToward
          framework.selectedSpacetime framework.futureDirection
            framework.selectedRegime ∨
        framework.spacetimeConceptFailsAtHighCurvature
          framework.selectedSpacetime framework.selectedRegime) ∧
      framework.physicalAlternativesExhaustAssessment
        framework.selectedSpacetime framework.selectedRegime :=
  ⟨assessment trapped, exhaustive⟩

def PaperScope
    (framework : CollapseFramework T) : Prop :=
  ¬framework.curvatureDivergenceCalculated
      framework.selectedSpacetime framework.selectedRegime ∧
    ¬framework.blackHoleExistenceEstablished
      framework.selectedSpacetime framework.selectedRegime ∧
    ¬framework.visibleSingularityQuestionSettled
      framework.selectedSpacetime framework.selectedRegime

theorem paper_scope_keeps_incompleteness_distinct_from_stronger_claims
    (framework : CollapseFramework T)
    (global : framework.GlobalCausalSetup)
    (trapped : framework.FutureTrappedSurfaceSetup)
    (focusing : framework.NullFocusingCalculation)
    (compactBoundary : framework.CompactBoundaryCalculation)
    (topology : framework.NoncompactCauchyDegreeObstruction)
    (scope : framework.PaperScope) :
    (¬framework.nullCompleteToward
        framework.selectedSpacetime framework.futureDirection
          framework.selectedRegime) ∧
      ¬framework.curvatureDivergenceCalculated
        framework.selectedSpacetime framework.selectedRegime ∧
      ¬framework.blackHoleExistenceEstablished
        framework.selectedSpacetime framework.selectedRegime ∧
      ¬framework.visibleSingularityQuestionSettled
        framework.selectedSpacetime framework.selectedRegime := by
  exact
    ⟨framework
      |>.trapped_surface_and_global_assumptions_force_future_null_incompleteness
        global trapped focusing compactBoundary topology,
      scope.1, scope.2.1, scope.2.2⟩

namespace Countermodels

/-- The displayed second-order optical chain, deliberately without the
first-order area/convergence relation. All derivatives here are actual. -/
def SecondOrderOpticalChainAt (scale convergence : Real → Real)
    (shearSquared ricciFocusing parameter : Real) : Prop :=
  DifferentiableAt Real scale parameter ∧
    DifferentiableAt Real (deriv scale) parameter ∧
      DifferentiableAt Real (fun value => scale value * convergence value) parameter ∧
        0 < scale parameter ∧ 0 < convergence parameter ∧
          0 ≤ shearSquared ∧ 0 ≤ ricciFocusing ∧
            deriv (deriv scale) parameter =
                -deriv (fun value => scale value * convergence value) parameter ∧
              -deriv (fun value => scale value * convergence value) parameter =
                  -(scale parameter * (shearSquared + ricciFocusing)) ∧
                deriv (deriv scale) parameter ≤ 0

def AreaConvergenceTransportAt (scale convergence : Real → Real) (parameter : Real) : Prop :=
  HasDerivAt scale (-(scale parameter * convergence parameter)) parameter

/-- Constant positive area and assigned positive convergence satisfy the
second-order chain but are not compatible optical data: the missing first
transport equation rejects them. This is not a physical null congruence. -/
theorem second_order_optical_chain_does_not_supply_area_transport :
    SecondOrderOpticalChainAt (fun _ => 1) (fun _ => 1) 0 0 0 ∧
      ¬AreaConvergenceTransportAt (fun _ => 1) (fun _ => 1) 0 := by
  constructor
  · simp [SecondOrderOpticalChainAt]
  · intro transport
    have wrongSlope : (0 : Real) = -1 :=
      (hasDerivAt_const (0 : Real) (1 : Real)).unique
        (by simpa [AreaConvergenceTransportAt] using transport)
    norm_num at wrongSlope

structure ReducedPrintedOpticalScalarModel where
  areaRootSecondDerivative : ℝ
  areaRootTimesConvergenceDerivative : ℝ
  areaRoot : ℝ
  shearSquared : ℝ
  ricciFocusing : ℝ
  initialConvergence : ℝ

def opticalScalarSetupWithOneEquality
    (model : ReducedPrintedOpticalScalarModel) : Prop :=
  0 < model.areaRoot ∧
    model.areaRootSecondDerivative =
        -model.areaRootTimesConvergenceDerivative ∧
      0 ≤ model.shearSquared ∧
        0 ≤ model.ricciFocusing ∧
          model.areaRootSecondDerivative ≤ 0 ∧
            0 < model.initialConvergence

def retainsPrintedOpticalScalarFocusingFormula
    (model : ReducedPrintedOpticalScalarModel) : Prop :=
  model.areaRootSecondDerivative =
      -model.areaRootTimesConvergenceDerivative ∧
    -model.areaRootTimesConvergenceDerivative =
        -(model.areaRoot * (model.shearSquared + model.ricciFocusing)) ∧
      0 ≤ model.shearSquared ∧
        0 ≤ model.ricciFocusing ∧
          model.areaRootSecondDerivative ≤ 0 ∧
            0 < model.initialConvergence

def wrongPrintedOpticalScalarModel : ReducedPrintedOpticalScalarModel :=
  { areaRootSecondDerivative := -1
    areaRootTimesConvergenceDerivative := 1
    areaRoot := 1
    shearSquared := 0
    ricciFocusing := 2
    initialConvergence := 1 }

theorem optical_scalar_setup_with_one_equality_does_not_supply_full_focusing_formula :
    opticalScalarSetupWithOneEquality wrongPrintedOpticalScalarModel ∧
      ¬retainsPrintedOpticalScalarFocusingFormula
        wrongPrintedOpticalScalarModel := by
  norm_num [opticalScalarSetupWithOneEquality,
    retainsPrintedOpticalScalarFocusingFormula,
    wrongPrintedOpticalScalarModel]

structure ReducedCollapseScopeModel where
  sphericalDensity : ℝ
  sphericalRadius : ℝ
  sphericalAnisotropy : ℝ
  sphericalFieldEquationResidual : ℝ
  nonsphericalDeviation : ℝ
  nonsphericalFieldEquationResidual : ℝ
  nonsphericalTrappingResidual : ℝ

def exactSphericalCollapse
    (model : ReducedCollapseScopeModel) : Prop :=
  0 < model.sphericalDensity ∧
    0 < model.sphericalRadius ∧
      model.sphericalAnisotropy = 0 ∧
        model.sphericalFieldEquationResidual = 0 ∧
          0 < model.nonsphericalDeviation

def genericCollapseSettled
    (model : ReducedCollapseScopeModel) : Prop :=
  0 < model.nonsphericalDeviation ∧
    model.nonsphericalFieldEquationResidual = 0 ∧
      model.nonsphericalTrappingResidual = 0

noncomputable def exactSphericalWithUnresolvedNonsphericalCollapse :
    ReducedCollapseScopeModel :=
  { sphericalDensity := 1
    sphericalRadius := 2
    sphericalAnisotropy := 0
    sphericalFieldEquationResidual := 0
    nonsphericalDeviation := 1 / 10
    nonsphericalFieldEquationResidual := 1
    nonsphericalTrappingResidual := 1 }

theorem exact_spherical_collapse_does_not_settle_generic_collapse :
    exactSphericalCollapse
        exactSphericalWithUnresolvedNonsphericalCollapse ∧
      ¬genericCollapseSettled
        exactSphericalWithUnresolvedNonsphericalCollapse := by
  norm_num [exactSphericalCollapse, genericCollapseSettled,
    exactSphericalWithUnresolvedNonsphericalCollapse]

structure ReducedIncompletenessScopeModel where
  futureAffineLength : ℝ
  futureExtensionObstruction : ℝ
  curvatureInvariant : ℕ → ℝ
  curvatureBound : ℝ
  horizonArea : ℝ
  horizonEquationResidual : ℝ

def futureNullIncomplete
    (model : ReducedIncompletenessScopeModel) : Prop :=
  0 < model.futureAffineLength ∧
    0 < model.futureExtensionObstruction

def curvatureIsBounded
    (model : ReducedIncompletenessScopeModel) : Prop :=
  0 < model.curvatureBound ∧
    ∀ sample, abs (model.curvatureInvariant sample) ≤ model.curvatureBound

def curvatureDiverges
    (model : ReducedIncompletenessScopeModel) : Prop :=
  ∀ bound : ℝ, ∃ sample : ℕ,
    bound < abs (model.curvatureInvariant sample)

def blackHoleEstablished
    (model : ReducedIncompletenessScopeModel) : Prop :=
  0 < model.horizonArea ∧
    model.horizonEquationResidual = 0

def finiteAffineIncompleteWithBoundedCurvature :
    ReducedIncompletenessScopeModel :=
  { futureAffineLength := 1
    futureExtensionObstruction := 1
    curvatureInvariant := fun _ => 0
    curvatureBound := 1
    horizonArea := 0
    horizonEquationResidual := 1 }

theorem null_incompleteness_does_not_supply_curvature_or_black_hole_claims :
    futureNullIncomplete finiteAffineIncompleteWithBoundedCurvature ∧
      curvatureIsBounded finiteAffineIncompleteWithBoundedCurvature ∧
      ¬curvatureDiverges finiteAffineIncompleteWithBoundedCurvature ∧
      ¬blackHoleEstablished finiteAffineIncompleteWithBoundedCurvature := by
  constructor
  · norm_num [futureNullIncomplete, finiteAffineIncompleteWithBoundedCurvature]
  constructor
  · constructor
    · norm_num [finiteAffineIncompleteWithBoundedCurvature]
    · intro sample
      norm_num [finiteAffineIncompleteWithBoundedCurvature]
  constructor
  · intro divergence
    obtain ⟨sample, impossible⟩ := divergence 1
    norm_num [finiteAffineIncompleteWithBoundedCurvature] at impossible
  · norm_num [blackHoleEstablished,
      finiteAffineIncompleteWithBoundedCurvature]

def BothPastNullExpansionsNegativeAt
    (readout : TrappedSurfaceNullGeometryReadout) : Prop :=
  readout.BothPastFamiliesContractAt

theorem a_future_trapped_surface_is_not_a_past_trapped_surface :
    TrappedSurfaceNullGeometryReadout.originalFutureTrappedSurfaceReadout.SourceGeometryAt ∧
      ¬BothPastNullExpansionsNegativeAt
        TrappedSurfaceNullGeometryReadout.originalFutureTrappedSurfaceReadout :=
  ⟨TrappedSurfaceNullGeometryReadout.original_two_family_trapped_surface_is_nonvacuously_realized,
    SurfaceGeometry.NullSurfaceReadout.actual_future_trapping_excludes_past_trapping _
      TrappedSurfaceNullGeometryReadout.original_two_family_trapped_surface_is_nonvacuously_realized⟩

theorem noncompact_degree_one_transport_does_not_have_compact_image :
    (CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout
        |>.SourceTransportAt) ∧
      ¬(CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout
        |>.CompactProjectionImageAt) := by
  refine
    ⟨CauchyProjectionDegreeReadout.original_degree_transport_is_nonvacuously_realized,
      ?_⟩
  intro compact
  have bounded := compact.2 6 (by norm_num
    [CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout])
  norm_num [CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
    at bounded

noncomputable def boundaryDegreeWithoutTransportToCauchy :
    CauchyProjectionDegreeReadout :=
  { CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout with
      degreeOnCauchyAt := fun _ => 0 }

theorem local_boundary_degree_one_does_not_supply_degree_transport :
    boundaryDegreeWithoutTransportToCauchy.BoundaryLocallyOneToOneAt ∧
      ¬boundaryDegreeWithoutTransportToCauchy.DegreeTransportToCauchyAt := by
  constructor
  · exact
      CauchyProjectionDegreeReadout.original_degree_transport_is_nonvacuously_realized.2.2.1
  · intro transport
    have impossible := transport 0
    norm_num [boundaryDegreeWithoutTransportToCauchy,
      CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
      at impossible

noncomputable def noncompactCauchyWithoutSignedDegreeFormula :
    CauchyProjectionDegreeReadout :=
  { CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout with
      positivePreimageCountAt := fun _ => 0 }

theorem noncompact_cauchy_coordinates_do_not_supply_signed_degree_formula :
    noncompactCauchyWithoutSignedDegreeFormula.NoncompactCauchyCoordinatesAt ∧
      ¬noncompactCauchyWithoutSignedDegreeFormula.SignedCauchyDegreeAt := by
  constructor
  · exact
      CauchyProjectionDegreeReadout.original_degree_transport_is_nonvacuously_realized.2.1
  · intro signed
    have impossible := signed 0
    norm_num [noncompactCauchyWithoutSignedDegreeFormula,
      CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
      at impossible

noncomputable def degreeOneWithThreeSignedPreimages :
    CauchyProjectionDegreeReadout :=
  { CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout with
      positivePreimageCountAt := fun _ => 2
      negativePreimageCountAt := fun _ => 1 }

def UniquePreimageAtEveryCauchyPoint
    (readout : CauchyProjectionDegreeReadout) : Prop :=
  ∀ sample : Nat,
    readout.positivePreimageCountAt sample +
      readout.negativePreimageCountAt sample = 1

theorem signed_degree_one_does_not_require_a_unique_preimage :
    (degreeOneWithThreeSignedPreimages.SignedCauchyDegreeAt ∧
      degreeOneWithThreeSignedPreimages.DegreeTransportToCauchyAt) ∧
      ¬UniquePreimageAtEveryCauchyPoint degreeOneWithThreeSignedPreimages := by
  constructor
  · constructor
    · intro sample
      norm_num [degreeOneWithThreeSignedPreimages,
        CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
    · intro sample
      rfl
  · intro unique
    have impossible := unique 0
    norm_num [degreeOneWithThreeSignedPreimages,
      CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
      at impossible

noncomputable def boundedCauchyProjectionImage :
    CauchyProjectionDegreeReadout :=
  { CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout with
      cauchyCoordinateValueAt := fun _ => 0 }

theorem compact_projection_image_does_not_make_cauchy_surface_noncompact :
    boundedCauchyProjectionImage.CompactProjectionImageAt ∧
      ¬boundedCauchyProjectionImage.NoncompactCauchyCoordinatesAt := by
  constructor
  · constructor
    · norm_num [boundedCauchyProjectionImage,
        CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
    · intro sample _hasPreimage
      norm_num [boundedCauchyProjectionImage,
        CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout]
  · intro noncompact
    obtain ⟨sample, impossible⟩ := noncompact 0
    norm_num [boundedCauchyProjectionImage] at impossible

/-- A caustic is a conjugate point, not by itself an endpoint of a geodesic. -/
structure ReducedNullGeneratorCausticReadout where
  initialAreaValue : Real
  initialConvergenceValue : Real
  initialAffineParameterValue : Real
  causticAffineParameterValue : Real
  causticAreaValue : Real
  generatorExtensionParameterValue : Real

def FiniteFutureNullCausticAt
    (readout : ReducedNullGeneratorCausticReadout) : Prop :=
  0 < readout.initialAreaValue ∧
    0 < readout.initialConvergenceValue ∧
      readout.initialAffineParameterValue <
          readout.causticAffineParameterValue ∧
        readout.causticAreaValue = 0

def GeneratorEndsAtCausticAt
    (readout : ReducedNullGeneratorCausticReadout) : Prop :=
  readout.generatorExtensionParameterValue ≤
    readout.causticAffineParameterValue

noncomputable def finiteCausticWithExtendibleNullGenerator :
    ReducedNullGeneratorCausticReadout where
  initialAreaValue := 1
  initialConvergenceValue := 1
  initialAffineParameterValue := 0
  causticAffineParameterValue := 1
  causticAreaValue := 0
  generatorExtensionParameterValue := 5

theorem finite_null_caustic_does_not_make_its_geodesic_inextendible :
    FiniteFutureNullCausticAt finiteCausticWithExtendibleNullGenerator ∧
      ¬GeneratorEndsAtCausticAt finiteCausticWithExtendibleNullGenerator := by
  norm_num [FiniteFutureNullCausticAt, GeneratorEndsAtCausticAt,
    finiteCausticWithExtendibleNullGenerator]

structure ReducedPhysicalAlternativesReadout where
  localEnergyDensityValue : Real
  fieldEquationResidualValue : Real
  futureExtensionObstructionValue : Real

def IncompletenessAlternativeAt
    (readout : ReducedPhysicalAlternativesReadout) : Prop :=
  0 < readout.futureExtensionObstructionValue

def NegativeLocalEnergyAlternativeAt
    (readout : ReducedPhysicalAlternativesReadout) : Prop :=
  readout.localEnergyDensityValue < 0

def FieldEquationViolationAlternativeAt
    (readout : ReducedPhysicalAlternativesReadout) : Prop :=
  readout.fieldEquationResidualValue ≠ 0

noncomputable def incompletenessWithPositiveEnergyAndValidFieldEquations :
    ReducedPhysicalAlternativesReadout where
  localEnergyDensityValue := 1
  fieldEquationResidualValue := 0
  futureExtensionObstructionValue := 1

theorem incompleteness_does_not_imply_negative_local_energy :
    IncompletenessAlternativeAt
        incompletenessWithPositiveEnergyAndValidFieldEquations ∧
      ¬NegativeLocalEnergyAlternativeAt
        incompletenessWithPositiveEnergyAndValidFieldEquations := by
  norm_num [IncompletenessAlternativeAt, NegativeLocalEnergyAlternativeAt,
    incompletenessWithPositiveEnergyAndValidFieldEquations]

theorem incompleteness_does_not_imply_field_equation_violation :
    IncompletenessAlternativeAt
        incompletenessWithPositiveEnergyAndValidFieldEquations ∧
      ¬FieldEquationViolationAlternativeAt
        incompletenessWithPositiveEnergyAndValidFieldEquations := by
  norm_num [IncompletenessAlternativeAt, FieldEquationViolationAlternativeAt,
    incompletenessWithPositiveEnergyAndValidFieldEquations]

end Countermodels

end CollapseFramework

end PhysicsLogic.Papers.Penrose1965
