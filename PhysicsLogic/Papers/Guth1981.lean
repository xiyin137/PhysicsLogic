import PhysicsLogic.Papers.Guth1981.StandardHorizon
import PhysicsLogic.Papers.Guth1981.StandardFlatness
import PhysicsLogic.Framework.BubbleTransitionCompletion
import PhysicsLogic.Framework.CausalDomainDefectFormation
import PhysicsLogic.Framework.InflationaryPatch
import PhysicsLogic.Philosophy.Explanation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Guth's 1981 Inflationary-Universe Paper

This file formalizes the logical content of Guth's original inflation paper
without reconstructing relativistic cosmology, finite-temperature field
theory, tunneling, or percolation theory. Those calculations occur as named
proposition-valued interfaces with their exact paper-level outputs.

The central distinction is retained: the false-vacuum mechanism can remove
the horizon and flatness problems and suppress monopoles, while the original
slow-nucleation scenario encounters an obstruction to homogeneous completion.
Its nonviability judgment uses an explicit assessment, not an impossibility
theorem. Percolation and converted volume now refer to the same actual spatial
history; an independent geometric control does not prove the source's
stochastic percolation or thermalization calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Guth1981

open PhysicsLogic.Philosophy
open PhysicsLogic.Framework

universe u

namespace ConvertedRegionGeometry

noncomputable section
open MeasureTheory Set

abbrev Space := Fin 3 -> Real
abbrev LatticeCenter := Fin 3 -> Int

def centerPosition (center : LatticeCenter) : Space := fun axis => center axis

/-- The product sup metric makes these coordinate cubes, not spherical
bubbles. They provide a geometric inference control, not a nucleation model. -/
def cube (center : LatticeCenter) (halfWidth : Real) : Set Space :=
  Metric.ball (centerPosition center) halfWidth

def convertedCubes (halfWidth : Real) : Set Space :=
  ⋃ center, cube center halfWidth

/-- Infinite spatial extent of a connected component, not infinite point
cardinality or connectedness of the entire converted phase. -/
def Percolates (converted : Set Space) : Prop :=
  ∃ point ∈ converted, ¬Bornology.IsBounded (connectedComponentIn converted point)

def FiniteClusters (converted : Set Space) : Prop :=
  ∀ point ∈ converted, Bornology.IsBounded (connectedComponentIn converted point)

theorem finite_clusters_iff_no_percolation (converted : Set Space) :
    FiniteClusters converted ↔ ¬Percolates converted := by
  simp only [FiniteClusters, Percolates, not_exists, not_and, not_not]

theorem bounded_regions_do_not_percolate (converted : Set Space)
    (bounded : Bornology.IsBounded converted) : ¬Percolates converted := by
  rintro ⟨point, _inRegion, unboundedComponent⟩
  exact unboundedComponent (bounded.subset (connectedComponentIn_subset _ _))

def observationCenters (extent : Nat) : Finset LatticeCenter :=
  Fintype.piFinset fun _axis => Finset.Icc (-(extent : Int)) extent

def finiteWindow (centers : Finset LatticeCenter) : Set Space :=
  ⋃ center ∈ centers, cube center (1 / 2)

def convertedFraction (converted window : Set Space) : Real :=
  volume.real (converted ∩ window) / volume.real window

/-- Spatial density uses an expanding family of finite coordinate windows,
not division of two infinite volumes or a one-point survival probability. -/
def SpatialDensityAt (converted : Set Space) (fraction : Real) : Prop :=
  MeasurableSet converted /\ 0 <= fraction /\ fraction <= 1 /\
    Filter.Tendsto
      (fun extent => convertedFraction converted (finiteWindow (observationCenters extent)))
      Filter.atTop (nhds fraction)

theorem observation_centers_are_nonempty (extent : Nat) :
    (observationCenters extent).Nonempty := by
  refine ⟨0, Fintype.mem_piFinset.mpr ?_⟩
  intro axis
  simp only [Pi.zero_apply, Finset.mem_Icc]
  constructor <;> omega

theorem distinct_lattice_centers_are_separated (first second : LatticeCenter)
    (different : first ≠ second) : 1 <= dist (centerPosition first) (centerPosition second) := by
  by_contra notSeparated
  have near : dist (centerPosition first) (centerPosition second) < 1 := lt_of_not_ge notSeparated
  apply different
  funext axis
  have coordinate := (dist_le_pi_dist (centerPosition first) (centerPosition second) axis).trans_lt near
  change |(first axis : Real) - (second axis : Real)| < 1 at coordinate
  have lower : (-1 : Int) < first axis - second axis := by exact_mod_cast (abs_lt.mp coordinate).1
  have upper : first axis - second axis < (1 : Int) := by exact_mod_cast (abs_lt.mp coordinate).2
  omega

theorem distinct_cubes_are_disjoint (first second : LatticeCenter)
    (different : first ≠ second) (firstWidth secondWidth : Real)
    (separated : firstWidth + secondWidth <= 1) :
    Disjoint (cube first firstWidth) (cube second secondWidth) :=
  Metric.ball_disjoint_ball
    (separated.trans (distinct_lattice_centers_are_separated first second different))

theorem preconnected_subsets_of_separated_cubes_are_bounded
    (halfWidth : Real) (small : halfWidth < 1 / 2)
    (region : Set Space) (contained : region ⊆ convertedCubes halfWidth)
    (connected : IsPreconnected region) : Bornology.IsBounded region := by
  classical
  by_cases empty : region = ∅
  · simp [empty]
  obtain ⟨point, inRegion⟩ := Set.nonempty_iff_ne_empty.mpr empty
  obtain ⟨center, inCube⟩ := Set.mem_iUnion.mp (contained inRegion)
  let rest : Set Space := ⋃ other, ⋃ (_different : other ≠ center), cube other halfWidth
  have restOpen : IsOpen rest := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have disjoint : Disjoint (cube center halfWidth) rest := by
    apply Set.disjoint_left.mpr
    intro location here elsewhere
    rcases Set.mem_iUnion.mp elsewhere with ⟨other, elsewhere⟩
    rcases Set.mem_iUnion.mp elsewhere with ⟨different, elsewhere⟩
    exact Set.disjoint_left.mp
      (distinct_cubes_are_disjoint center other different.symm halfWidth halfWidth (by linarith))
      here elsewhere
  have cover : region ⊆ cube center halfWidth ∪ rest := by
    intro location inRegion
    obtain ⟨other, inOther⟩ := Set.mem_iUnion.mp (contained inRegion)
    by_cases same : other = center
    · exact Or.inl (same ▸ inOther)
    · exact Or.inr (Set.mem_iUnion_of_mem other (Set.mem_iUnion_of_mem same inOther))
  have inside := connected.subset_left_of_subset_union Metric.isOpen_ball restOpen disjoint cover
    ⟨point, inRegion, inCube⟩
  exact Metric.isBounded_ball.subset inside

theorem separated_cubes_have_actual_finite_clusters
    (halfWidth : Real) (small : halfWidth < 1 / 2) :
    FiniteClusters (convertedCubes halfWidth) := by
  intro point _inConverted
  exact preconnected_subsets_of_separated_cubes_are_bounded halfWidth small _
    (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn

theorem converted_region_intersect_cell_is_the_actual_cube
    (halfWidth : Real) (small : halfWidth < 1 / 2) (center : LatticeCenter) :
    convertedCubes halfWidth ∩ cube center (1 / 2) = cube center halfWidth := by
  classical
  ext point
  constructor
  · rintro ⟨converted, inCell⟩
    obtain ⟨other, inOther⟩ := Set.mem_iUnion.mp converted
    by_cases same : other = center
    · exact same ▸ inOther
    · exact False.elim (Set.disjoint_left.mp
        (distinct_cubes_are_disjoint other center same halfWidth (1 / 2) (by linarith)) inOther inCell)
  · intro inCube
    exact ⟨Set.mem_iUnion_of_mem center inCube, Metric.ball_subset_ball small.le inCube⟩

theorem coordinate_cube_has_actual_volume (center : LatticeCenter)
    (halfWidth : Real) (positive : 0 < halfWidth) :
    volume.real (cube center halfWidth) = (2 * halfWidth) ^ 3 := by
  rw [Measure.real, cube, Real.volume_pi_ball _ positive]
  simp only [Fintype.card_fin, ENNReal.toReal_ofReal (by positivity : 0 <= (2 * halfWidth) ^ 3)]

theorem finite_cube_union_has_actual_volume (centers : Finset LatticeCenter)
    (halfWidth : Real) (positive : 0 < halfWidth) (small : halfWidth <= 1 / 2) :
    volume.real (⋃ center ∈ centers, cube center halfWidth) =
      (centers.card : Real) * (2 * halfWidth) ^ 3 := by
  rw [measureReal_biUnion_finset (μ := (volume : Measure Space))
    (s := centers) (f := fun center => cube center halfWidth)
    (fun first _ second _ different =>
      distinct_cubes_are_disjoint first second different halfWidth halfWidth (by linarith))
    (fun _ _ => Metric.isOpen_ball.measurableSet)
    (fun center _ => by
      change volume (Metric.ball (centerPosition center) halfWidth) ≠ ⊤
      rw [Real.volume_pi_ball _ positive]
      exact ENNReal.ofReal_ne_top)]
  simp_rw [coordinate_cube_has_actual_volume _ _ positive]
  simp

theorem observation_window_has_positive_finite_volume (extent : Nat) :
    0 < volume.real (finiteWindow (observationCenters extent)) /\
      volume (finiteWindow (observationCenters extent)) ≠ ⊤ := by
  have realVolume : volume.real (finiteWindow (observationCenters extent)) =
      ((observationCenters extent).card : Real) := by
    simpa only [finiteWindow, mul_one, one_pow, mul_one_div_cancel (by norm_num : (2 : Real) ≠ 0)]
      using finite_cube_union_has_actual_volume (observationCenters extent) (1 / 2) (by norm_num) le_rfl
  have positive : 0 < volume.real (finiteWindow (observationCenters extent)) := by
    rw [realVolume]
    exact_mod_cast Finset.card_pos.mpr (observation_centers_are_nonempty extent)
  exact ⟨positive, ENNReal.toReal_ne_zero.mp (ne_of_gt positive) |>.2⟩

theorem periodic_converted_fraction_is_computed_from_the_same_region
    (centers : Finset LatticeCenter) (nonemptyCenters : centers.Nonempty)
    (halfWidth : Real) (positive : 0 < halfWidth) (small : halfWidth < 1 / 2) :
    convertedFraction (convertedCubes halfWidth) (finiteWindow centers) = (2 * halfWidth) ^ 3 := by
  have intersection : convertedCubes halfWidth ∩ finiteWindow centers =
      ⋃ center ∈ centers, cube center halfWidth := by
    simp only [finiteWindow, Set.inter_iUnion,
      converted_region_intersect_cell_is_the_actual_cube halfWidth small]
  unfold convertedFraction
  rw [intersection, finite_cube_union_has_actual_volume centers halfWidth positive small.le]
  have windowVolume : volume.real (finiteWindow centers) = (centers.card : Real) := by
    simpa [finiteWindow] using
      finite_cube_union_has_actual_volume centers (1 / 2) (by norm_num) le_rfl
  rw [windowVolume]
  have nonzero : (centers.card : Real) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr nonemptyCenters))
  exact mul_div_cancel_left₀ _ nonzero

theorem periodic_cubes_have_their_actual_spatial_density
    (halfWidth : Real) (positive : 0 < halfWidth) (small : halfWidth < 1 / 2) :
    SpatialDensityAt (convertedCubes halfWidth) ((2 * halfWidth) ^ 3) := by
  refine ⟨(isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet, by positivity, ?_, ?_⟩
  · have bound : 2 * halfWidth <= 1 := by linarith
    simpa using pow_le_pow_left₀ (by positivity : 0 <= 2 * halfWidth) bound 3
  · have constant :
        (fun extent => convertedFraction (convertedCubes halfWidth) (finiteWindow (observationCenters extent))) =
          fun _extent : Nat => (2 * halfWidth) ^ 3 := by
      funext extent
      exact periodic_converted_fraction_is_computed_from_the_same_region
        (observationCenters extent) (observation_centers_are_nonempty extent) halfWidth positive small
    rw [constant]
    exact tendsto_const_nhds

theorem observation_windows_eventually_include_every_coordinate_cell (center : LatticeCenter) :
    ∃ extent : Nat, ∀ later, extent <= later ->
      cube center (1 / 2) ⊆ finiteWindow (observationCenters later) := by
  classical
  let extent : Nat := ∑ axis : Fin 3, (center axis).natAbs
  refine ⟨extent, ?_⟩
  intro later grows
  have selected : center ∈ observationCenters later := by
    apply Fintype.mem_piFinset.mpr
    intro axis
    have coordinateBound : (center axis).natAbs <= extent :=
      Finset.single_le_sum (f := fun coordinate : Fin 3 => (center coordinate).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ axis)
    have integerBound : ((center axis).natAbs : Int) <= (later : Int) := by
      exact_mod_cast coordinateBound.trans grows
    rw [Int.natCast_natAbs] at integerBound
    exact Finset.mem_Icc.mpr (abs_le.mp integerBound)
  intro point inCell
  exact Set.mem_iUnion_of_mem center (Set.mem_iUnion_of_mem selected inCell)

theorem separated_converted_cubes_are_spatially_unbounded
    (halfWidth : Real) (positive : 0 < halfWidth) :
    ¬Bornology.IsBounded (convertedCubes halfWidth) := by
  intro bounded
  obtain ⟨bound, boundedNorm⟩ := bounded.exists_norm_le
  obtain ⟨index, larger⟩ := exists_nat_gt bound
  let center : LatticeCenter := fun _axis => index
  have included : centerPosition center ∈ convertedCubes halfWidth :=
    Set.mem_iUnion_of_mem center (Metric.mem_ball_self positive)
  have coordinateBound := (norm_le_pi_norm (centerPosition center) (0 : Fin 3)).trans
    (boundedNorm _ included)
  change |(index : Real)| <= bound at coordinateBound
  rw [abs_of_nonneg (Nat.cast_nonneg index)] at coordinateBound
  exact (not_le_of_gt larger) coordinateBound

/-- A converted phase is a time-dependent spatial region. No fraction,
cluster size, connectivity verdict, or completed transition is a data field. -/
structure ConversionHistory where
  convertedAt : Real -> Set Space

namespace ConversionHistory

def PhysicalAt (history : ConversionHistory) : Prop :=
  history.convertedAt 0 = ∅ /\
    (∀ time, 0 <= time -> MeasurableSet (history.convertedAt time)) /\
    ∀ earlier later, 0 <= earlier -> earlier <= later ->
      history.convertedAt earlier ⊆ history.convertedAt later

def ArbitrarilyLargeConvertedFraction (history : ConversionHistory) : Prop :=
  history.PhysicalAt /\
    ∀ accuracy : Real, 0 < accuracy ->
      ∃ time : Real, 0 < time /\ ∃ fraction : Real,
        SpatialDensityAt (history.convertedAt time) fraction /\ 1 - accuracy < fraction

def EverPercolates (history : ConversionHistory) : Prop :=
  ∃ time : Real, 0 < time /\ Percolates (history.convertedAt time)

def FiniteClustersAtEveryPositiveTime (history : ConversionHistory) : Prop :=
  ∀ time : Real, 0 < time -> FiniteClusters (history.convertedAt time)

theorem finite_clusters_at_every_time_exclude_percolation (history : ConversionHistory)
    (finiteClusters : history.FiniteClustersAtEveryPositiveTime) : ¬history.EverPercolates := by
  rintro ⟨time, positive, percolates⟩
  exact (finite_clusters_iff_no_percolation _).mp (finiteClusters time positive) percolates

end ConversionHistory

def growingCubeHalfWidth (time : Real) : Real := time / (2 * (time + 1))

def separatedGrowingRegions : ConversionHistory where
  convertedAt := fun time => convertedCubes (growingCubeHalfWidth time)

theorem positive_time_gives_positive_separated_cubes (time : Real) (positive : 0 < time) :
    0 < growingCubeHalfWidth time /\ growingCubeHalfWidth time < 1 / 2 := by
  have denominatorPositive : 0 < 2 * (time + 1) := by positivity
  refine ⟨div_pos positive denominatorPositive, ?_⟩
  exact (div_lt_iff₀ denominatorPositive).mpr (by linarith)

theorem separated_growing_regions_are_physical : separatedGrowingRegions.PhysicalAt := by
  refine ⟨?_, fun _ _ => (isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet, ?_⟩
  · simp [separatedGrowingRegions, growingCubeHalfWidth, convertedCubes, cube]
  · intro earlier later earlierNonnegative ordered
    have laterNonnegative : 0 <= later := earlierNonnegative.trans ordered
    have earlierDenominator : 0 < 2 * (earlier + 1) := by positivity
    have laterDenominator : 0 < 2 * (later + 1) := by positivity
    have radiusOrder : growingCubeHalfWidth earlier <= growingCubeHalfWidth later :=
      (div_le_div_iff₀ earlierDenominator laterDenominator).mpr (by nlinarith)
    intro point converted
    obtain ⟨center, inCube⟩ := Set.mem_iUnion.mp converted
    exact Set.mem_iUnion_of_mem center (Metric.ball_subset_ball radiusOrder inCube)

theorem separated_growing_regions_have_actual_spatial_density
    (time : Real) (positive : 0 < time) :
    SpatialDensityAt (separatedGrowingRegions.convertedAt time) ((2 * growingCubeHalfWidth time) ^ 3) :=
  periodic_cubes_have_their_actual_spatial_density _
    (positive_time_gives_positive_separated_cubes time positive).1
    (positive_time_gives_positive_separated_cubes time positive).2

theorem separated_growing_regions_have_arbitrarily_large_converted_fraction :
    separatedGrowingRegions.ArbitrarilyLargeConvertedFraction := by
  refine ⟨separated_growing_regions_are_physical, ?_⟩
  intro accuracy accuracyPositive
  have timePositive : 0 < 3 / accuracy := by positivity
  refine ⟨3 / accuracy, timePositive, (2 * growingCubeHalfWidth (3 / accuracy)) ^ 3,
    separated_growing_regions_have_actual_spatial_density _ timePositive, ?_⟩
  have radiusValue : 2 * growingCubeHalfWidth (3 / accuracy) = 3 / (3 + accuracy) := by
    unfold growingCubeHalfWidth
    field_simp
  rw [radiusValue, div_pow]
  apply (lt_div_iff₀ (by positivity : 0 < (3 + accuracy) ^ 3)).mpr
  have strictRemainder : 0 < accuracy ^ 2 * (18 + 8 * accuracy + accuracy ^ 2) := by positivity
  nlinarith

theorem separated_growing_regions_have_bounded_connected_components :
    separatedGrowingRegions.FiniteClustersAtEveryPositiveTime := by
  intro time positive
  exact separated_cubes_have_actual_finite_clusters _
    (positive_time_gives_positive_separated_cubes time positive).2

theorem arbitrarily_large_spatial_fraction_can_coexist_with_no_percolation :
    separatedGrowingRegions.ArbitrarilyLargeConvertedFraction /\
      ¬separatedGrowingRegions.EverPercolates /\
      ∀ time, 0 < time -> ¬Bornology.IsBounded (separatedGrowingRegions.convertedAt time) := by
  refine ⟨separated_growing_regions_have_arbitrarily_large_converted_fraction,
    separatedGrowingRegions.finite_clusters_at_every_time_exclude_percolation
      separated_growing_regions_have_bounded_connected_components, ?_⟩
  intro time positive
  exact separated_converted_cubes_are_spatially_unbounded _
    (positive_time_gives_positive_separated_cubes time positive).1

theorem a_bounded_cube_has_infinitely_many_points_without_percolating
    (halfWidth : Real) (positive : 0 < halfWidth) :
    (cube 0 halfWidth).Infinite /\ Bornology.IsBounded (cube 0 halfWidth) /\
      ¬Percolates (cube 0 halfWidth) := by
  let diagonal : Real -> Space := fun value _axis => value
  have injective : Function.Injective diagonal := by
    intro first second equal
    exact congrFun equal (0 : Fin 3)
  have contained : diagonal '' Set.Ioo (-halfWidth) halfWidth ⊆ cube 0 halfWidth := by
    rintro point ⟨value, between, rfl⟩
    apply Metric.mem_ball.mpr
    apply (dist_pi_lt_iff positive).mpr
    intro axis
    simpa [diagonal, centerPosition, Real.dist_eq] using abs_lt.mpr between
  refine ⟨((Set.Ioo_infinite (by linarith : -halfWidth < halfWidth)).image injective.injOn).mono contained,
    Metric.isBounded_ball, bounded_regions_do_not_percolate _ Metric.isBounded_ball⟩

def splitConvertedRegion : Set Space := {point | point 0 ≠ 0}

def negativeDiagonal (parameter : Real) : Space := fun _axis => -(parameter ^ 2 + 1)

theorem negative_diagonal_is_inside_the_split_converted_region (parameter : Real) :
    negativeDiagonal parameter ∈ splitConvertedRegion := by
  change -(parameter ^ 2 + 1) ≠ 0
  exact neg_ne_zero.mpr (ne_of_gt (by positivity))

theorem the_negative_diagonal_is_spatially_unbounded :
    ¬Bornology.IsBounded (Set.range negativeDiagonal) := by
  intro bounded
  obtain ⟨bound, boundedNorm⟩ := bounded.exists_norm_le
  have coordinateBound := (norm_le_pi_norm (negativeDiagonal bound) (0 : Fin 3)).trans
    (boundedNorm _ (Set.mem_range_self bound))
  change |-(bound ^ 2 + 1)| <= bound at coordinateBound
  rw [abs_neg, abs_of_nonneg (by positivity)] at coordinateBound
  nlinarith [sq_nonneg (bound - 1 / 2)]

theorem percolation_does_not_require_the_entire_phase_to_be_connected :
    Percolates splitConvertedRegion /\ ¬IsPreconnected splitConvertedRegion := by
  refine ⟨?_, ?_⟩
  · refine ⟨negativeDiagonal 0, negative_diagonal_is_inside_the_split_converted_region 0, ?_⟩
    intro boundedComponent
    have connectedRange : IsPreconnected (Set.range negativeDiagonal) :=
      isPreconnected_range (by unfold negativeDiagonal; fun_prop)
    have contained : Set.range negativeDiagonal ⊆ splitConvertedRegion := by
      rintro point ⟨parameter, rfl⟩
      exact negative_diagonal_is_inside_the_split_converted_region parameter
    exact the_negative_diagonal_is_spatially_unbounded
      (boundedComponent.subset
        (connectedRange.subset_connectedComponentIn (Set.mem_range_self 0) contained))
  · intro connected
    let left : Set Space := {point | point 0 < 0}
    let right : Set Space := {point | 0 < point 0}
    have leftOpen : IsOpen left := isOpen_Iio.preimage (continuous_apply 0)
    have rightOpen : IsOpen right := isOpen_Ioi.preimage (continuous_apply 0)
    have cover : splitConvertedRegion ⊆ left ∪ right := by
      intro point selected
      exact lt_or_gt_of_ne selected
    have leftExists : (splitConvertedRegion ∩ left).Nonempty := by
      refine ⟨fun _axis => -1, ?_⟩
      norm_num [splitConvertedRegion, left]
    have rightExists : (splitConvertedRegion ∩ right).Nonempty := by
      refine ⟨fun _axis => 1, ?_⟩
      norm_num [splitConvertedRegion, right]
    obtain ⟨point, _inConverted, inLeft, inRight⟩ :=
      connected left right leftOpen rightOpen cover leftExists rightExists
    change point 0 < 0 at inLeft
    change 0 < point 0 at inRight
    exact lt_asymm inLeft inRight

end
end ConvertedRegionGeometry

namespace LightFrontNucleation

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology

abbrev CoordinateSpace := ConvertedRegionGeometry.Space
abbrev EuclideanSpace3 := EuclideanSpace Real (Fin 3)
abbrev Spacetime := Real × CoordinateSpace

def euclideanPoint (point : CoordinateSpace) : EuclideanSpace3 := WithLp.toLp 2 point

/-- Physical light fronts are Euclidean spheres in the flat comoving
coordinates of source p. 14, not the earlier sup-metric cube controls. -/
def sphericalRegion (center : CoordinateSpace) (radius : Real) : Set CoordinateSpace :=
  euclideanPoint ⁻¹' Metric.ball (euclideanPoint center) radius

theorem spherical_region_is_measurable (center : CoordinateSpace) (radius : Real) :
    MeasurableSet (sphericalRegion center radius) :=
  Metric.isOpen_ball.measurableSet.preimage
    (PiLp.volume_preserving_toLp (Fin 3)).measurable

theorem spherical_region_has_actual_coordinate_volume
    (center : CoordinateSpace) (radius : Real) (nonnegative : 0 <= radius) :
    volume.real (sphericalRegion center radius) = (4 * Real.pi / 3) * radius ^ 3 := by
  unfold Measure.real sphericalRegion euclideanPoint
  rw [(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal nonnegative,
    ENNReal.toReal_ofReal (by positivity : 0 <= Real.pi * 4 / 3)]
  ring

structure Background where
  scaleFactor : Real -> Real
  ratePerPhysicalVolumeTime : Real -> Real

namespace Background

def RegularAt (background : Background) : Prop :=
  (∀ time, 0 <= time -> 0 < background.scaleFactor time) /\
    (∀ time, 0 <= time -> 0 <= background.ratePerPhysicalVolumeTime time) /\
    ∀ first last, 0 <= first -> first <= last ->
      IntervalIntegrable (fun time => (background.scaleFactor time)⁻¹) volume first last

def conformalRadius (background : Background) (birth time : Real) : Real :=
  ∫ later in birth..time, (background.scaleFactor later)⁻¹

def bubbleAt (background : Background) (center : CoordinateSpace)
    (birth time : Real) : Set CoordinateSpace :=
  {point | 0 <= birth /\ birth <= time /\
    point ∈ sphericalRegion center (background.conformalRadius birth time)}

def engulfingCentersAt (background : Background) (point : CoordinateSpace)
    (birth time : Real) : Set CoordinateSpace :=
  {center | point ∈ background.bubbleAt center birth time}

theorem nonnegative_conformal_radius (background : Background)
    (regular : background.RegularAt) (birth time : Real)
    (nonnegative : 0 <= birth) (ordered : birth <= time) :
    0 <= background.conformalRadius birth time :=
  intervalIntegral.integral_nonneg ordered
    (fun later between => inv_nonneg.mpr (regular.1 later (nonnegative.trans between.1)).le)

theorem common_light_front_radii_add (background : Background)
    (regular : background.RegularAt) (first middle last : Real)
    (nonnegative : 0 <= first) (firstOrder : first <= middle) (lastOrder : middle <= last) :
    background.conformalRadius first middle + background.conformalRadius middle last =
      background.conformalRadius first last :=
  intervalIntegral.integral_add_adjacent_intervals
    (regular.2.2 first middle nonnegative firstOrder)
    (regular.2.2 middle last (nonnegative.trans firstOrder) lastOrder)

theorem a_birth_inside_a_light_front_remains_inside (background : Background)
    (regular : background.RegularAt) (oldCenter newCenter : CoordinateSpace)
    (oldBirth newBirth time : Real)
    (inside : newCenter ∈ background.bubbleAt oldCenter oldBirth newBirth) :
    background.bubbleAt newCenter newBirth time ⊆ background.bubbleAt oldCenter oldBirth time := by
  rintro point ⟨newNonnegative, toPresent, inNew⟩
  rcases inside with ⟨oldNonnegative, toNew, inOld⟩
  refine ⟨oldNonnegative, toNew.trans toPresent, ?_⟩
  have nearNew := Metric.mem_ball.mp inNew
  have nearOld := Metric.mem_ball.mp inOld
  have near := (dist_triangle (euclideanPoint point) (euclideanPoint newCenter)
    (euclideanPoint oldCenter)).trans_lt (add_lt_add nearNew nearOld)
  rw [add_comm, background.common_light_front_radii_add regular oldBirth newBirth time
    oldNonnegative toNew toPresent] at near
  exact near

theorem pointlike_birth_has_zero_initial_region (background : Background)
    (center : CoordinateSpace) (birth : Real) :
    background.bubbleAt center birth birth = ∅ := by
  ext point
  simp [bubbleAt, conformalRadius, sphericalRegion]

theorem each_light_front_region_is_measurable (background : Background)
    (center : CoordinateSpace) (birth time : Real) :
    MeasurableSet (background.bubbleAt center birth time) := by
  by_cases nonnegative : 0 <= birth
  · by_cases ordered : birth <= time
    · simpa [bubbleAt, nonnegative, ordered] using
        spherical_region_is_measurable center (background.conformalRadius birth time)
    · simp [bubbleAt, ordered]
  · simp [bubbleAt, nonnegative]

theorem light_front_regions_grow_with_time (background : Background)
    (regular : background.RegularAt) (center : CoordinateSpace) (birth earlier later : Real)
    (ordered : earlier <= later) :
    background.bubbleAt center birth earlier ⊆ background.bubbleAt center birth later := by
  rintro point ⟨birthNonnegative, bornBefore, inside⟩
  have elapsed := background.nonnegative_conformal_radius regular earlier later
    (birthNonnegative.trans bornBefore) ordered
  have radii := background.common_light_front_radii_add regular birth earlier later
    birthNonnegative bornBefore ordered
  have radiusOrder : background.conformalRadius birth earlier <=
      background.conformalRadius birth later := by linarith
  exact ⟨birthNonnegative, bornBefore.trans ordered,
    Metric.ball_subset_ball radiusOrder inside⟩

theorem possible_engulfing_centers_are_the_same_spherical_region (background : Background)
    (point : CoordinateSpace) (birth time : Real) :
    background.engulfingCentersAt point birth time = background.bubbleAt point birth time := by
  ext center
  simp only [engulfingCentersAt, bubbleAt, Set.mem_setOf_eq, sphericalRegion,
    Set.mem_preimage, Metric.mem_ball, dist_comm]

/-- Equation (3.15) follows from the actual spherical region and comoving
light travel integral. The standard three-dimensional volume theorem is imported. -/
theorem equation_three_fifteen_is_actual_coordinate_volume (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (birth time : Real)
    (nonnegative : 0 <= birth) (ordered : birth <= time) :
    volume.real (background.engulfingCentersAt point birth time) =
      (4 * Real.pi / 3) * (background.conformalRadius birth time) ^ 3 := by
  rw [background.possible_engulfing_centers_are_the_same_spherical_region]
  have region : background.bubbleAt point birth time =
      sphericalRegion point (background.conformalRadius birth time) := by
    ext location
    simp [bubbleAt, nonnegative, ordered]
  rw [region]
  exact spherical_region_has_actual_coordinate_volume _ _
    (background.nonnegative_conformal_radius regular birth time nonnegative ordered)

def pastConeBirthWeight (background : Background) (point : CoordinateSpace)
    (time birth : Real) : Real :=
  background.ratePerPhysicalVolumeTime birth * background.scaleFactor birth ^ 3 *
    volume.real (background.engulfingCentersAt point birth time)

def meanEngulfingCount (background : Background) (point : CoordinateSpace) (time : Real) : Real :=
  ∫ birth in (0 : Real)..time, background.pastConeBirthWeight point time birth

def FiniteConeIntensityAt (background : Background) (point : CoordinateSpace) (time : Real) : Prop :=
  IntervalIntegrable (background.pastConeBirthWeight point time) volume 0 time

def pastCone (background : Background) (point : CoordinateSpace) (time : Real) : Set Spacetime :=
  {event | point ∈ background.bubbleAt event.2 event.1 time}

/-- The source rate is per physical volume per time. The R^3 Jacobian
converts it to the intensity in comoving birth coordinates. -/
def birthIntensity (background : Background) : Measure Spacetime :=
  (volume.prod volume).withDensity fun event =>
    if 0 <= event.1 then
      ENNReal.ofReal (background.ratePerPhysicalVolumeTime event.1 * background.scaleFactor event.1 ^ 3)
    else 0

def MeasurableRatesAt (background : Background) : Prop :=
  Measurable background.scaleFactor /\ Measurable background.ratePerPhysicalVolumeTime

/-- The remaining measure-integration step is an explicit mathematical
input about this actual past cone and this actual spacetime intensity. -/
def ConeIntensityIntegrationAt (background : Background) (point : CoordinateSpace) (time : Real) : Prop :=
  MeasurableSet (background.pastCone point time) /\
    background.FiniteConeIntensityAt point time /\
    background.birthIntensity (background.pastCone point time) =
      ENNReal.ofReal (background.meanEngulfingCount point time)

theorem integrated_intensity_has_the_source_light_cone_form (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (time : Real)
    (nonnegative : 0 <= time) :
    background.meanEngulfingCount point time =
      ∫ birth in (0 : Real)..time,
        background.ratePerPhysicalVolumeTime birth * background.scaleFactor birth ^ 3 *
          ((4 * Real.pi / 3) * (background.conformalRadius birth time) ^ 3) := by
  apply intervalIntegral.integral_congr
  intro birth between
  rw [Set.uIcc_of_le nonnegative] at between
  unfold pastConeBirthWeight
  rw [background.equation_three_fifteen_is_actual_coordinate_volume regular point birth time
    between.1 between.2]

theorem physical_intensity_is_nonnegative (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (time : Real)
    (nonnegative : 0 <= time) : 0 <= background.meanEngulfingCount point time := by
  apply intervalIntegral.integral_nonneg nonnegative
  intro birth between
  exact mul_nonneg
    (mul_nonneg (regular.2.1 birth between.1)
      (pow_nonneg (regular.1 birth between.1).le 3)) ENNReal.toReal_nonneg

end Background

/-- Real and auxiliary births share the same actual centers, birth times,
and expansion background; their roles are data, not coverage verdicts. -/
structure BirthConfiguration where
  occurs : Nat -> Prop
  realBirth : Nat -> Prop
  bornAt : Nat -> Real
  center : Nat -> CoordinateSpace

namespace BirthConfiguration

def allConvertedAt (births : BirthConfiguration) (background : Background)
    (time : Real) : Set CoordinateSpace :=
  {point | ∃ birth, births.occurs birth /\
    point ∈ background.bubbleAt (births.center birth) (births.bornAt birth) time}

def realConvertedAt (births : BirthConfiguration) (background : Background)
    (time : Real) : Set CoordinateSpace :=
  {point | ∃ birth, births.occurs birth /\ births.realBirth birth /\
    point ∈ background.bubbleAt (births.center birth) (births.bornAt birth) time}

def engulfingBirthsAt (births : BirthConfiguration) (background : Background)
    (point : CoordinateSpace) (time : Real) : Set Nat :=
  {birth | births.occurs birth /\
    point ∈ background.bubbleAt (births.center birth) (births.bornAt birth) time}

def engulfingCountAt (births : BirthConfiguration) (background : Background)
    (point : CoordinateSpace) (time : Real) : Nat :=
  (births.engulfingBirthsAt background point time).ncard

def RealBirthExclusionAt (births : BirthConfiguration) (background : Background) : Prop :=
  ∀ birth, births.occurs birth -> births.realBirth birth ->
    0 <= births.bornAt birth /\
      births.center birth ∉ births.realConvertedAt background (births.bornAt birth)

def FictitiousBirthsAreInteriorAt (births : BirthConfiguration) (background : Background) : Prop :=
  ∀ auxiliary, births.occurs auxiliary -> ¬births.realBirth auxiliary ->
    ∃ real, births.occurs real /\ births.realBirth real /\
      births.center auxiliary ∈
        background.bubbleAt (births.center real) (births.bornAt real) (births.bornAt auxiliary)

theorem actual_births_are_exactly_the_unconverted_births
    (births : BirthConfiguration) (background : Background)
    (exclusion : births.RealBirthExclusionAt background)
    (interior : births.FictitiousBirthsAreInteriorAt background)
    (birth : Nat) (occurs : births.occurs birth) :
    births.realBirth birth ↔
      births.center birth ∉ births.realConvertedAt background (births.bornAt birth) := by
  constructor
  · intro real
    exact (exclusion birth occurs real).2
  · intro outside
    by_contra auxiliary
    obtain ⟨original, originalOccurs, originalReal, inside⟩ := interior birth occurs auxiliary
    exact outside ⟨original, originalOccurs, originalReal, inside⟩

theorem interior_fictitious_births_preserve_the_actual_converted_region
    (births : BirthConfiguration) (background : Background)
    (regular : background.RegularAt) (interior : births.FictitiousBirthsAreInteriorAt background)
    (time : Real) : births.allConvertedAt background time = births.realConvertedAt background time := by
  ext point
  constructor
  · rintro ⟨birth, occurs, engulfed⟩
    by_cases real : births.realBirth birth
    · exact ⟨birth, occurs, real, engulfed⟩
    · obtain ⟨original, originalOccurs, originalReal, nested⟩ := interior birth occurs real
      exact ⟨original, originalOccurs, originalReal,
        background.a_birth_inside_a_light_front_remains_inside regular _ _ _ _ _ nested engulfed⟩
  · rintro ⟨birth, occurs, _real, engulfed⟩
    exact ⟨birth, occurs, engulfed⟩

theorem zero_finite_engulfing_count_iff_no_actual_bubble
    (births : BirthConfiguration) (background : Background)
    (point : CoordinateSpace) (time : Real)
    (finite : (births.engulfingBirthsAt background point time).Finite) :
    births.engulfingCountAt background point time = 0 ↔
      point ∉ births.allConvertedAt background time := by
  rw [engulfingCountAt, Set.ncard_eq_zero finite]
  constructor
  · intro empty ⟨birth, occurs, engulfed⟩
    have member : birth ∈ births.engulfingBirthsAt background point time := ⟨occurs, engulfed⟩
    simp [empty] at member
  · intro absent
    apply Set.eq_empty_of_subset_empty
    intro birth member
    exact (absent ⟨birth, member⟩).elim

def realConversionHistory (births : BirthConfiguration) (background : Background) :
    ConvertedRegionGeometry.ConversionHistory where
  convertedAt := births.realConvertedAt background

theorem actual_converted_regions_are_measurable (births : BirthConfiguration)
    (background : Background) (time : Real) :
    MeasurableSet (births.realConvertedAt background time) := by
  have region : births.realConvertedAt background time =
      ⋃ birth : Nat, ⋃ _occurs : births.occurs birth, ⋃ _real : births.realBirth birth,
        background.bubbleAt (births.center birth) (births.bornAt birth) time := by
    ext point
    simp [realConvertedAt, and_left_comm]
  rw [region]
  exact MeasurableSet.iUnion fun birth => MeasurableSet.iUnion fun _occurs =>
    MeasurableSet.iUnion fun _real => background.each_light_front_region_is_measurable _ _ _

theorem actual_conversion_history_is_physical (births : BirthConfiguration)
    (background : Background) (regular : background.RegularAt) :
    (births.realConversionHistory background).PhysicalAt := by
  refine ⟨?_, fun time _nonnegative => births.actual_converted_regions_are_measurable background time, ?_⟩
  · ext point
    constructor
    · rintro ⟨birth, _occurs, _real, engulfed⟩
      have bornAtZero : births.bornAt birth = 0 := le_antisymm engulfed.2.1 engulfed.1
      rw [bornAtZero, background.pointlike_birth_has_zero_initial_region] at engulfed
      exact engulfed
    · simp
  · intro earlier later _nonnegative ordered point
    rintro ⟨birth, occurs, real, engulfed⟩
    exact ⟨birth, occurs, real,
      background.light_front_regions_grow_with_time regular _ _ _ _ ordered engulfed⟩

def birthsInCell (births : BirthConfiguration) (cell : Set Spacetime) : Set Nat :=
  {birth | births.occurs birth /\ (births.bornAt birth, births.center birth) ∈ cell}

def countInCell (births : BirthConfiguration) (cell : Set Spacetime) : Nat :=
  (births.birthsInCell cell).ncard

theorem a_past_cone_counts_exactly_the_engulfing_births (births : BirthConfiguration)
    (background : Background) (point : CoordinateSpace) (time : Real) :
    births.birthsInCell (background.pastCone point time) =
      births.engulfingBirthsAt background point time := rfl

end BirthConfiguration

structure Ensemble where
  History : Type u
  historyMeasurableSpace : MeasurableSpace History
  law : @Measure History historyMeasurableSpace
  births : History -> BirthConfiguration

attribute [instance] Ensemble.historyMeasurableSpace

namespace Ensemble

def countInCell (ensemble : Ensemble) (cell : Set Spacetime) (history : ensemble.History) : Nat :=
  (ensemble.births history).countInCell cell

def engulfingCount (ensemble : Ensemble) (background : Background)
    (point : CoordinateSpace) (time : Real) (history : ensemble.History) : Nat :=
  (ensemble.births history).engulfingCountAt background point time

/-- Source p. 14 idealizes the extended births as a Poisson point process.
Independence concerns disjoint birth cells, not generally overlapping
engulfing cones or correlated point-survival events. -/
def PoissonBirthProcessAt (ensemble : Ensemble) (background : Background) : Prop :=
  background.MeasurableRatesAt /\ IsProbabilityMeasure ensemble.law /\
    (∀ cell : Set Spacetime, MeasurableSet cell -> background.birthIntensity cell < ⊤ ->
      (∀ᵐ history ∂ensemble.law, ((ensemble.births history).birthsInCell cell).Finite) /\
        Measurable (ensemble.countInCell cell) /\
        ensemble.law.map (ensemble.countInCell cell) =
          poissonMeasure (background.birthIntensity cell).toNNReal) /\
    ∀ count : Nat, ∀ cells : Fin count -> Set Spacetime,
      (∀ index, MeasurableSet (cells index)) ->
      (∀ index, background.birthIntensity (cells index) < ⊤) ->
      Pairwise (fun first second => Disjoint (cells first) (cells second)) ->
      iIndepFun (fun index => ensemble.countInCell (cells index)) ensemble.law

def FictitiousBirthsAreInteriorAt (ensemble : Ensemble) (background : Background) : Prop :=
  ∀ᵐ history ∂ensemble.law, (ensemble.births history).FictitiousBirthsAreInteriorAt background

def RealBirthExclusionAt (ensemble : Ensemble) (background : Background) : Prop :=
  ∀ᵐ history ∂ensemble.law, (ensemble.births history).RealBirthExclusionAt background

def PoissonEngulfingLawAt (ensemble : Ensemble) (background : Background)
    (point : CoordinateSpace) (time : Real) : Prop :=
  (∀ᵐ history ∂ensemble.law, ((ensemble.births history).engulfingBirthsAt background point time).Finite) /\
    Measurable (ensemble.engulfingCount background point time) /\
    ensemble.law.map (ensemble.engulfingCount background point time) =
      poissonMeasure (background.meanEngulfingCount point time).toNNReal

def realSurvivalEvent (ensemble : Ensemble) (background : Background)
    (point : CoordinateSpace) (time : Real) : Set ensemble.History :=
  {history | point ∉ (ensemble.births history).realConvertedAt background time}

def survivalProbability (ensemble : Ensemble) (background : Background)
    (point : CoordinateSpace) (time : Real) : Real :=
  ensemble.law.real (ensemble.realSurvivalEvent background point time)

theorem poisson_birth_cells_determine_the_actual_engulfing_count_law
    (ensemble : Ensemble) (background : Background)
    (point : CoordinateSpace) (time : Real)
    (process : ensemble.PoissonBirthProcessAt background)
    (integration : background.ConeIntensityIntegrationAt point time) :
    ensemble.PoissonEngulfingLawAt background point time := by
  have finiteIntensity : background.birthIntensity (background.pastCone point time) < ⊤ := by
    rw [integration.2.2]
    exact ENNReal.ofReal_lt_top
  obtain ⟨finite, measurable, poisson⟩ :=
    process.2.2.1 (background.pastCone point time) integration.1 finiteIntensity
  refine ⟨finite, measurable, ?_⟩
  rw [integration.2.2] at poisson
  exact poisson

theorem actual_poisson_count_has_the_source_zero_probability
    (ensemble : Ensemble) (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (time : Real)
    (nonnegative : 0 <= time)
    (poisson : ensemble.PoissonEngulfingLawAt background point time) :
    ensemble.law.real {history | ensemble.engulfingCount background point time history = 0} =
      Real.exp (-background.meanEngulfingCount point time) := by
  have countProbability :
      ensemble.law {history | ensemble.engulfingCount background point time history = 0} =
        poissonMeasure (background.meanEngulfingCount point time).toNNReal {0} := by
    rw [← poisson.2.2]
    exact (Measure.map_apply poisson.2.1 (measurableSet_singleton (0 : Nat))).symm
  unfold Measure.real
  rw [countProbability, poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal (poissonPMFReal (background.meanEngulfingCount point time).toNNReal 0)).toReal = _
  simp [poissonPMFReal,
    Real.coe_toNNReal _ (background.physical_intensity_is_nonnegative regular point time nonnegative)]
  positivity

theorem source_poisson_survival_is_the_actual_unconverted_event
    (ensemble : Ensemble) (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (time : Real)
    (nonnegative : 0 <= time)
    (interior : ensemble.FictitiousBirthsAreInteriorAt background)
    (poisson : ensemble.PoissonEngulfingLawAt background point time) :
    ensemble.survivalProbability background point time =
      Real.exp (-background.meanEngulfingCount point time) := by
  have eventsAgree : ensemble.realSurvivalEvent background point time =ᵐ[ensemble.law]
      {history | ensemble.engulfingCount background point time history = 0} := by
    filter_upwards [interior, poisson.1] with history nested finite
    apply propext
    have zero := (ensemble.births history).zero_finite_engulfing_count_iff_no_actual_bubble
      background point time finite
    rw [(ensemble.births history).interior_fictitious_births_preserve_the_actual_converted_region
      background regular nested time] at zero
    exact zero.symm
  unfold survivalProbability Measure.real
  rw [MeasureTheory.measure_congr eventsAgree]
  exact ensemble.actual_poisson_count_has_the_source_zero_probability
    background regular point time nonnegative poisson

theorem equation_three_fourteen_follows_from_actual_nucleation
    (ensemble : Ensemble) (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (time : Real)
    (nonnegative : 0 <= time)
    (process : ensemble.PoissonBirthProcessAt background)
    (interior : ensemble.FictitiousBirthsAreInteriorAt background)
    (integration : background.ConeIntensityIntegrationAt point time) :
    ensemble.survivalProbability background point time =
      Real.exp (-(∫ birth in (0 : Real)..time,
        background.ratePerPhysicalVolumeTime birth * background.scaleFactor birth ^ 3 *
          ((4 * Real.pi / 3) * (background.conformalRadius birth time) ^ 3))) := by
  rw [ensemble.source_poisson_survival_is_the_actual_unconverted_event background regular point time
    nonnegative interior
    (ensemble.poisson_birth_cells_determine_the_actual_engulfing_count_law background point time
      process integration),
    background.integrated_intensity_has_the_source_light_cone_form regular point time nonnegative]

theorem finite_poisson_survival_is_positive_and_at_most_one
    (ensemble : Ensemble) (background : Background)
    (regular : background.RegularAt) (point : CoordinateSpace) (time : Real)
    (nonnegative : 0 <= time)
    (interior : ensemble.FictitiousBirthsAreInteriorAt background)
    (poisson : ensemble.PoissonEngulfingLawAt background point time) :
    0 < ensemble.survivalProbability background point time /\
      ensemble.survivalProbability background point time <= 1 := by
  rw [ensemble.source_poisson_survival_is_the_actual_unconverted_event
    background regular point time nonnegative interior poisson]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (background.physical_intensity_is_nonnegative regular point time nonnegative))⟩

end Ensemble

/-- Source pp. 15-16 uses a retained constant-rate, exponentially expanding
regime. It is not an assertion that an arbitrary background is exactly this
model at every finite time. The tunneling parameters are independent data
until the imported equation (3.19) is supplied. -/
structure LateRegime where
  expansionRate : Real
  scaleNormalization : Real
  zeroTemperatureRate : Real
  falseVacuumDensity : Real
  tunnelingPrefactor : Real
  barrierExponent : Real

namespace LateRegime

def PhysicalParametersAt (regime : LateRegime) : Prop :=
  0 < regime.expansionRate /\ 0 < regime.scaleNormalization /\
    0 < regime.zeroTemperatureRate /\ 0 < regime.falseVacuumDensity /\
    0 < regime.tunnelingPrefactor /\ 0 <= regime.barrierExponent

def retainedBackground (regime : LateRegime) : Background where
  scaleFactor := fun time => regime.scaleNormalization * Real.exp (regime.expansionRate * time)
  ratePerPhysicalVolumeTime := fun _time => regime.zeroTemperatureRate

def timeConstant (regime : LateRegime) : Real :=
  3 * regime.expansionRate ^ 3 / (4 * Real.pi * regime.zeroTemperatureRate)

def expansionPerTimeConstant (regime : LateRegime) : Real :=
  Real.exp (regime.expansionRate * regime.timeConstant)

def rateToExpansionFourthRatio (regime : LateRegime) : Real :=
  regime.zeroTemperatureRate / regime.expansionRate ^ 4

def TunnelingFormulaAt (regime : LateRegime) : Prop :=
  regime.zeroTemperatureRate =
    regime.tunnelingPrefactor * regime.falseVacuumDensity * Real.exp (-regime.barrierExponent)

theorem retained_background_is_regular (regime : LateRegime)
    (physical : regime.PhysicalParametersAt) : regime.retainedBackground.RegularAt := by
  have scalePositive : ∀ time, 0 < regime.retainedBackground.scaleFactor time :=
    fun time => mul_pos physical.2.1 (Real.exp_pos _)
  refine ⟨fun time _ => scalePositive time, fun _ _ => physical.2.2.1.le, ?_⟩
  intro first last _nonnegative _ordered
  have inverseScale : (fun time => (regime.retainedBackground.scaleFactor time)⁻¹) =
      fun time => regime.scaleNormalization⁻¹ * Real.exp (-regime.expansionRate * time) := by
    funext time
    simp [retainedBackground, mul_inv_rev, Real.exp_neg, mul_comm]
  rw [inverseScale]
  have continuous : Continuous
      (fun time : Real => regime.scaleNormalization⁻¹ * Real.exp (-regime.expansionRate * time)) := by
    fun_prop
  exact continuous.intervalIntegrable first last

theorem retained_rates_are_measurable (regime : LateRegime) :
    regime.retainedBackground.MeasurableRatesAt := by
  constructor <;> unfold retainedBackground <;> fun_prop

theorem source_time_constant_is_positive (regime : LateRegime)
    (physical : regime.PhysicalParametersAt) : 0 < regime.timeConstant := by
  have ratePositive := physical.1
  have nucleationPositive := physical.2.2.1
  unfold timeConstant
  positivity

theorem equation_three_eighteen_retains_the_fourth_power (regime : LateRegime) :
    regime.expansionPerTimeConstant =
      Real.exp (3 * regime.expansionRate ^ 4 / (4 * Real.pi * regime.zeroTemperatureRate)) := by
  unfold expansionPerTimeConstant timeConstant
  congr 1
  ring

theorem time_constant_expansion_is_the_actual_scale_factor_ratio
    (regime : LateRegime) (physical : regime.PhysicalParametersAt) (start : Real) :
    regime.retainedBackground.scaleFactor (start + regime.timeConstant) /
        regime.retainedBackground.scaleFactor start = regime.expansionPerTimeConstant := by
  change (regime.scaleNormalization * Real.exp (regime.expansionRate * (start + regime.timeConstant))) /
      (regime.scaleNormalization * Real.exp (regime.expansionRate * start)) =
    Real.exp (regime.expansionRate * regime.timeConstant)
  rw [mul_add, Real.exp_add]
  apply (div_eq_iff (ne_of_gt (mul_pos physical.2.1 (Real.exp_pos _)))).mpr
  ring

def decayFactor (regime : LateRegime) (time : Real) : Real :=
  Real.exp (-regime.expansionRate * time)

def closedIntensityValue (regime : LateRegime) (time : Real) : Real :=
  (4 * Real.pi * regime.zeroTemperatureRate / (3 * regime.expansionRate ^ 3)) *
    (time - 3 / regime.expansionRate * (1 - regime.decayFactor time) +
      3 / (2 * regime.expansionRate) * (1 - regime.decayFactor time ^ 2) -
      1 / (3 * regime.expansionRate) * (1 - regime.decayFactor time ^ 3))

/-- A reconstructed evaluation of the actual source integral. This
technical integral calculation can be proved independently; it is not
stored as a proof or replaced by a free assigned decay curve. -/
def IntensityIntegralCalculationAt (regime : LateRegime) : Prop :=
  ∀ point : CoordinateSpace, ∀ time, 0 <= time ->
    regime.retainedBackground.meanEngulfingCount point time = regime.closedIntensityValue time

def actualExponentCorrection (regime : LateRegime) (point : CoordinateSpace) (time : Real) : Real :=
  time / regime.timeConstant - regime.retainedBackground.meanEngulfingCount point time

def closedExponentCorrection (regime : LateRegime) (time : Real) : Real :=
  (4 * Real.pi * regime.zeroTemperatureRate / (3 * regime.expansionRate ^ 3)) *
    (3 / regime.expansionRate * (1 - regime.decayFactor time) -
      3 / (2 * regime.expansionRate) * (1 - regime.decayFactor time ^ 2) +
      1 / (3 * regime.expansionRate) * (1 - regime.decayFactor time ^ 3))

theorem integrated_source_remainder_is_computed_from_the_same_intensity
    (regime : LateRegime) (physical : regime.PhysicalParametersAt)
    (calculation : regime.IntensityIntegralCalculationAt)
    (point : CoordinateSpace) (time : Real) (nonnegative : 0 <= time) :
    regime.actualExponentCorrection point time = regime.closedExponentCorrection time := by
  unfold actualExponentCorrection
  rw [calculation point time nonnegative]
  unfold timeConstant closedIntensityValue closedExponentCorrection
  field_simp [ne_of_gt physical.1, ne_of_gt physical.2.2.1, ne_of_gt Real.pi_pos]
  ring

theorem initial_source_exponent_correction_is_zero (regime : LateRegime) (point : CoordinateSpace) :
    regime.actualExponentCorrection point 0 = 0 := by
  simp [actualExponentCorrection, Background.meanEngulfingCount]

theorem retained_decay_factor_tends_to_zero (regime : LateRegime)
    (positive : 0 < regime.expansionRate) :
    Filter.Tendsto regime.decayFactor Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun time : Real => Real.exp (-regime.expansionRate * time))
    Filter.atTop (nhds 0)
  have scaled : Filter.Tendsto (fun time : Real => regime.expansionRate * time)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos positive).mpr Filter.tendsto_id
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled

theorem closed_source_correction_converges_to_a_constant (regime : LateRegime)
    (positive : 0 < regime.expansionRate) :
    Filter.Tendsto regime.closedExponentCorrection Filter.atTop
      (nhds (22 * Real.pi * regime.zeroTemperatureRate / (9 * regime.expansionRate ^ 4))) := by
  let polynomial : Real -> Real := fun value =>
    (4 * Real.pi * regime.zeroTemperatureRate / (3 * regime.expansionRate ^ 3)) *
      (3 / regime.expansionRate * (1 - value) -
        3 / (2 * regime.expansionRate) * (1 - value ^ 2) +
        1 / (3 * regime.expansionRate) * (1 - value ^ 3))
  have continuous : Continuous polynomial := by unfold polynomial; fun_prop
  have limit := (continuous.tendsto 0).comp (regime.retained_decay_factor_tends_to_zero positive)
  have atZero : polynomial 0 =
      22 * Real.pi * regime.zeroTemperatureRate / (9 * regime.expansionRate ^ 4) := by
    dsimp [polynomial]
    field_simp [ne_of_gt positive]
    ring
  rw [atZero] at limit
  exact limit

theorem actual_source_correction_converges_after_the_integral_calculation
    (regime : LateRegime) (physical : regime.PhysicalParametersAt)
    (calculation : regime.IntensityIntegralCalculationAt) (point : CoordinateSpace) :
    Filter.Tendsto (regime.actualExponentCorrection point) Filter.atTop
      (nhds (22 * Real.pi * regime.zeroTemperatureRate / (9 * regime.expansionRate ^ 4))) := by
  apply (regime.closed_source_correction_converges_to_a_constant physical.1).congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : Real)] with time nonnegative
  exact (regime.integrated_source_remainder_is_computed_from_the_same_intensity
    physical calculation point time nonnegative).symm

def SourceLateSurvivalAt (regime : LateRegime) (ensemble : Ensemble) (point : CoordinateSpace) : Prop :=
  0 < regime.timeConstant /\
    ∃ correctionLimit : Real,
      Filter.Tendsto (regime.actualExponentCorrection point) Filter.atTop (nhds correctionLimit) /\
      ∀ time, 0 <= time ->
        ensemble.survivalProbability regime.retainedBackground point time =
          Real.exp (-time / regime.timeConstant + regime.actualExponentCorrection point time)

/-- Equations (3.16)-(3.18) hold for the retained late regime. The
correction is computed from the same intensity and converges to a constant;
it is not assumed zero or promoted to a finite-time exact decay law. -/
theorem retained_poisson_model_has_the_source_late_survival_form
    (regime : LateRegime) (physical : regime.PhysicalParametersAt)
    (calculation : regime.IntensityIntegralCalculationAt)
    (ensemble : Ensemble) (point : CoordinateSpace)
    (process : ensemble.PoissonBirthProcessAt regime.retainedBackground)
    (interior : ensemble.FictitiousBirthsAreInteriorAt regime.retainedBackground)
    (integration : ∀ time, 0 <= time ->
      regime.retainedBackground.ConeIntensityIntegrationAt point time) :
    regime.SourceLateSurvivalAt ensemble point := by
  refine ⟨regime.source_time_constant_is_positive physical,
    22 * Real.pi * regime.zeroTemperatureRate / (9 * regime.expansionRate ^ 4),
    regime.actual_source_correction_converges_after_the_integral_calculation physical calculation point, ?_⟩
  intro time nonnegative
  rw [ensemble.source_poisson_survival_is_the_actual_unconverted_event
    regime.retainedBackground (regime.retained_background_is_regular physical) point time nonnegative interior
    (ensemble.poisson_birth_cells_determine_the_actual_engulfing_count_law
      regime.retainedBackground point time process (integration time nonnegative))]
  congr 1
  unfold actualExponentCorrection
  ring

theorem equation_three_nineteen_makes_the_expansion_double_exponential
    (regime : LateRegime)
    (tunneling : regime.TunnelingFormulaAt) :
    regime.expansionPerTimeConstant =
      Real.exp ((3 * regime.expansionRate ^ 4 /
        (4 * Real.pi * regime.tunnelingPrefactor * regime.falseVacuumDensity)) *
          Real.exp regime.barrierExponent) := by
  rw [regime.equation_three_eighteen_retains_the_fourth_power, tunneling]
  rw [Real.exp_neg]
  congr 1
  field_simp

/-- A rate limit alone does not control the integrated correction. This is
an additional mathematical approximation obligation for the original background. -/
def IntegratedIntensityApproximationAt (regime : LateRegime)
    (background : Background) (point : CoordinateSpace) : Prop :=
  ∃ errorLimit : Real,
    Filter.Tendsto
      (fun time => background.meanEngulfingCount point time -
        regime.retainedBackground.meanEngulfingCount point time)
      Filter.atTop (nhds errorLimit)

def exponentCorrectionIn (regime : LateRegime)
    (background : Background) (point : CoordinateSpace) (time : Real) : Real :=
  time / regime.timeConstant - background.meanEngulfingCount point time

def ActualLateSurvivalAt (regime : LateRegime) (background : Background)
    (ensemble : Ensemble) (point : CoordinateSpace) : Prop :=
  0 < regime.timeConstant /\
    ∃ correctionLimit : Real,
      Filter.Tendsto (regime.exponentCorrectionIn background point) Filter.atTop
        (nhds correctionLimit) /\
      ∀ time, 0 <= time ->
        ensemble.survivalProbability background point time =
          Real.exp (-time / regime.timeConstant + regime.exponentCorrectionIn background point time)

theorem integrated_error_control_transfers_the_retained_late_survival
    (regime : LateRegime) (background : Background)
    (actual retained : Ensemble) (point : CoordinateSpace)
    (retainedLaw : regime.SourceLateSurvivalAt retained point)
    (actualLaw : ∀ time, 0 <= time ->
      actual.survivalProbability background point time =
        Real.exp (-background.meanEngulfingCount point time))
    (approximation : regime.IntegratedIntensityApproximationAt background point) :
    regime.ActualLateSurvivalAt background actual point := by
  obtain ⟨positive, correctionLimit, correctionConverges, _retainedProbability⟩ := retainedLaw
  obtain ⟨errorLimit, errorConverges⟩ := approximation
  refine ⟨positive, correctionLimit - errorLimit, ?_, ?_⟩
  · apply (correctionConverges.sub errorConverges).congr'
    apply Filter.Eventually.of_forall
    intro time
    unfold exponentCorrectionIn actualExponentCorrection
    ring
  · intro time nonnegative
    rw [actualLaw time nonnegative]
    congr 1
    unfold exponentCorrectionIn
    ring

theorem controlled_late_survival_tends_to_zero
    (regime : LateRegime) (background : Background) (ensemble : Ensemble)
    (point : CoordinateSpace)
    (sourceLaw : regime.ActualLateSurvivalAt background ensemble point) :
    Filter.Tendsto (ensemble.survivalProbability background point) Filter.atTop (nhds 0) := by
  obtain ⟨positive, correctionLimit, correctionConverges, probability⟩ := sourceLaw
  have scaled : Filter.Tendsto (fun time : Real => regime.timeConstant⁻¹ * time)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (inv_pos.mpr positive)).mpr Filter.tendsto_id
  have decay : Filter.Tendsto (fun time : Real => Real.exp (-time / regime.timeConstant))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_comm] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled
  have limit := decay.mul ((Real.continuous_exp.tendsto correctionLimit).comp correctionConverges)
  have zeroLimit : Filter.Tendsto
      (fun time => Real.exp (-time / regime.timeConstant) *
        Real.exp (regime.exponentCorrectionIn background point time)) Filter.atTop (nhds 0) := by
    simpa using limit
  apply zeroLimit.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : Real)] with time nonnegative
  rw [probability time nonnegative, Real.exp_add]

end LateRegime

namespace Ensemble

/-- A statement about a selected realization at countably many observation
times. It is not inferred from its one-point probabilities or from an a.e. law. -/
def SpatiallyTypicalHistoryAt (ensemble : Ensemble) (background : Background)
    (history : ensemble.History) : Prop :=
  ∀ count : Nat,
    ConvertedRegionGeometry.SpatialDensityAt
      ((ensemble.births history).realConvertedAt background ((count : Real) + 1))
      (1 - ensemble.survivalProbability background 0 ((count : Real) + 1))

/-- The spatial averaging calculation is an explicit mathematical input;
countability permits one common full-measure set of histories. -/
def IntegerTimeSpatialAveragingAt (ensemble : Ensemble) (background : Background) : Prop :=
  ∀ count : Nat, ∀ᵐ history ∂ensemble.law,
    ConvertedRegionGeometry.SpatialDensityAt
      ((ensemble.births history).realConvertedAt background ((count : Real) + 1))
      (1 - ensemble.survivalProbability background 0 ((count : Real) + 1))

theorem countable_spatial_averages_give_almost_sure_joint_typicality
    (ensemble : Ensemble) (background : Background)
    (averaging : ensemble.IntegerTimeSpatialAveragingAt background) :
    ∀ᵐ history ∂ensemble.law, ensemble.SpatiallyTypicalHistoryAt background history :=
  ae_all_iff.mpr averaging

theorem decay_and_selected_spatial_averaging_give_nearly_complete_conversion
    (ensemble : Ensemble) (background : Background) (regular : background.RegularAt)
    (history : ensemble.History) (typical : ensemble.SpatiallyTypicalHistoryAt background history)
    (decay : Filter.Tendsto (ensemble.survivalProbability background 0) Filter.atTop (nhds 0)) :
    ((ensemble.births history).realConversionHistory background).ArbitrarilyLargeConvertedFraction := by
  refine ⟨(ensemble.births history).actual_conversion_history_is_physical background regular, ?_⟩
  intro accuracy positive
  have clocks : Filter.Tendsto (fun count : Nat => (count : Real) + 1) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun count : Nat =>
      le_add_of_nonneg_right (by norm_num : (0 : Real) <= 1))
    exact tendsto_natCast_atTop_atTop
  have small := (decay.comp clocks).eventually (gt_mem_nhds positive)
  obtain ⟨count, small⟩ := small.exists
  refine ⟨(count : Real) + 1, by positivity,
    1 - ensemble.survivalProbability background 0 ((count : Real) + 1),
    typical count, ?_⟩
  change ensemble.survivalProbability background 0 ((count : Real) + 1) < accuracy at small
  linarith

theorem decay_and_spatial_averaging_give_almost_sure_nearly_complete_conversion
    (ensemble : Ensemble) (background : Background) (regular : background.RegularAt)
    (averaging : ensemble.IntegerTimeSpatialAveragingAt background)
    (decay : Filter.Tendsto (ensemble.survivalProbability background 0) Filter.atTop (nhds 0)) :
    ∀ᵐ history ∂ensemble.law,
      ((ensemble.births history).realConversionHistory background).ArbitrarilyLargeConvertedFraction := by
  filter_upwards [ensemble.countable_spatial_averages_give_almost_sure_joint_typicality background averaging]
    with history typical
  exact ensemble.decay_and_selected_spatial_averaging_give_nearly_complete_conversion
    background regular history typical decay

end Ensemble

/-- The actual and retained ensembles are distinct model data. A selected
actual history supplies the paper's converted region; probabilities remain
ensemble quantities and do not become claims about that selected history. -/
structure SourceData where
  ratePerPhysicalVolumeTime : Real -> Real
  zeroTemperatureRate : Real
  tunnelingPrefactor : Real
  barrierExponent : Real
  actualEnsemble : Ensemble.{u}
  actualHistory : actualEnsemble.History
  retainedEnsemble : Ensemble.{u}

namespace Countermodels

def unitStaticBackground : Background where
  scaleFactor := fun _ => 1
  ratePerPhysicalVolumeTime := fun _ => 1

theorem unit_static_light_front_engulfs_its_origin :
    (0 : CoordinateSpace) ∈ unitStaticBackground.bubbleAt 0 0 1 := by
  norm_num [Background.bubbleAt, Background.conformalRadius, unitStaticBackground,
    sphericalRegion]
  exact Real.zero_lt_one

/-- This configuration deliberately violates local finiteness. It tests
the natural-number count's totalization, not a realization of a Poisson process. -/
def infiniteCoincidentBirths : BirthConfiguration where
  occurs := fun birth => birth ∈ (Set.univ : Set Nat)
  realBirth := fun birth => birth ∈ (Set.univ : Set Nat)
  bornAt := fun _ => 0
  center := fun _ => 0

theorem every_coincident_birth_engulfs_the_same_point :
    infiniteCoincidentBirths.engulfingBirthsAt unitStaticBackground 0 1 = Set.univ := by
  ext birth
  change (birth ∈ (Set.univ : Set Nat) /\
    (0 : CoordinateSpace) ∈ unitStaticBackground.bubbleAt 0 0 1) ↔ birth ∈ Set.univ
  simp [unit_static_light_front_engulfs_its_origin]

theorem zero_natural_count_without_local_finiteness_does_not_mean_survival :
    ((infiniteCoincidentBirths.engulfingBirthsAt unitStaticBackground 0 1).Infinite /\
      infiniteCoincidentBirths.engulfingCountAt unitStaticBackground 0 1 = 0) /\
      ¬((0 : CoordinateSpace) ∉
        infiniteCoincidentBirths.allConvertedAt unitStaticBackground 1) := by
  have infinite : (infiniteCoincidentBirths.engulfingBirthsAt
      unitStaticBackground 0 1).Infinite := by
    rw [every_coincident_birth_engulfs_the_same_point]
    exact Set.infinite_univ
  refine ⟨⟨infinite, infinite.ncard⟩, ?_⟩
  intro absent
  exact absent ⟨0, Set.mem_univ 0, unit_static_light_front_engulfs_its_origin⟩

/-- A single auxiliary birth without an enclosing real birth. Both regions
are computed from this configuration and the same light-front background. -/
def isolatedAuxiliaryBirth : BirthConfiguration where
  occurs := fun birth => birth ∈ ({0} : Set Nat)
  realBirth := fun birth => birth ∈ (∅ : Set Nat)
  bornAt := fun _ => 0
  center := fun _ => 0

theorem an_auxiliary_label_alone_does_not_preserve_the_converted_region :
    ((isolatedAuxiliaryBirth.engulfingBirthsAt unitStaticBackground 0 1).Finite /\
      isolatedAuxiliaryBirth.occurs 0 /\ ¬isolatedAuxiliaryBirth.realBirth 0) /\
      ¬(isolatedAuxiliaryBirth.allConvertedAt unitStaticBackground 1 =
        isolatedAuxiliaryBirth.realConvertedAt unitStaticBackground 1) := by
  have finite : (isolatedAuxiliaryBirth.engulfingBirthsAt
      unitStaticBackground 0 1).Finite :=
    (Set.finite_singleton 0).subset (fun _ member => member.1)
  refine ⟨⟨finite, Set.mem_singleton 0, Set.notMem_empty 0⟩, ?_⟩
  intro equalRegions
  have covered : (0 : CoordinateSpace) ∈
      isolatedAuxiliaryBirth.allConvertedAt unitStaticBackground 1 :=
    ⟨0, Set.mem_singleton 0, unit_static_light_front_engulfs_its_origin⟩
  rw [equalRegions] at covered
  obtain ⟨birth, _occurs, real, _engulfed⟩ := covered
  exact Set.notMem_empty birth real

def rescaledStaticBackground : Background where
  scaleFactor := fun _ => 2
  ratePerPhysicalVolumeTime := fun _ => 1

theorem rescaled_static_background_is_regular : rescaledStaticBackground.RegularAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro time _nonnegative
    norm_num [rescaledStaticBackground]
  · intro time _nonnegative
    norm_num [rescaledStaticBackground]
  · intro first last _nonnegative _ordered
    exact intervalIntegrable_const (c := (2 : Real)⁻¹)

theorem rescaled_static_light_front_radius (birth time : Real) :
    rescaledStaticBackground.conformalRadius birth time = (time - birth) / 2 := by
  simp [Background.conformalRadius, rescaledStaticBackground, div_eq_mul_inv]

/-- Deliberately incorrect comparison: the source rate is applied directly
to coordinate volume, omitting the physical-volume Jacobian. -/
def coordinateOnlyMean (background : Background) (point : CoordinateSpace) (time : Real) : Real :=
  ∫ birth in (0 : Real)..time,
    background.ratePerPhysicalVolumeTime birth *
      volume.real (background.engulfingCentersAt point birth time)

theorem unit_reverse_cubic_integral :
    (∫ birth in (0 : Real)..1, (1 - birth) ^ 3) = (1 / 4 : Real) := by
  rw [intervalIntegral.integral_comp_sub_left (fun value : Real => value ^ 3) 1]
  norm_num [integral_pow]
  change (1 : Real) ^ 4 - 0 ^ 4 = 1
  norm_num

theorem rescaled_background_has_its_actual_integrated_intensity :
    rescaledStaticBackground.meanEngulfingCount 0 1 = Real.pi / 3 := by
  rw [rescaledStaticBackground.integrated_intensity_has_the_source_light_cone_form
    rescaled_static_background_is_regular 0 1 (by norm_num)]
  calc
    _ = ∫ birth in (0 : Real)..1, (4 * Real.pi / 3) * (1 - birth) ^ 3 := by
      apply intervalIntegral.integral_congr
      intro birth _between
      dsimp only
      rw [rescaled_static_light_front_radius]
      dsimp [rescaledStaticBackground]
      ring
    _ = (4 * Real.pi / 3) * (∫ birth in (0 : Real)..1, (1 - birth) ^ 3) :=
      intervalIntegral.integral_const_mul _ _
    _ = Real.pi / 3 := by
      rw [unit_reverse_cubic_integral]
      ring

theorem omitted_jacobian_has_a_different_integrated_intensity :
    coordinateOnlyMean rescaledStaticBackground 0 1 = Real.pi / 24 := by
  unfold coordinateOnlyMean
  calc
    _ = ∫ birth in (0 : Real)..1, (Real.pi / 6) * (1 - birth) ^ 3 := by
      apply intervalIntegral.integral_congr
      intro birth between
      rw [Set.uIcc_of_le (by norm_num : (0 : Real) <= 1)] at between
      dsimp only
      rw [rescaledStaticBackground.equation_three_fifteen_is_actual_coordinate_volume
        rescaled_static_background_is_regular 0 birth 1 between.1 between.2,
        rescaled_static_light_front_radius]
      dsimp [rescaledStaticBackground]
      ring
    _ = (Real.pi / 6) * (∫ birth in (0 : Real)..1, (1 - birth) ^ 3) :=
      intervalIntegral.integral_const_mul _ _
    _ = Real.pi / 24 := by
      rw [unit_reverse_cubic_integral]
      ring

theorem coordinate_volume_alone_does_not_supply_the_physical_nucleation_intensity :
    (rescaledStaticBackground.RegularAt /\
      rescaledStaticBackground.meanEngulfingCount 0 1 = Real.pi / 3) /\
      ¬(coordinateOnlyMean rescaledStaticBackground 0 1 =
        rescaledStaticBackground.meanEngulfingCount 0 1) := by
  refine ⟨⟨rescaled_static_background_is_regular,
    rescaled_background_has_its_actual_integrated_intensity⟩, ?_⟩
  rw [omitted_jacobian_has_a_different_integrated_intensity,
    rescaled_background_has_its_actual_integrated_intensity]
  have positive := Real.pi_pos
  linarith

/-- Positive parameters with unit prefactor and a large barrier, but a
rate-to-expansion ratio too large to produce even one e-fold per time constant.
This tests the tunneling formula alone, not Guth's sufficient-supercooling setup. -/
def largeBarrierFastNucleation : LateRegime where
  expansionRate := 1
  scaleNormalization := 1
  zeroTemperatureRate := 3 / Real.pi
  falseVacuumDensity := (3 / Real.pi) * Real.exp 10
  tunnelingPrefactor := 1
  barrierExponent := 10

theorem large_barrier_control_has_positive_physical_parameters :
    largeBarrierFastNucleation.PhysicalParametersAt := by
  dsimp [LateRegime.PhysicalParametersAt, largeBarrierFastNucleation]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

theorem large_barrier_control_retains_the_imported_tunneling_formula :
    largeBarrierFastNucleation.TunnelingFormulaAt := by
  dsimp [LateRegime.TunnelingFormulaAt, largeBarrierFastNucleation]
  rw [Real.exp_neg]
  field_simp

theorem large_barrier_control_has_a_short_expansion_time :
    largeBarrierFastNucleation.timeConstant = 1 / 4 := by
  dsimp [LateRegime.timeConstant, largeBarrierFastNucleation]
  field_simp [Real.pi_ne_zero]

theorem tunneling_form_and_a_large_barrier_do_not_guarantee_large_expansion :
    (largeBarrierFastNucleation.PhysicalParametersAt /\
      largeBarrierFastNucleation.TunnelingFormulaAt /\
      largeBarrierFastNucleation.tunnelingPrefactor = 1 /\
      largeBarrierFastNucleation.barrierExponent = 10) /\
      ¬(Real.exp 1 <= largeBarrierFastNucleation.expansionPerTimeConstant) := by
  refine ⟨⟨large_barrier_control_has_positive_physical_parameters,
    large_barrier_control_retains_the_imported_tunneling_formula, rfl, rfl⟩, ?_⟩
  apply not_le.mpr
  unfold LateRegime.expansionPerTimeConstant
  rw [large_barrier_control_has_a_short_expansion_time]
  apply Real.exp_lt_exp.mpr
  norm_num [largeBarrierFastNucleation]

/-- Actual probability-law controls, not proposed realizations of Guth's
spatial Poisson process. They isolate invalid general probability inferences. -/
def exponentialControlLaw : Measure Real := expMeasure 1

theorem exponential_control_is_normalized : IsProbabilityMeasure exponentialControlLaw :=
  isProbabilityMeasure_expMeasure Real.zero_lt_one

theorem exponential_control_cumulative_probability (threshold : Real)
    (nonnegative : 0 <= threshold) :
    exponentialControlLaw.real (Set.Iic threshold) = 1 - Real.exp (-threshold) := by
  letI := exponential_control_is_normalized
  rw [← cdf_eq_real]
  change cdf (expMeasure 1) threshold = _
  simp [cdf_expMeasure_eq Real.zero_lt_one, nonnegative]

theorem exponential_control_survival_probability (threshold : Real)
    (nonnegative : 0 <= threshold) :
    exponentialControlLaw.real (Set.Ioi threshold) = Real.exp (-threshold) := by
  letI := exponential_control_is_normalized
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    exponential_control_cumulative_probability threshold nonnegative]
  ring

def delayedLifetimeSurvival (time : Real) : Real :=
  exponentialControlLaw.real {lifetime | time < 1 + lifetime}

def delayedExponentCorrection (time : Real) : Real :=
  Real.log (delayedLifetimeSurvival time) + time

theorem delayed_lifetime_has_actual_late_survival (time : Real) (late : 1 <= time) :
    delayedLifetimeSurvival time = Real.exp (-time + 1) := by
  have event : {lifetime : Real | time < 1 + lifetime} = Set.Ioi (time - 1) := by
    ext lifetime
    simp only [Set.mem_setOf_eq, Set.mem_Ioi]
    constructor <;> intro ordered <;> linarith
  rw [delayedLifetimeSurvival, event,
    exponential_control_survival_probability (time - 1) (by linarith)]
  congr 1
  ring

theorem delayed_lifetime_has_nonzero_late_correction (time : Real) (late : 1 <= time) :
    delayedExponentCorrection time = 1 := by
  rw [delayedExponentCorrection, delayed_lifetime_has_actual_late_survival time late,
    Real.log_exp]
  ring

theorem delayed_lifetime_correction_converges :
    Filter.Tendsto delayedExponentCorrection Filter.atTop (nhds 1) := by
  apply (tendsto_const_nhds : Filter.Tendsto (fun _ : Real => (1 : Real)) Filter.atTop (nhds 1)).congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : Real)] with time late
  exact (delayed_lifetime_has_nonzero_late_correction time late).symm

theorem a_convergent_exponent_correction_does_not_give_exact_exponential_decay :
    (IsProbabilityMeasure exponentialControlLaw /\
      Filter.Tendsto delayedExponentCorrection Filter.atTop (nhds 1) /\
      ∀ time, 1 <= time ->
        delayedLifetimeSurvival time = Real.exp (-time + delayedExponentCorrection time)) /\
      ¬(∀ time, 0 <= time -> delayedLifetimeSurvival time = Real.exp (-time)) := by
  refine ⟨⟨exponential_control_is_normalized, delayed_lifetime_correction_converges, ?_⟩, ?_⟩
  · intro time late
    rw [delayed_lifetime_has_nonzero_late_correction time late]
    exact delayed_lifetime_has_actual_late_survival time late
  · intro exactDecay
    have wrong := exactDecay 2 (by norm_num)
    rw [delayed_lifetime_has_actual_late_survival 2 (by norm_num)] at wrong
    have exponents := Real.exp_injective wrong
    norm_num at exponents

def globallySwitchedRegion (sample : Real) : Set CoordinateSpace :=
  if sample <= 1 then Set.univ else ∅

def pointConversionProbability (point : CoordinateSpace) : Real :=
  exponentialControlLaw.real {sample | point ∈ globallySwitchedRegion sample}

theorem global_switch_has_identical_nontrivial_point_probabilities (point : CoordinateSpace) :
    pointConversionProbability point = 1 - Real.exp (-1) := by
  have event : {sample : Real | point ∈ globallySwitchedRegion sample} = Set.Iic 1 := by
    ext sample
    by_cases selected : sample <= 1 <;> simp [globallySwitchedRegion, selected]
  rw [pointConversionProbability, event,
    exponential_control_cumulative_probability 1 (by norm_num)]

theorem global_switch_probability_is_strictly_between_zero_and_one :
    0 < pointConversionProbability 0 /\ pointConversionProbability 0 < 1 := by
  rw [global_switch_has_identical_nontrivial_point_probabilities]
  have positive := Real.exp_pos (-1)
  have belowOne : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  constructor <;> linarith

theorem full_space_has_unit_spatial_density :
    ConvertedRegionGeometry.SpatialDensityAt (Set.univ : Set CoordinateSpace) 1 := by
  refine ⟨MeasurableSet.univ, by norm_num, le_rfl, ?_⟩
  have fractions :
      (fun extent => ConvertedRegionGeometry.convertedFraction Set.univ
        (ConvertedRegionGeometry.finiteWindow (ConvertedRegionGeometry.observationCenters extent))) =
      fun _ : Nat => (1 : Real) := by
    funext extent
    unfold ConvertedRegionGeometry.convertedFraction
    rw [Set.univ_inter, div_self (ne_of_gt
      (ConvertedRegionGeometry.observation_window_has_positive_finite_volume extent).1)]
  rw [fractions]
  exact tendsto_const_nhds

theorem empty_space_has_zero_spatial_density :
    ConvertedRegionGeometry.SpatialDensityAt (∅ : Set CoordinateSpace) 0 := by
  refine ⟨MeasurableSet.empty, le_rfl, by norm_num, ?_⟩
  simp [ConvertedRegionGeometry.convertedFraction]

theorem every_global_switch_realization_has_actual_spatial_density (sample : Real) :
    ConvertedRegionGeometry.SpatialDensityAt (globallySwitchedRegion sample)
      (if sample <= 1 then 1 else 0) := by
  by_cases selected : sample <= 1
  · simpa [globallySwitchedRegion, selected] using full_space_has_unit_spatial_density
  · simpa [globallySwitchedRegion, selected] using empty_space_has_zero_spatial_density

theorem point_probabilities_do_not_determine_a_realized_spatial_density :
    (IsProbabilityMeasure exponentialControlLaw /\
      (∀ point, pointConversionProbability point = pointConversionProbability 0) /\
      0 < pointConversionProbability 0 /\ pointConversionProbability 0 < 1 /\
      ∀ sample, ConvertedRegionGeometry.SpatialDensityAt (globallySwitchedRegion sample)
        (if sample <= 1 then 1 else 0)) /\
      ¬(∃ sample, ConvertedRegionGeometry.SpatialDensityAt
        (globallySwitchedRegion sample) (pointConversionProbability 0)) := by
  obtain ⟨positive, belowOne⟩ := global_switch_probability_is_strictly_between_zero_and_one
  refine ⟨⟨exponential_control_is_normalized, ?_, positive, belowOne,
    every_global_switch_realization_has_actual_spatial_density⟩, ?_⟩
  · intro point
    rw [global_switch_has_identical_nontrivial_point_probabilities,
      global_switch_has_identical_nontrivial_point_probabilities]
  · rintro ⟨sample, alleged⟩
    have value := tendsto_nhds_unique
      (every_global_switch_realization_has_actual_spatial_density sample).2.2.2 alleged.2.2.2
    by_cases selected : sample <= 1
    · simp only [if_pos selected] at value
      exact (ne_of_lt belowOne) value.symm
    · simp only [if_neg selected] at value
      exact (ne_of_gt positive) value.symm

theorem exponential_control_has_no_zero_atom :
    exponentialControlLaw {(0 : Real)} = 0 := by
  letI := exponential_control_is_normalized
  have lowerNull : exponentialControlLaw.real (Set.Iic 0) = 0 := by
    simpa only [neg_zero, Real.exp_zero, sub_self] using
      exponential_control_cumulative_probability (0 : Real) le_rfl
  have included : ({(0 : Real)} : Set Real) ⊆ Set.Iic 0 := by
    intro value member
    simpa only [Set.mem_singleton_iff.mp member] using (le_rfl : (0 : Real) <= 0)
  have singletonNull : exponentialControlLaw.real {(0 : Real)} = 0 :=
    le_antisymm ((measureReal_mono included).trans_eq lowerNull) measureReal_nonneg
  exact (measureReal_eq_zero_iff (μ := exponentialControlLaw) (s := {(0 : Real)})).mp singletonNull

def nullExceptionalRegion (sample : Real) : Set CoordinateSpace :=
  if sample = 0 then ∅ else Set.univ

theorem null_exceptional_region_has_almost_sure_unit_density :
    ∀ᵐ sample ∂exponentialControlLaw,
      ConvertedRegionGeometry.SpatialDensityAt (nullExceptionalRegion sample) 1 := by
  have nonzero : ∀ᵐ sample ∂exponentialControlLaw, sample ≠ 0 := by
    apply ae_iff.mpr
    simpa using exponential_control_has_no_zero_atom
  filter_upwards [nonzero] with sample nonzero
  simpa [nullExceptionalRegion, nonzero] using full_space_has_unit_spatial_density

theorem almost_sure_spatial_density_does_not_select_a_typical_history :
    (IsProbabilityMeasure exponentialControlLaw /\
      (∀ᵐ sample ∂exponentialControlLaw,
        ConvertedRegionGeometry.SpatialDensityAt (nullExceptionalRegion sample) 1) /\
      ConvertedRegionGeometry.SpatialDensityAt (nullExceptionalRegion 0) 0) /\
      ¬ConvertedRegionGeometry.SpatialDensityAt (nullExceptionalRegion 0) 1 := by
  have zeroDensity : ConvertedRegionGeometry.SpatialDensityAt (nullExceptionalRegion 0) 0 := by
    simpa [nullExceptionalRegion] using empty_space_has_zero_spatial_density
  refine ⟨⟨exponential_control_is_normalized,
    null_exceptional_region_has_almost_sure_unit_density, zeroDensity⟩, ?_⟩
  intro alleged
  have incompatible : (0 : Real) = 1 := tendsto_nhds_unique zeroDensity.2.2.2 alleged.2.2.2
  norm_num at incompatible

end Countermodels

end
end LightFrontNucleation

/-- Typed token for Guth's explicitly imported Kibble production mechanism. -/
inductive GuthDefectFormationSource where
  | importedKibbleBubbleCoalescenceMechanism
deriving DecidableEq, Repr

/--
Typed source token for Guth's local sub-horizon patch argument. The token is
separate from the imported Kibble mechanism and from graceful-exit failure.
-/
inductive GuthInflationaryPatchDerivation where
  | localSubhorizonPatchExpansionAndProblemTransfer
deriving DecidableEq, Repr

/--
Typed source token for Guth's slow-nucleation, percolation, and
thermalization-failure route. It is separate from the local patch argument
and from the imported Kibble bubble-coalescence mechanism.
-/
inductive GuthBubbleCompletionDerivation where
  | slowNucleationPercolationAndThermalizationFailure
deriving DecidableEq, Repr

/-- Guth's separate comparison of patch success with the same mechanism's exit failure. -/
inductive GuthInflationBubbleHandoffDerivation where
  | localPatchSlowNucleationSameMechanismComparison
deriving DecidableEq, Repr

/-- Paper-local carrier types for Guth's cosmological vocabulary. -/
structure CosmologyTypes where
  Model : Type u
  InitialCondition : Type u
  Target : Type u
  Mechanism : Type u
  Consequence : Type u
  Region : Type u
  Phase : Type u
  Quantity : Type u
  Defect : Type u
  Bubble : Type u
  HiggsOrientation : Type u
  Rate : Type u

namespace StandardFlatnessFormulaReadout

namespace Countermodels

def NamedFlatnessFineTuningAt
    (readout : StandardFlatnessFormulaReadout) : Prop :=
  ∃ temperature : Real,
    0 < temperature ∧
      readout.RelativeDensityDeviationAt temperature = 0

def wrongNamedFlatnessFineTuning :
    StandardFlatnessFormulaReadout where
  newtonConstantValue := 1
  planckMassValue := 1
  curvatureSignValue := 1
  totalEntropyValue := 1
  presentCurvatureRadiusValue := 1
  presentHubbleValue := 1
  photonEntropyValue := 1
  neutrinoEntropyValue := 1
  temperatureDerivativeValueAtTemperature := fun _ => 1
  effectiveRelativisticDegreesValueAtTemperature := fun _ => 1
  curvatureParameterValueAtTemperature := fun _ => 1
  scaleFactorValueAtTemperature := fun _ => 1
  entropyDensityValueAtTemperature := fun _ => 1
  energyDensityValueAtTemperature := fun _ => 1
  criticalDensityValueAtTemperature := fun _ => 1

/-- A named fine-tuning output need not retain the source's Friedmann,
entropy, curvature, or relative-density formulas. -/
theorem named_flatness_fine_tuning_does_not_supply_source_formulas :
    NamedFlatnessFineTuningAt wrongNamedFlatnessFineTuning /\
      ¬wrongNamedFlatnessFineTuning.SourceFormulaAt := by
  refine ⟨⟨1, by norm_num, by norm_num [RelativeDensityDeviationAt,
    wrongNamedFlatnessFineTuning]⟩, ?_⟩
  intro formulas
  rcases formulas with
    ⟨_domain, _curvature, _planck, _equationTen, _equationEleven,
      _equationTwelve, photonBound, _equationFourteen, _equationFifteen,
        _equationSixteen⟩
  norm_num [EquationTwoThirteenPhotonEntropyAt,
    wrongNamedFlatnessFineTuning] at photonBound

end Countermodels

end StandardFlatnessFormulaReadout

namespace RadiationHorizon

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Countermodels

theorem a_finite_particle_horizon_does_not_imply_a_future_event_horizon :
    (∀ reception : Real, 0 < reception →
      ∃ coordinate : Real, ¬Reachable 1 reception coordinate) ∧
    ¬(∃ emission : Real, 0 < emission ∧ ∃ coordinate : Real,
      ∀ reception : Real, emission < reception → ¬SignalFrom 1 emission reception coordinate) := by
  constructor
  · intro reception positive
    exact ⟨conformalTime 1 reception,
      (every_finite_epoch_has_both_reachable_and_unreachable_sources 1 reception
        (by norm_num) positive).2⟩
  · rintro ⟨emission, positive, coordinate, noSignal⟩
    obtain ⟨reception, later, signal⟩ :=
      every_fixed_comoving_source_can_send_a_new_signal_at_any_regular_epoch
        1 coordinate emission (by norm_num) positive
    exact noSignal reception later signal

end Countermodels

end
end RadiationHorizon

namespace StandardHorizonFormulaReadout

namespace Countermodels

def NamedStandardHorizonCalculationAt
    (readout : StandardHorizonFormulaReadout) : Prop :=
  ∃ time : Real,
    0 < time ∧
      readout.horizonDistanceValueAt time <
        readout.observedRegionRadiusValueAt time

def wrongNamedStandardHorizonCalculation :
    StandardHorizonFormulaReadout where
  planckMassValue := 1
  gammaValue := 1
  effectiveRelativisticDegreesValue := 1
  presentEntropyDensityValue := 1
  presentPhotonTemperatureValue := 1
  presentObservedRadiusValue := 1
  temperatureValueAt := fun _ => 1
  scaleFactorValueAt := fun _ => 1
  entropyDensityValueAtTemperature := fun _ => 1
  observedRegionRadiusValueAt := fun _ => 2

set_option backward.isDefEq.respectTransparency false in
/-- A named horizon calculation need not retain the source's light-cone
integral, entropy rescaling, or volume-ratio equations. -/
theorem
    named_standard_problem_calculation_does_not_supply_horizon_formulas :
    NamedStandardHorizonCalculationAt wrongNamedStandardHorizonCalculation /\
      ¬wrongNamedStandardHorizonCalculation.SourceFormulaAt := by
  refine ⟨⟨1, by norm_num, by norm_num [horizonDistanceValueAt,
    lightConeIntegralFromZeroValueAt, wrongNamedStandardHorizonCalculation]⟩,
    ?_⟩
  intro formulas
  have horizonEquation := formulas.2.2.1 1 (by norm_num)
  have radiationEquation := horizonEquation.2.2
  norm_num [horizonDistanceValueAt, lightConeIntegralFromZeroValueAt,
    wrongNamedStandardHorizonCalculation] at radiationEquation

end Countermodels

end StandardHorizonFormulaReadout

/--
Selected real-valued content of Guth's preprint p. 19 monopole calculation.
Equations (4.1)-(4.4) retain the causal bubble-size bound, the explicitly
order-of-magnitude monopole-density estimate, Preskill's independent
observational abundance bound, and the resulting coalescence-temperature
bound. The order-one estimate is an explicit paper-local relation rather
than an exact identification of monopole density with inverse bubble volume.
-/
structure MonopoleHorizonFormulaReadout where
  planckMassValue : Real
  gammaValue : Real
  coalescenceTimeValue : Real
  coalescenceTemperatureValue : Real
  bubbleRadiusValue : Real
  monopoleDensityValue : Real
  photonDensityValue : Real
  monopoleDensityEstimateFactorValue : Real
  monopoleDensityOrderToleranceValue : Real
  zetaThreeValue : Real
  preskillTemperatureBoundValue : Real
  criticalTemperatureValue : Real
  orderUnityEstimateFactorAt : Real → Prop

namespace MonopoleHorizonFormulaReadout

/-- Positive physical domain for the selected horizon and abundance data. -/
def FormulaDomainAt (readout : MonopoleHorizonFormulaReadout) : Prop :=
  0 < readout.planckMassValue ∧
    0 < readout.gammaValue ∧
      0 < readout.coalescenceTimeValue ∧
        0 < readout.coalescenceTemperatureValue ∧
          0 < readout.bubbleRadiusValue ∧
            0 < readout.monopoleDensityValue ∧
              0 < readout.photonDensityValue ∧
                0 < readout.monopoleDensityEstimateFactorValue ∧
                  0 < readout.monopoleDensityOrderToleranceValue ∧
                    0 < readout.zetaThreeValue ∧
                      0 < readout.preskillTemperatureBoundValue ∧
                        0 < readout.criticalTemperatureValue

/-- Preprint p. 19, equation (4.1): the bubble radius is horizon bounded. -/
def EquationFourOneBubbleHorizonBoundAt
    (readout : MonopoleHorizonFormulaReadout) : Prop :=
  readout.bubbleRadiusValue < 2 * readout.coalescenceTimeValue ∧
    2 * readout.coalescenceTimeValue =
      readout.planckMassValue /
        (readout.gammaValue * readout.coalescenceTemperatureValue ^ 2)

/--
Preprint p. 19, equation (4.2): an order-one Kibble estimate bounds the
monopole density, while the inverse bubble volume strictly exceeds the
printed horizon-derived density scale.
-/
def EquationFourTwoMonopoleDensityEstimateAt
    (readout : MonopoleHorizonFormulaReadout) : Prop :=
  1 ≤ readout.monopoleDensityOrderToleranceValue ∧
    1 / readout.monopoleDensityOrderToleranceValue ≤
        readout.monopoleDensityEstimateFactorValue ∧
      readout.monopoleDensityEstimateFactorValue ≤
          readout.monopoleDensityOrderToleranceValue ∧
        readout.orderUnityEstimateFactorAt
            readout.monopoleDensityEstimateFactorValue ∧
          readout.monopoleDensityValue =
              readout.monopoleDensityEstimateFactorValue /
                readout.bubbleRadiusValue ^ 3 ∧
            1 / readout.bubbleRadiusValue ^ 3 >
              readout.gammaValue ^ 3 *
                readout.coalescenceTemperatureValue ^ 6 /
                  readout.planckMassValue ^ 3

/-- Preprint p. 19, equation (4.3): Preskill's observational abundance bound. -/
def EquationFourThreePreskillAbundanceBoundAt
    (readout : MonopoleHorizonFormulaReadout) : Prop :=
  readout.monopoleDensityValue / readout.photonDensityValue <
    1 / (10 : Real) ^ 24

/--
Preprint p. 19, equation (4.4): Guth's original horizon estimate combines
the photon-density normalization with Preskill's bound.
-/
def EquationFourFourCoalescenceTemperatureBoundAt
    (readout : MonopoleHorizonFormulaReadout) : Prop :=
  readout.preskillTemperatureBoundValue =
      Real.rpow
        ((1 / (10 : Real) ^ 24 * Real.pi ^ 2) /
          (2 * readout.zetaThreeValue))
        ((1 : Real) / 3) *
        (readout.planckMassValue / readout.gammaValue) ∧
    readout.coalescenceTemperatureValue <
      readout.preskillTemperatureBoundValue

/-- The paper's example requires approximately four orders of supercooling. -/
def FourOrderSupercoolingEstimateAt
    (readout : MonopoleHorizonFormulaReadout) : Prop :=
  (10 : Real) ^ 4 ≤
    readout.criticalTemperatureValue /
      readout.preskillTemperatureBoundValue

/-- The source-level horizon route retains each displayed calculation. -/
def SourceFormulaAt (readout : MonopoleHorizonFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationFourOneBubbleHorizonBoundAt ∧
      readout.EquationFourTwoMonopoleDensityEstimateAt ∧
        readout.EquationFourThreePreskillAbundanceBoundAt ∧
          readout.EquationFourFourCoalescenceTemperatureBoundAt ∧
            readout.FourOrderSupercoolingEstimateAt

theorem source_formula_retains_horizon_radius_and_density_estimate
    (readout : MonopoleHorizonFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.EquationFourOneBubbleHorizonBoundAt ∧
      readout.EquationFourTwoMonopoleDensityEstimateAt :=
  ⟨source.2.1, source.2.2.1⟩

namespace Countermodels

def NamedMonopoleHorizonBoundAt
    (readout : MonopoleHorizonFormulaReadout) : Prop :=
  readout.bubbleRadiusValue < 2 * readout.coalescenceTimeValue

def namedBoundWithoutPrintedEquations : MonopoleHorizonFormulaReadout where
  planckMassValue := 1
  gammaValue := 1
  coalescenceTimeValue := 1
  coalescenceTemperatureValue := 1
  bubbleRadiusValue := 1
  monopoleDensityValue := 1
  photonDensityValue := 1
  monopoleDensityEstimateFactorValue := 1
  monopoleDensityOrderToleranceValue := 1
  zetaThreeValue := 1
  preskillTemperatureBoundValue := 1
  criticalTemperatureValue := 1
  orderUnityEstimateFactorAt := fun factor => factor = 1

theorem named_monopole_horizon_bound_does_not_supply_printed_formulas :
    NamedMonopoleHorizonBoundAt namedBoundWithoutPrintedEquations ∧
      ¬namedBoundWithoutPrintedEquations.SourceFormulaAt := by
  refine ⟨by norm_num [NamedMonopoleHorizonBoundAt,
    namedBoundWithoutPrintedEquations], ?_⟩
  intro source
  have horizon := source.2.1.2
  norm_num [namedBoundWithoutPrintedEquations] at horizon

def horizonRadiusWithoutMonopoleDensity : MonopoleHorizonFormulaReadout where
  planckMassValue := 2
  gammaValue := 1
  coalescenceTimeValue := 1
  coalescenceTemperatureValue := 1
  bubbleRadiusValue := 1
  monopoleDensityValue := 0
  photonDensityValue := 1
  monopoleDensityEstimateFactorValue := 1
  monopoleDensityOrderToleranceValue := 1
  zetaThreeValue := 1
  preskillTemperatureBoundValue := 1
  criticalTemperatureValue := 1
  orderUnityEstimateFactorAt := fun factor => factor = 1

theorem bubble_horizon_bound_does_not_supply_monopole_density_estimate :
    horizonRadiusWithoutMonopoleDensity.EquationFourOneBubbleHorizonBoundAt ∧
      ¬(horizonRadiusWithoutMonopoleDensity
        |>.EquationFourTwoMonopoleDensityEstimateAt) := by
  constructor
  · norm_num [EquationFourOneBubbleHorizonBoundAt,
      horizonRadiusWithoutMonopoleDensity]
  · intro estimate
    have density := estimate.2.2.2.2.1
    norm_num [horizonRadiusWithoutMonopoleDensity] at density

def densityEstimateWithoutPreskillObservation :
    MonopoleHorizonFormulaReadout where
  planckMassValue := 2
  gammaValue := 1
  coalescenceTimeValue := 1
  coalescenceTemperatureValue := 1
  bubbleRadiusValue := 1
  monopoleDensityValue := 1
  photonDensityValue := 1
  monopoleDensityEstimateFactorValue := 1
  monopoleDensityOrderToleranceValue := 1
  zetaThreeValue := 1
  preskillTemperatureBoundValue := 1
  criticalTemperatureValue := 1
  orderUnityEstimateFactorAt := fun factor => factor = 1

theorem horizon_density_estimate_does_not_supply_preskill_observational_bound :
    (densityEstimateWithoutPreskillObservation
      |>.EquationFourOneBubbleHorizonBoundAt) ∧
      (densityEstimateWithoutPreskillObservation
        |>.EquationFourTwoMonopoleDensityEstimateAt) ∧
        ¬(densityEstimateWithoutPreskillObservation
          |>.EquationFourThreePreskillAbundanceBoundAt) := by
  norm_num [EquationFourOneBubbleHorizonBoundAt,
    EquationFourTwoMonopoleDensityEstimateAt,
    EquationFourThreePreskillAbundanceBoundAt,
    densityEstimateWithoutPreskillObservation]

end Countermodels

end MonopoleHorizonFormulaReadout

/--
The later Tye-Guth calculation replaces rather than proves the stronger
coarse horizon estimate. Its separately selected real-valued data retain
preprint p. 20 equation (4.5).
-/
structure StrongTransitionMonopoleRevisionReadout where
  coarseHorizonTemperatureBoundValue : Real
  revisedStrongTransitionBoundValue : Real
  coalescenceTemperatureValue : Real

namespace StrongTransitionMonopoleRevisionReadout

def EquationFourFiveStrongTransitionBoundAt
    (readout : StrongTransitionMonopoleRevisionReadout) : Prop :=
  readout.revisedStrongTransitionBoundValue = 2 * (10 : Real) ^ 11 ∧
    readout.coalescenceTemperatureValue <
      readout.revisedStrongTransitionBoundValue

def CoarseHorizonEstimateSatisfiedAt
    (readout : StrongTransitionMonopoleRevisionReadout) : Prop :=
  readout.coalescenceTemperatureValue <
    readout.coarseHorizonTemperatureBoundValue

def SourceRevisionAt
    (readout : StrongTransitionMonopoleRevisionReadout) : Prop :=
  0 < readout.coarseHorizonTemperatureBoundValue ∧
    readout.coarseHorizonTemperatureBoundValue <
        readout.revisedStrongTransitionBoundValue ∧
      readout.EquationFourFiveStrongTransitionBoundAt

namespace Countermodels

def revisedBoundWithoutCoarseEstimate :
    StrongTransitionMonopoleRevisionReadout where
  coarseHorizonTemperatureBoundValue := (10 : Real) ^ 10
  revisedStrongTransitionBoundValue := 2 * (10 : Real) ^ 11
  coalescenceTemperatureValue := (10 : Real) ^ 11

theorem revised_strong_transition_bound_does_not_imply_coarse_horizon_estimate :
    revisedBoundWithoutCoarseEstimate.SourceRevisionAt ∧
      ¬(revisedBoundWithoutCoarseEstimate
        |>.CoarseHorizonEstimateSatisfiedAt) := by
  norm_num [SourceRevisionAt, EquationFourFiveStrongTransitionBoundAt,
    CoarseHorizonEstimateSatisfiedAt, revisedBoundWithoutCoarseEstimate]

end Countermodels

end StrongTransitionMonopoleRevisionReadout

/--
Selected real-valued content of Guth's false-vacuum Friedmann calculation.
The readout keeps equations (3.5) and (3.8)-(3.13) paper-local: the shared
inflation framework only receives the physical outputs after this source
calculation has been retained. The relative-error witness preserves the
printed approximate cooling law without choosing a universal meaning for
Guth's `simeq`.
-/
structure FalseVacuumExpansionFormulaReadout where
  newtonConstantValue : Real
  falseVacuumEnergyDensityValue : Real
  energyDensityValueAtTemperature : Real -> Real
  densityApproximationRelativeErrorBoundValue : Real
  effectiveRelativisticDegreesValueAtTemperature : Real -> Real
  curvatureParameterValueAtTemperature : Real -> Real
  temperatureValueAt : Real -> Real
  temperatureDerivativeValueAt : Real -> Real
  selectedHaltedCurvatureValue : Real
  selectedHaltedDegreesOfFreedomValue : Real
  criticalCurvatureValue : Real
  minimumTemperatureValue : Real
  coolingRateValue : Real
  coolingNormalizationValue : Real
  coolingRelativeErrorBoundValue : Real
  scaleFactorValueAt : Real -> Real
  scaleFactorDerivativeValueAt : Real -> Real
  scaleFactorNormalizationValue : Real
  adiabaticTemperatureScaleFactorConstantValue : Real
  hubbleValueAt : Real -> Real

namespace FalseVacuumExpansionFormulaReadout

/--
The positive real domain needed by the displayed square roots, ratios, and
expansion branch. The approximation bound is selected by the paper-local
readout rather than fixed globally.
-/
def FormulaDomainAt
    (readout : FalseVacuumExpansionFormulaReadout) : Prop :=
  0 < readout.newtonConstantValue /\
    0 < readout.falseVacuumEnergyDensityValue /\
      0 < readout.densityApproximationRelativeErrorBoundValue /\
        readout.densityApproximationRelativeErrorBoundValue < 1 /\
          0 < readout.selectedHaltedDegreesOfFreedomValue /\
            0 < readout.criticalCurvatureValue /\
              0 < readout.coolingRateValue /\
                0 < readout.coolingNormalizationValue /\
                  0 < readout.coolingRelativeErrorBoundValue /\
                    readout.coolingRelativeErrorBoundValue < 1 /\
                      0 < readout.scaleFactorNormalizationValue /\
                        0 <
                          readout.adiabaticTemperatureScaleFactorConstantValue

/--
Preprint p. 11, equation (3.5): after the transition supercools toward a
metastable false vacuum, the radiation density is shifted by `rho_0`.
The paper calls this a good approximation after ignoring mass thresholds, so
the displayed formula is retained with a selected relative-error witness.
-/
def EquationThreeFiveAt
    (readout : FalseVacuumExpansionFormulaReadout)
    (temperature : Real) : Prop :=
  let idealizedDensity :=
    Real.pi ^ 2 / 30 *
        readout.effectiveRelativisticDegreesValueAtTemperature temperature *
        temperature ^ 4 +
      readout.falseVacuumEnergyDensityValue
  0 < temperature /\
    0 <
      readout.effectiveRelativisticDegreesValueAtTemperature temperature /\
      0 < idealizedDensity /\
        abs
            (readout.energyDensityValueAtTemperature temperature /
                idealizedDensity -
              1) <=
          readout.densityApproximationRelativeErrorBoundValue

/--
Preprint p. 12, equation (3.8): the temperature-form Friedmann equation with
the radiation, curvature, and false-vacuum terms kept separately visible.
-/
def EquationThreeEightAt
    (readout : FalseVacuumExpansionFormulaReadout)
    (time : Real) : Prop :=
  let temperature := readout.temperatureValueAt time
  0 <= time /\
    0 < temperature /\
      0 <
        readout.effectiveRelativisticDegreesValueAtTemperature temperature /\
        (readout.temperatureDerivativeValueAt time / temperature) ^ 2 =
          4 * Real.pi ^ 3 / 45 * readout.newtonConstantValue *
              readout.effectiveRelativisticDegreesValueAtTemperature
                temperature *
                temperature ^ 4 -
            readout.curvatureParameterValueAtTemperature temperature *
              temperature ^ 2 +
              8 * Real.pi / 3 * readout.newtonConstantValue *
                readout.falseVacuumEnergyDensityValue

/-- Preprint p. 12, equation (3.9): the critical curvature value. -/
def EquationThreeNineAt
    (readout : FalseVacuumExpansionFormulaReadout) : Prop :=
  readout.criticalCurvatureValue =
    8 * Real.pi ^ 2 * Real.sqrt 30 / 45 *
      readout.newtonConstantValue *
        Real.sqrt
          (readout.selectedHaltedDegreesOfFreedomValue *
            readout.falseVacuumEnergyDensityValue)

/--
Preprint p. 12, equation (3.10): in the `epsilon > epsilon_0` branch the
expansion halts at the displayed minimum temperature and then contracts.
-/
def EquationThreeTenAt
    (readout : FalseVacuumExpansionFormulaReadout) : Prop :=
  readout.criticalCurvatureValue <
      readout.selectedHaltedCurvatureValue /\
    0 <=
      (readout.selectedHaltedCurvatureValue /
          readout.criticalCurvatureValue) ^ 2 -
        1 /\
      readout.minimumTemperatureValue ^ 4 =
        30 * readout.falseVacuumEnergyDensityValue /
            (Real.pi ^ 2 *
              readout.selectedHaltedDegreesOfFreedomValue) *
          (readout.selectedHaltedCurvatureValue /
                readout.criticalCurvatureValue +
              Real.sqrt
                ((readout.selectedHaltedCurvatureValue /
                    readout.criticalCurvatureValue) ^ 2 -
                  1)) ^ 2

/--
The literal dominance condition preceding equation (3.11): the false-vacuum
term on the right-hand side of (3.8) is positive and exceeds the magnitudes of
the radiation and curvature terms.
-/
def FalseVacuumTermDominatesAt
    (readout : FalseVacuumExpansionFormulaReadout)
    (time : Real) : Prop :=
  let temperature := readout.temperatureValueAt time
  let vacuumTerm :=
    8 * Real.pi / 3 * readout.newtonConstantValue *
      readout.falseVacuumEnergyDensityValue
  0 <= time /\
    0 < temperature /\
      0 <
        readout.effectiveRelativisticDegreesValueAtTemperature temperature /\
        0 < vacuumTerm /\
          abs
              (4 * Real.pi ^ 3 / 45 * readout.newtonConstantValue *
                readout.effectiveRelativisticDegreesValueAtTemperature
                  temperature *
                  temperature ^ 4) <
            vacuumTerm /\
            abs
                (readout.curvatureParameterValueAtTemperature temperature *
                  temperature ^ 2) <
              vacuumTerm

/--
Preprint pp. 12-13, equations (3.11)-(3.13): in the unchecked
`epsilon < epsilon_0` branch, vacuum dominance gives approximately
exponential cooling, `chi^2 = (8 pi / 3) G rho_0`, exponential scale-factor
growth, and `H = Rdot / R = chi`. The cooling approximation is a bounded
relative error, not an exact equality.
-/
def UncheckedExpansionFormulaAt
    (readout : FalseVacuumExpansionFormulaReadout)
    (time : Real) : Prop :=
  let temperature := readout.temperatureValueAt time
  readout.curvatureParameterValueAtTemperature temperature <
      readout.criticalCurvatureValue /\
    readout.FalseVacuumTermDominatesAt time /\
      readout.coolingRateValue ^ 2 =
        8 * Real.pi / 3 * readout.newtonConstantValue *
          readout.falseVacuumEnergyDensityValue /\
        abs
            (temperature /
                (readout.coolingNormalizationValue *
                  Real.exp (-readout.coolingRateValue * time)) -
              1) <=
          readout.coolingRelativeErrorBoundValue /\
          readout.scaleFactorValueAt time =
            readout.scaleFactorNormalizationValue *
              Real.exp (readout.coolingRateValue * time) /\
            0 < readout.scaleFactorValueAt time /\
              readout.scaleFactorValueAt time * temperature =
                readout.adiabaticTemperatureScaleFactorConstantValue /\
                readout.hubbleValueAt time =
                  readout.scaleFactorDerivativeValueAt time /
                    readout.scaleFactorValueAt time /\
                  readout.hubbleValueAt time = readout.coolingRateValue

/--
The source-level false-vacuum calculation retains the density law, the
temperature Friedmann equation, both curvature branches, and a nonempty
unchecked-expansion regime. The universal clauses keep equations (3.5) and
(3.8) from collapsing to a single decorative numerical example.
-/
def SourceFormulaAt
    (readout : FalseVacuumExpansionFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    (forall temperature, 0 < temperature ->
      readout.EquationThreeFiveAt temperature) /\
      (forall time, 0 <= time ->
        readout.EquationThreeEightAt time) /\
        readout.EquationThreeNineAt /\
          readout.EquationThreeTenAt /\
            exists time, readout.UncheckedExpansionFormulaAt time

namespace Countermodels

def NamedExponentialExpansionAt
    (readout : FalseVacuumExpansionFormulaReadout) : Prop :=
  ∃ time : Real,
    0 ≤ time ∧
      0 < readout.scaleFactorValueAt time ∧
        0 < readout.scaleFactorDerivativeValueAt time

noncomputable def wrongNamedExpansion : FalseVacuumExpansionFormulaReadout where
  newtonConstantValue := 1
  falseVacuumEnergyDensityValue := 1
  energyDensityValueAtTemperature := fun _ => 0
  densityApproximationRelativeErrorBoundValue := 1 / 2
  effectiveRelativisticDegreesValueAtTemperature := fun _ => 1
  curvatureParameterValueAtTemperature := fun _ => 0
  temperatureValueAt := fun _ => 1
  temperatureDerivativeValueAt := fun _ => 0
  selectedHaltedCurvatureValue := 2
  selectedHaltedDegreesOfFreedomValue := 1
  criticalCurvatureValue := 1
  minimumTemperatureValue := 1
  coolingRateValue := 1
  coolingNormalizationValue := 1
  coolingRelativeErrorBoundValue := 1 / 2
  scaleFactorValueAt := fun _ => 1
  scaleFactorDerivativeValueAt := fun _ => 1
  scaleFactorNormalizationValue := 1
  adiabaticTemperatureScaleFactorConstantValue := 1
  hubbleValueAt := fun _ => 1

theorem named_exponential_expansion_does_not_supply_false_vacuum_source_formulas :
    NamedExponentialExpansionAt wrongNamedExpansion /\
      ¬wrongNamedExpansion.SourceFormulaAt := by
  constructor
  · exact ⟨0, by norm_num, by norm_num [wrongNamedExpansion],
      by norm_num [wrongNamedExpansion]⟩
  · intro formulas
    have densityEquation := formulas.2.1 1 (by norm_num)
    have densityApproximation := densityEquation.2.2.2
    norm_num [wrongNamedExpansion] at densityApproximation

end Countermodels

end FalseVacuumExpansionFormulaReadout

inductive GuthBubbleTheory where
  | oldInflationTheory

inductive GuthBubbleWorld where
  | selectedFalseVacuumCosmology

inductive GuthInflationaryTheory where
  | localPatchInflationTheory

inductive GuthInflationaryWorld where
  | selectedExpandedPatchCosmology

inductive GuthDefectFormationTheory where
  | grandUnifiedMonopoleProduction

inductive GuthDefectFormationWorld where
  | selectedGrandUnifiedTransition

/--
Paper-local physical semantics. Fields contain data and predicates, never
proofs of unresolved claims or desired conclusions.
-/
structure InflationFramework (T : CosmologyTypes.{u}) where
  standardModel : T.Model
  inflationaryMechanism : T.Mechanism
  sharpNucleationModification : T.Mechanism
  horizonTarget : T.Target
  flatnessTarget : T.Target
  monopoleTarget : T.Target
  inhomogeneityConsequence : T.Consequence
  incompleteTransitionConsequence : T.Consequence
  baryonNumber : T.Quantity
  falseVacuumEnergyDensity : T.Phase → Real
  falseVacuumPressure : T.Phase → Real
  supercoolingTemperatureValueAt : T.InitialCondition → T.Phase → Real
  reheatTemperatureValueAt : T.InitialCondition → T.Phase → Real
  entropyScaleFactorValueAt : T.InitialCondition → T.Phase → Real
  standardFlatnessFormulaReadout : StandardFlatnessFormulaReadout
  standardFlatnessFormulaReadoutRepresentsAt :
    StandardFlatnessFormulaReadout -> T.InitialCondition -> Prop
  standardHorizonFormulaReadout : StandardHorizonFormulaReadout
  standardHorizonFormulaReadoutRepresentsAt :
    StandardHorizonFormulaReadout -> T.InitialCondition -> Prop
  monopoleHorizonFormulaReadout : MonopoleHorizonFormulaReadout
  monopoleHorizonFormulaReadoutRepresentsAt :
    MonopoleHorizonFormulaReadout → T.Defect → T.Phase → Prop
  strongTransitionMonopoleRevisionReadout :
    StrongTransitionMonopoleRevisionReadout
  strongTransitionMonopoleRevisionReadoutRepresentsAt :
    StrongTransitionMonopoleRevisionReadout →
      T.InitialCondition → T.Phase → Prop
  falseVacuumExpansionFormulaReadout : FalseVacuumExpansionFormulaReadout
  nucleationDataAt : T.InitialCondition -> T.Phase -> LightFrontNucleation.SourceData.{u}
  nucleationRateRoleAt : T.InitialCondition -> T.Phase -> T.Rate
  formulaNewtonConstantRepresentsAt : Real -> Prop
  formulaEnergyDensityRepresentsAt :
    (Real -> Real) -> T.Phase -> Prop
  formulaEffectiveRelativisticDegreesRepresentsAt :
    (Real -> Real) -> T.Phase -> Prop
  formulaCurvatureParameterRepresentsAt :
    (Real -> Real) -> T.InitialCondition -> Prop
  formulaTemperatureEvolutionRepresentsAt :
    (Real -> Real) -> T.InitialCondition -> Prop
  formulaTemperatureDerivativeRepresentsAt :
    (Real -> Real) -> T.InitialCondition -> Prop
  formulaScaleFactorEvolutionRepresentsAt :
    (Real -> Real) -> T.InitialCondition -> Prop
  formulaScaleFactorDerivativeRepresentsAt :
    (Real -> Real) -> T.InitialCondition -> Prop
  formulaHubbleEvolutionRepresentsAt :
    (Real -> Real) -> T.InitialCondition -> Prop

  admissibleInitial : T.Model → T.InitialCondition → Prop
  naturalInitial : T.Model → T.InitialCondition → Prop
  targetObtains :
    T.Model → T.InitialCondition → T.Target → Prop
  mechanismApplies :
    T.Mechanism → T.Model → T.InitialCondition → Prop
  mechanismProduces :
    T.Mechanism → T.Model → T.InitialCondition → T.Target → Prop
  sideEffect :
    T.Mechanism → T.Model → T.InitialCondition →
      T.Consequence → Prop
  unacceptable : T.Model → T.Consequence → Prop

  belowPlanckInitialConditions : T.InitialCondition → Prop
  radiationDominated : T.Model → T.InitialCondition → Prop
  adiabaticExpansion : T.Model → T.InitialCondition → Prop
  robertsonWalkerDescription : T.Model → T.InitialCondition → Prop
  homogeneousInitialState : T.InitialCondition → Prop
  isotropicInitialState : T.InitialCondition → Prop
  thermalInitialState : T.InitialCondition → Prop
  observedRegionHasManyCausallyDisconnectedPrecursors :
    T.InitialCondition → Prop
  equalTemperatureAcrossDisconnectedPrecursors :
    T.InitialCondition → Prop
  initialHubbleValueFineTuned : T.InitialCondition → Prop
  conservedCurvatureParameterStartlinglySmall :
    T.InitialCondition → Prop

  nonadiabaticEntropyProduction : T.InitialCondition → Prop
  entropyAmplificationSufficientForFlatness :
    T.InitialCondition → Prop
  entropyAmplificationSufficientForHorizon :
    T.InitialCondition → Prop
  horizonStillExists : T.InitialCondition → Prop
  horizonMovedBeyondObservedScale : T.InitialCondition → Prop
  nearlyCriticalDensityProduced : T.InitialCondition → Prop

  firstOrderPhaseTransition : T.Phase → Prop
  lowNucleationRate : T.Rate → T.Phase → Prop
  supercoolsByRequiredAmount :
    T.InitialCondition → T.Phase → Prop
  latentHeatReleased : T.Phase → Prop
  reheatsNearCriticalTemperature : T.InitialCondition → T.Phase → Prop
  entropyDensityAmplified : T.InitialCondition → T.Phase → Prop
  scaleFactorContinuousDuringReheating :
    T.InitialCondition → T.Phase → Prop
  metastableFalseVacuum : T.Phase → Prop
  falseVacuumEnergyDominates :
    T.InitialCondition → T.Phase → Prop
  falseVacuumLorentzInvariant : T.Phase → Prop
  exponentialCooling : T.InitialCondition → Prop
  exponentialExpansion : T.InitialCondition → Prop
  bubbleNucleationIsTunneling : T.Phase → Prop
  zeroTemperatureNucleationVerySmall : T.Rate → T.Phase → Prop
  hugeExpansionBeforeTransitionPlausible :
    T.InitialCondition → T.Phase → Prop

  chaoticGlobalInitialStateAllowed : T.InitialCondition → Prop
  hotLocalRegion : T.Region → T.InitialCondition → Prop
  localThermalizationExpected : T.Region → Prop
  anisotropyDampingImported : T.Region → Prop
  inhomogeneityDampingExpected : T.Region → Prop
  locallyHomogeneous : T.Region → Prop
  locallyIsotropic : T.Region → Prop
  locallyThermal : T.Region → Prop
  localScaleBelowHorizon : T.Region → Prop
  inflationExpandsPatchBeyondObservedRegion :
    T.Region → T.InitialCondition → Prop
  globalInitialHomogeneityRequired : T.InitialCondition → Prop

  strictlyConserved : T.Quantity → Prop
  presentValueMeasurable : T.Quantity → T.InitialCondition → Prop
  dilutedBelowMeasurability :
    T.Quantity → T.InitialCondition → Prop
  exactBaryonConservation : T.InitialCondition → Prop
  grandUnifiedBaryonViolation : T.InitialCondition → Prop
  baryogenesisAfterReheating : T.InitialCondition → Prop
  exactConservationMakesScenarioUntenable :
    T.Quantity → T.InitialCondition → Prop
  baryonObjectionAvoided : T.InitialCondition → Prop

  grandUnifiedTransition : T.Phase → Prop
  higgsOrientationIn : T.Bubble → T.HiggsOrientation
  bubbleBelongsToTransition : T.Bubble → T.Phase → Prop
  bubblesInContact : T.Bubble → T.Bubble → Prop
  higgsOrientationsUncorrelated :
    T.HiggsOrientation → T.HiggsOrientation → Prop
  bubbleFamilyCoalescesToFillSpace :
    (T.Bubble → Prop) → T.Phase → Prop
  higgsFieldsAlignUniformlyAcrossCoalescedFamily :
    (T.Bubble → Prop) → T.Phase → Prop
  coalescedBubbleFamilyProducesDefect :
    (T.Bubble → Prop) → T.Defect → T.Phase → Prop
  topologicalKnotInHiggsExpectationValue : T.Defect → Prop
  carriesMagneticCharge : T.Defect → Prop
  monopoleTopologicallyStable : T.Defect → Prop
  monopoleAbsentInHighTemperaturePhase :
    T.Defect → T.Phase → Prop
  monopoleCreatedDuringTransition :
    T.Defect → T.Phase → Prop
  bubbleCountAtCoalescence : T.Phase → Nat
  monopoleCountAfterCoalescence :
    T.Defect → T.Phase → Nat
  monopoleBubbleCountOrderTolerance : Nat
  standardTransitionOverproducesMonopoles :
    T.Defect → T.Phase → Prop
  sufficientSupercoolingForMonopoleBound :
    T.InitialCondition → T.Phase → Prop
  monopoleAbundanceSuppressed :
    T.Defect → T.InitialCondition → Prop
  rapidNucleationAvoidsExponentialGrowth :
    T.Rate → T.InitialCondition → Prop
  rapidNucleationOverproducesMonopoles :
    T.Rate → T.Defect → T.InitialCondition → Prop
  monopoleProblemFavorsInflation :
    T.Defect → T.InitialCondition → Prop
  nucleationRatesParameterDependent : T.Phase → Prop
  definitiveModelAnswerAvailable : T.Phase → Prop

  slowNucleationRelativeToExpansion :
    T.Rate → T.InitialCondition → Prop
  inflationaryRateBelowPercolationThreshold :
    T.Rate → T.InitialCondition → T.Phase → Prop
  latentHeatInitiallyInBubbleWalls : T.Phase → Prop
  thermalizationRequiresManyWallCollisions : T.Phase → Prop
  enormousBubbleSizeRange : T.InitialCondition → T.Phase → Prop
  fewLargestBubblesPerFiniteCluster :
    T.InitialCondition → T.Phase → Prop
  sufficientLargeBubbleCollisions :
    T.InitialCondition → T.Phase → Prop
  grossInhomogeneityProduced : T.InitialCondition → Prop
  smoothExitFromInflation : T.InitialCondition → Prop

  sharplyRisingNucleationRate : T.Rate → T.Phase → Prop
  approximatelyUniformBubbleSize : T.InitialCondition → T.Phase → Prop
  bubblesFillSpace : T.InitialCondition → T.Phase → Prop
  avoidsBubbleInhomogeneity : T.InitialCondition → Prop
  requiredLateTriggerEstablished : T.Phase → Prop
  colemanWeinbergCandidate : T.Phase → Prop
  gravitationalParticleProductionIncluded :
    T.InitialCondition → Prop
  gravitationalParticleProductionMayMatter :
    T.InitialCondition → Prop
  viableModificationEstablished : T.InitialCondition → Prop

namespace InflationFramework

variable {T : CosmologyTypes}

def actualNucleationBackground
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) :
    LightFrontNucleation.Background where
  scaleFactor := framework.falseVacuumExpansionFormulaReadout.scaleFactorValueAt
  ratePerPhysicalVolumeTime := (framework.nucleationDataAt initial phase).ratePerPhysicalVolumeTime

def retainedNucleationRegime
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) :
    LightFrontNucleation.LateRegime where
  expansionRate := framework.falseVacuumExpansionFormulaReadout.coolingRateValue
  scaleNormalization := framework.falseVacuumExpansionFormulaReadout.scaleFactorNormalizationValue
  zeroTemperatureRate := (framework.nucleationDataAt initial phase).zeroTemperatureRate
  falseVacuumDensity := framework.falseVacuumEnergyDensity phase
  tunnelingPrefactor := (framework.nucleationDataAt initial phase).tunnelingPrefactor
  barrierExponent := (framework.nucleationDataAt initial phase).barrierExponent

noncomputable def phaseConversionHistory
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) :
    ConvertedRegionGeometry.ConversionHistory :=
  let data := framework.nucleationDataAt initial phase
  (data.actualEnsemble.births data.actualHistory).realConversionHistory
    (framework.actualNucleationBackground initial phase)

def randomBubbleFormation
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.nucleationDataAt initial phase).actualEnsemble.PoissonBirthProcessAt
    (framework.actualNucleationBackground initial phase)

def ActualNucleationSetupAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) : Prop :=
  let data := framework.nucleationDataAt initial phase
  let background := framework.actualNucleationBackground initial phase
  rate = framework.nucleationRateRoleAt initial phase /\ background.RegularAt /\
    data.actualEnsemble.RealBirthExclusionAt background /\
      data.actualEnsemble.FictitiousBirthsAreInteriorAt background

def ActualNucleationIntegrationAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  ∀ point : LightFrontNucleation.CoordinateSpace, ∀ time, 0 <= time ->
    (framework.actualNucleationBackground initial phase).ConeIntensityIntegrationAt point time

def ActualNucleationSourceFormulaAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) : Prop :=
  let data := framework.nucleationDataAt initial phase
  let background := framework.actualNucleationBackground initial phase
  rate = framework.nucleationRateRoleAt initial phase /\
    background.RegularAt /\
    (∀ᵐ history ∂data.actualEnsemble.law, ∀ birth,
      (data.actualEnsemble.births history).occurs birth ->
      ((data.actualEnsemble.births history).realBirth birth ↔
        (data.actualEnsemble.births history).center birth ∉
          (data.actualEnsemble.births history).realConvertedAt background
            ((data.actualEnsemble.births history).bornAt birth))) /\
    ∀ point : LightFrontNucleation.CoordinateSpace, ∀ time, 0 <= time ->
      data.actualEnsemble.survivalProbability background point time =
        Real.exp (-(∫ birth in (0 : Real)..time,
          background.ratePerPhysicalVolumeTime birth * background.scaleFactor birth ^ 3 *
            ((4 * Real.pi / 3) * (background.conformalRadius birth time) ^ 3))) /\
      0 < data.actualEnsemble.survivalProbability background point time /\
        data.actualEnsemble.survivalProbability background point time <= 1

theorem actual_nucleation_inputs_derive_the_source_survival_formula
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) (setup : framework.ActualNucleationSetupAt initial phase rate)
    (process : framework.randomBubbleFormation initial phase)
    (integration : framework.ActualNucleationIntegrationAt initial phase) :
    framework.ActualNucleationSourceFormulaAt initial phase rate := by
  rcases setup with ⟨rateRole, regular, exclusion, interior⟩
  refine ⟨rateRole, regular, ?_, ?_⟩
  · filter_upwards [exclusion, interior] with history excluded nested
    exact (framework.nucleationDataAt initial phase).actualEnsemble.births history
      |>.actual_births_are_exactly_the_unconverted_births
        (framework.actualNucleationBackground initial phase) excluded nested
  · intro point time nonnegative
    let ensemble := (framework.nucleationDataAt initial phase).actualEnsemble
    let background := framework.actualNucleationBackground initial phase
    exact ⟨ensemble.equation_three_fourteen_follows_from_actual_nucleation background regular
      point time nonnegative process interior (integration point time nonnegative),
      ensemble.finite_poisson_survival_is_positive_and_at_most_one background regular point time
        nonnegative interior
        (ensemble.poisson_birth_cells_determine_the_actual_engulfing_count_law
          background point time process (integration point time nonnegative))⟩

/-- Limiting rate and scale-factor correspondence records which actual
model the retained regime approximates. It is not a bound on the integrated
intensity error and does not make equation (3.16) exact for that model. -/
def RetainedRateAndScaleCorrespondenceAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let background := framework.actualNucleationBackground initial phase
  let regime := framework.retainedNucleationRegime initial phase
  Filter.Tendsto background.ratePerPhysicalVolumeTime Filter.atTop (nhds regime.zeroTemperatureRate) /\
    Filter.Tendsto (fun time => background.scaleFactor time / regime.retainedBackground.scaleFactor time)
      Filter.atTop (nhds 1)

def RetainedNucleationSetupAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let data := framework.nucleationDataAt initial phase
  let regime := framework.retainedNucleationRegime initial phase
  regime.PhysicalParametersAt /\
    framework.RetainedRateAndScaleCorrespondenceAt initial phase /\
    data.retainedEnsemble.RealBirthExclusionAt regime.retainedBackground /\
    data.retainedEnsemble.FictitiousBirthsAreInteriorAt regime.retainedBackground

def RetainedNucleationProcessAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.nucleationDataAt initial phase).retainedEnsemble.PoissonBirthProcessAt
    (framework.retainedNucleationRegime initial phase).retainedBackground

def RetainedNucleationCalculationAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let regime := framework.retainedNucleationRegime initial phase
  regime.IntensityIntegralCalculationAt /\
    ∀ point : LightFrontNucleation.CoordinateSpace, ∀ time, 0 <= time ->
      regime.retainedBackground.ConeIntensityIntegrationAt point time

def RetainedNucleationSourceFormulaAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let data := framework.nucleationDataAt initial phase
  let regime := framework.retainedNucleationRegime initial phase
  framework.RetainedRateAndScaleCorrespondenceAt initial phase /\
    (∀ point : LightFrontNucleation.CoordinateSpace, regime.SourceLateSurvivalAt data.retainedEnsemble point) /\
    (∀ start, regime.retainedBackground.scaleFactor (start + regime.timeConstant) /
      regime.retainedBackground.scaleFactor start = regime.expansionPerTimeConstant) /\
    regime.expansionPerTimeConstant =
      Real.exp (3 * regime.expansionRate ^ 4 / (4 * Real.pi * regime.zeroTemperatureRate))

theorem retained_nucleation_inputs_derive_the_source_asymptotic_formula
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (setup : framework.RetainedNucleationSetupAt initial phase)
    (process : framework.RetainedNucleationProcessAt initial phase)
    (calculation : framework.RetainedNucleationCalculationAt initial phase) :
    framework.RetainedNucleationSourceFormulaAt initial phase := by
  let regime := framework.retainedNucleationRegime initial phase
  refine ⟨setup.2.1, ?_, regime.time_constant_expansion_is_the_actual_scale_factor_ratio setup.1,
    regime.equation_three_eighteen_retains_the_fourth_power⟩
  intro point
  exact regime.retained_poisson_model_has_the_source_late_survival_form setup.1 calculation.1
    (framework.nucleationDataAt initial phase).retainedEnsemble point
    process setup.2.2.2 (calculation.2 point)

def TunnelingNucleationFormulaAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.retainedNucleationRegime initial phase).TunnelingFormulaAt

def TunnelingExpansionFormulaAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let regime := framework.retainedNucleationRegime initial phase
  regime.expansionPerTimeConstant =
    Real.exp ((3 * regime.expansionRate ^ 4 /
      (4 * Real.pi * regime.tunnelingPrefactor * regime.falseVacuumDensity)) *
        Real.exp regime.barrierExponent)

theorem imported_tunneling_law_derives_double_exponential_parameter_dependence
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (tunneling : framework.TunnelingNucleationFormulaAt initial phase) :
    framework.TunnelingExpansionFormulaAt initial phase :=
  (framework.retainedNucleationRegime initial phase).equation_three_nineteen_makes_the_expansion_double_exponential
    tunneling

/-- Source p. 22 compares large converted spatial density with connected
cluster extent. It does not identify density with a one-point probability. -/
def arbitrarilyLargeNewPhaseVolumeFraction
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.phaseConversionHistory initial phase).ArbitrarilyLargeConvertedFraction

/-- The original and retained backgrounds must be compared after integration,
not just by the limiting values of the rate and scale-factor ratio. -/
def IntegratedNucleationApproximationAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.retainedNucleationRegime initial phase).IntegratedIntensityApproximationAt
    (framework.actualNucleationBackground initial phase) 0

/-- Applying ensemble predictions to the selected universe needs a spatial
averaging/typicality input about that very history. An a.e. theorem alone does
not select an arbitrary history as typical. -/
def SelectedSpatialAveragingAt
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let data := framework.nucleationDataAt initial phase
  data.actualEnsemble.SpatiallyTypicalHistoryAt
    (framework.actualNucleationBackground initial phase) data.actualHistory

theorem source_survival_and_integrated_control_give_actual_late_decay
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (actual : framework.ActualNucleationSourceFormulaAt initial phase rate)
    (retained : framework.RetainedNucleationSourceFormulaAt initial phase)
    (approximation : framework.IntegratedNucleationApproximationAt initial phase) :
    (framework.retainedNucleationRegime initial phase).ActualLateSurvivalAt
      (framework.actualNucleationBackground initial phase)
      (framework.nucleationDataAt initial phase).actualEnsemble 0 := by
  let background := framework.actualNucleationBackground initial phase
  let data := framework.nucleationDataAt initial phase
  let regime := framework.retainedNucleationRegime initial phase
  apply regime.integrated_error_control_transfers_the_retained_late_survival background
    data.actualEnsemble data.retainedEnsemble 0 (retained.2.1 0) ?_ approximation
  intro time nonnegative
  rw [background.integrated_intensity_has_the_source_light_cone_form actual.2.1 0 time nonnegative]
  exact (actual.2.2.2 0 time nonnegative).1

theorem source_survival_and_selected_spatial_averaging_give_large_converted_fraction
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (actual : framework.ActualNucleationSourceFormulaAt initial phase rate)
    (retained : framework.RetainedNucleationSourceFormulaAt initial phase)
    (approximation : framework.IntegratedNucleationApproximationAt initial phase)
    (spatial : framework.SelectedSpatialAveragingAt initial phase) :
    framework.arbitrarilyLargeNewPhaseVolumeFraction initial phase := by
  let background := framework.actualNucleationBackground initial phase
  let data := framework.nucleationDataAt initial phase
  let regime := framework.retainedNucleationRegime initial phase
  have actualLaw := framework.source_survival_and_integrated_control_give_actual_late_decay
    initial phase rate actual retained approximation
  exact data.actualEnsemble.decay_and_selected_spatial_averaging_give_nearly_complete_conversion
    background actual.2.1 data.actualHistory spatial
    (regime.controlled_late_survival_tends_to_zero background data.actualEnsemble 0 actualLaw)

def newPhasePercolates
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.phaseConversionHistory initial phase).EverPercolates

def finiteSeparatedNewPhaseClusters
    (framework : InflationFramework T) (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  (framework.phaseConversionHistory initial phase).FiniteClustersAtEveryPositiveTime

/-- Guth's selected false-vacuum energy density is positive. -/
def falseVacuumEnergyPositive
    (framework : InflationFramework T) (phase : T.Phase) : Prop :=
  0 < framework.falseVacuumEnergyDensity phase

/--
Preprint p. 13: Lorentz invariance of the false vacuum gives the exact
equation of state `p = -ρ₀` before negative pressure is used to drive the
exponential solution.
-/
def falseVacuumEquationOfStateAt
    (framework : InflationFramework T) (phase : T.Phase) : Prop :=
  framework.falseVacuumPressure phase =
    -framework.falseVacuumEnergyDensity phase

/--
Preprint p. 10, Eq. (3.4): reheating from the supercooled temperature `T_s`
to `T_r` fixes the entropy scale factor `Z = T_r / T_s`. The strict
temperature ordering records the selected supercooling/reheating regime; the
coarser entropy-density conclusion remains a separate physical output below.
-/
def equationThreeFourEntropyScaleFactorValueAt
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  0 < framework.supercoolingTemperatureValueAt initial phase ∧
    framework.supercoolingTemperatureValueAt initial phase <
        framework.reheatTemperatureValueAt initial phase ∧
      framework.entropyScaleFactorValueAt initial phase =
        framework.reheatTemperatureValueAt initial phase /
          framework.supercoolingTemperatureValueAt initial phase

/--
The standard-cosmology flatness readout is attached to Guth's selected
initial condition before equations (2.10)-(2.16) are used. The bridge remains
paper-local because the historical entropy and current-curvature
normalizations have not yet been independently reused by another source.
-/
def StandardFlatnessSourceFormulaAt
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.standardFlatnessFormulaReadoutRepresentsAt
      framework.standardFlatnessFormulaReadout initial /\
    framework.standardFlatnessFormulaReadout.SourceFormulaAt

/--
The standard-cosmology horizon readout is attached to Guth's selected
initial condition before its literal equations (2.17)-(2.20) are used. The
representation bridge is paper-local because the present entropy density,
photon temperature, and observed radius are part of Guth's historical
normalization, not yet a shared cosmology interface.
-/
def StandardHorizonSourceFormulaAt
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.standardHorizonFormulaReadoutRepresentsAt
      framework.standardHorizonFormulaReadout initial /\
    framework.standardHorizonFormulaReadout.SourceFormulaAt

/--
The original monopole horizon calculation retains the selected causal
bubble-radius bound, order-qualified density estimate, independent Preskill
bound, printed temperature cutoff, and four-order supercooling assessment.
-/
def MonopoleHorizonSourceFormulaAt
    (framework : InflationFramework T)
    (defect : T.Defect) (phase : T.Phase) : Prop :=
  framework.monopoleHorizonFormulaReadoutRepresentsAt
      framework.monopoleHorizonFormulaReadout defect phase ∧
    framework.monopoleHorizonFormulaReadout.SourceFormulaAt

/--
The Tye-Guth strong-transition result is a separate revision of the coarse
horizon estimate, not a consequence of the original equation-(4.4) bound.
-/
def StrongTransitionMonopoleRevisionSourceFormulaAt
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  framework.strongTransitionMonopoleRevisionReadoutRepresentsAt
      framework.strongTransitionMonopoleRevisionReadout initial phase ∧
    framework.strongTransitionMonopoleRevisionReadout.SourceRevisionAt ∧
      (framework.strongTransitionMonopoleRevisionReadout
        |>.coarseHorizonTemperatureBoundValue) =
        (framework.monopoleHorizonFormulaReadout
          |>.preskillTemperatureBoundValue) ∧
        (framework.strongTransitionMonopoleRevisionReadout
          |>.coalescenceTemperatureValue) =
          (framework.monopoleHorizonFormulaReadout
            |>.coalescenceTemperatureValue)

/--
The source readout is attached to Guth's selected phase and initial
condition, rather than floating as an untyped list of equations. Each
function-valued ingredient has a paper-local representation bridge; in
particular, the readout's `rho_0` is the phase's false-vacuum energy density.
-/
def FalseVacuumExpansionFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  let readout := framework.falseVacuumExpansionFormulaReadout
  readout.falseVacuumEnergyDensityValue =
      framework.falseVacuumEnergyDensity phase /\
    framework.formulaNewtonConstantRepresentsAt
      readout.newtonConstantValue /\
      framework.formulaEnergyDensityRepresentsAt
        readout.energyDensityValueAtTemperature phase /\
        framework.formulaEffectiveRelativisticDegreesRepresentsAt
          readout.effectiveRelativisticDegreesValueAtTemperature phase /\
          framework.formulaCurvatureParameterRepresentsAt
            readout.curvatureParameterValueAtTemperature initial /\
            framework.formulaTemperatureEvolutionRepresentsAt
              readout.temperatureValueAt initial /\
              framework.formulaTemperatureDerivativeRepresentsAt
                readout.temperatureDerivativeValueAt initial /\
                framework.formulaScaleFactorEvolutionRepresentsAt
                  readout.scaleFactorValueAt initial /\
                  framework.formulaScaleFactorDerivativeRepresentsAt
                    readout.scaleFactorDerivativeValueAt initial /\
                    framework.formulaHubbleEvolutionRepresentsAt
                      readout.hubbleValueAt initial

/--
The phase-attached source formula for Guth's equations (3.5) and
(3.8)-(3.13). It retains both the representation bridge and the literal
paper-local equation logic.
-/
def FalseVacuumExpansionSourceFormulaAt
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  framework.FalseVacuumExpansionFormulaReadoutRepresentsSelectedPhysicsAt
      initial phase /\
    framework.falseVacuumExpansionFormulaReadout.SourceFormulaAt

/--
The negative-pressure output retains both Guth's equation of state and its
strict sign, rather than reducing the physical step to an opaque label.
-/
def falseVacuumHasNegativePressure
    (framework : InflationFramework T) (phase : T.Phase) : Prop :=
  framework.falseVacuumEquationOfStateAt phase ∧
    framework.falseVacuumPressure phase < 0

theorem positive_false_vacuum_energy_and_equation_of_state_yield_negative_pressure
    (framework : InflationFramework T) (phase : T.Phase)
    (positive : framework.falseVacuumEnergyPositive phase)
    (equation : framework.falseVacuumEquationOfStateAt phase) :
    framework.falseVacuumPressure phase < 0 := by
  unfold falseVacuumEnergyPositive at positive
  unfold falseVacuumEquationOfStateAt at equation
  rw [equation]
  linarith

theorem negative_pressure_output_retains_false_vacuum_equation_of_state
    (framework : InflationFramework T) (phase : T.Phase)
    (negative : framework.falseVacuumHasNegativePressure phase) :
    framework.falseVacuumEquationOfStateAt phase ∧
      framework.falseVacuumPressure phase < 0 :=
  negative

/-- Guth's paper-local naturalness and target-realization semantics. -/
def selectedFineTuningContext
    (framework : InflationFramework T) :
    Explanation.FineTuningContext
      T.Model T.InitialCondition T.Target where
  admissible := framework.admissibleInitial
  natural := framework.naturalInitial
  targetObtains := framework.targetObtains

/-- Scope common to Guth's target-production and viability claims. -/
def selectedMechanismScopeContext
    (framework : InflationFramework T) :
    Explanation.MechanismScopeContext
      T.Model T.InitialCondition T.Mechanism where
  admissible := framework.admissibleInitial
  mechanismApplies := framework.mechanismApplies

/-- Guth's paper-local target-production semantics. -/
def selectedSolutionContext
    (framework : InflationFramework T) :
    Explanation.MechanismSolutionContext
      T.Model T.InitialCondition T.Target T.Mechanism where
  toMechanismScopeContext := framework.selectedMechanismScopeContext
  mechanismProduces := framework.mechanismProduces

/-- Guth's paper-local side-effect and viability semantics. -/
def selectedViabilityContext
    (framework : InflationFramework T) :
    Explanation.MechanismViabilityContext
      T.Model T.InitialCondition T.Mechanism T.Consequence where
  toMechanismScopeContext := framework.selectedMechanismScopeContext
  sideEffect := framework.sideEffect
  unacceptable := framework.unacceptable

def toInflationaryPatchContext
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) :
    InflationaryPatchContext
      T.Model T.InitialCondition T.Target T.Mechanism T.Region where
  solution := framework.selectedSolutionContext
  selectedModel := framework.standardModel
  selectedInitial := initial
  selectedRegion := region
  selectedMechanism := framework.inflationaryMechanism
  homogeneityTarget := framework.horizonTarget
  flatnessTarget := framework.flatnessTarget
  patchInitiallyHomogeneous :=
    fun region _ => framework.locallyHomogeneous region
  acceleratedExpansion :=
    fun _ initial => framework.exponentialExpansion initial
  patchCoversObservedRegion :=
    framework.inflationExpandsPatchBeyondObservedRegion

def inflationaryPatchModel
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    InflationaryPatchCalculationModel
      T.Model T.InitialCondition T.Target T.Mechanism T.Region :=
  (framework.toInflationaryPatchContext initial region).selectedCalculation

theorem inflationary_patch_model_retains_paper_selected_data
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    framework.toInflationaryPatchContext initial region
      |>.SelectedInflationaryPatchDataAt
        (framework.inflationaryPatchModel initial region) :=
  rfl

/--
Guth's local patch calculation is distinct from the containing inflationary
theory and the represented expanded cosmological patch. The interpretation
transfers only the shared patch claims, not graceful exit, transition
completion, reheating, monopole suppression, or global viability.

Primary-source anchors: sections III-IV for accelerated expansion, horizon and
flatness resolution, and the local-patch qualification.
-/
def toInflationaryPatchInterpretation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) :
    InflationaryPatchInterpretation
      GuthInflationaryTheory GuthInflationaryWorld
        T.Model T.InitialCondition T.Target T.Mechanism T.Region where
  theoryUsesInflationaryPatchModel := fun theory calculation =>
    theory = .localPatchInflationTheory ∧
      calculation =
        framework.inflationaryPatchModel initial region
  inflationaryPatchModelRepresentsWorld := fun calculation world =>
    world = .selectedExpandedPatchCosmology ∧
      calculation =
        framework.inflationaryPatchModel initial region
  theoryClaim := fun _ calculation claim =>
    framework.toInflationaryPatchContext initial region
      |>.InflationaryPatchClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toInflationaryPatchContext initial region
      |>.InflationaryPatchClaimHoldsAt calculation claim

/--
Section V realization of the shared expansion-limited bubble-transition
vocabulary. The unknown percolation threshold and all thermalization physics
remain in Guth's paper-local predicates.
-/
def toBubbleTransitionCompletionContext
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (rate : T.Rate)
    (phase : T.Phase) :
    BubbleTransitionCompletionContext
      T.Model T.InitialCondition T.Mechanism T.Consequence T.Phase T.Rate where
  viability := framework.selectedViabilityContext
  selectedModel := framework.standardModel
  selectedInitial := initial
  selectedRegime := rate
  selectedPhase := phase
  selectedMechanism := framework.inflationaryMechanism
  incompleteTransitionConsequence :=
    framework.incompleteTransitionConsequence
  bubbleMediatedFirstOrderTransition :=
    fun phase =>
      framework.firstOrderPhaseTransition phase ∧
        framework.bubbleNucleationIsTunneling phase
  sufficientAcceleratedExpansion :=
    fun initial _ phase =>
      framework.exponentialExpansion initial ∧
        framework.hugeExpansionBeforeTransitionPlausible initial phase
  expansionOutpacesBubbleFormationAndGrowth :=
    fun initial rate phase =>
      framework.slowNucleationRelativeToExpansion rate initial ∧
        framework.inflationaryRateBelowPercolationThreshold
          rate initial phase
  connectedBubbleCompletion :=
    fun initial _ phase =>
      framework.newPhasePercolates initial phase

def bubbleTransitionModel
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (rate : T.Rate)
    (phase : T.Phase) :
    BubbleTransitionCalculationModel
      T.Model T.InitialCondition T.Rate T.Phase T.Mechanism T.Consequence :=
  (framework.toBubbleTransitionCompletionContext initial rate phase)
    |>.selectedCalculation

theorem bubble_transition_model_retains_paper_selected_data
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (rate : T.Rate)
    (phase : T.Phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.SelectedBubbleTransitionDataAt
        (framework.bubbleTransitionModel initial rate phase) :=
  rfl

/-- The selected old-inflation inputs realize exact shared setup and no output. -/
theorem bubble_transition_inputs_realize_shared_selected_setup
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.SelectedBubbleTransitionSetupAt
        (framework.bubbleTransitionModel initial rate phase) :=
  ⟨framework.bubble_transition_model_retains_paper_selected_data
      initial rate phase,
    ⟨firstOrder, tunneling⟩, expansion, hugeExpansion⟩

/--
Guth's old-inflation interpretation keeps the selected percolation and
thermalization calculation distinct from the theory using it and from the
physical false-vacuum cosmology it represents.
-/
def toBubbleTransitionInterpretation
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (rate : T.Rate)
    (phase : T.Phase) :
    BubbleTransitionInterpretation
      GuthBubbleTheory GuthBubbleWorld
      T.Model T.InitialCondition T.Rate T.Phase T.Mechanism T.Consequence where
  theoryUsesBubbleTransitionModel :=
    fun theory calculation =>
      theory = .oldInflationTheory ∧
        calculation = framework.bubbleTransitionModel initial rate phase
  bubbleTransitionModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedFalseVacuumCosmology ∧
        calculation = framework.bubbleTransitionModel initial rate phase
  theoryClaim := fun _ calculation claim =>
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.BubbleTransitionClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.BubbleTransitionClaimHoldsAt calculation claim

def InflationTargets
    (framework : InflationFramework T) (target : T.Target) : Prop :=
  target = framework.horizonTarget ∨
    target = framework.flatnessTarget

/--
The horizon problem is the conjunction Guth emphasizes: the observed thermal
uniformity descends from many precursor regions that had no causal contact.
-/
def HorizonProblem
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.observedRegionHasManyCausallyDisconnectedPrecursors initial ∧
    framework.equalTemperatureAcrossDisconnectedPrecursors initial

/--
The flatness problem is the initial-value tuning diagnosed in sections I-II:
the initial Hubble value is extraordinarily fine tuned, equivalently leaving
the conserved curvature parameter startlingly small.
-/
def FlatnessProblem
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.initialHubbleValueFineTuned initial ∧
    framework.conservedCurvatureParameterStartlinglySmall initial

/--
Paper-local interpretation of Guth's two physical diagnoses as the targets
named by the generic explanation vocabulary.
-/
def StandardProblemTargetIdentification
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  (framework.targetObtains framework.standardModel initial
      framework.horizonTarget ↔
    framework.HorizonProblem initial) ∧
  (framework.targetObtains framework.standardModel initial
      framework.flatnessTarget ↔
    framework.FlatnessProblem initial)

/-- Guth's magnetic monopole as a stable, magnetically charged Higgs knot. -/
def IsMagneticMonopole
    (framework : InflationFramework T)
    (defect : T.Defect) : Prop :=
  framework.topologicalKnotInHiggsExpectationValue defect ∧
    framework.carriesMagneticCharge defect ∧
    framework.monopoleTopologicallyStable defect

/--
A nontrivial family of bubbles belongs to the selected transition. Distinct
members had no prior causal contact and carry pairwise uncorrelated Higgs
orientations. This is the collective setup used by Guth's Kibble argument.
-/
def UncorrelatedHiggsBubbleFamily
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase) : Prop :=
  (∃ left right,
      family left ∧ family right ∧ left ≠ right) ∧
    (∀ bubble,
      family bubble →
        framework.bubbleBelongsToTransition bubble phase) ∧
    ∀ left right,
      family left →
        family right →
          left ≠ right →
            ¬framework.bubblesInContact left right ∧
              framework.higgsOrientationsUncorrelated
                (framework.higgsOrientationIn left)
                (framework.higgsOrientationIn right)

/--
The paper-local input boundary for Guth's selected imported Kibble model: a
grand-unified transition and an inhabited family of causally independent
bubbles with uncorrelated Higgs orientations. Coalescence, failed uniform
alignment, the Higgs knot, and monopole production remain outputs.
-/
def SelectedIndependentBubbleMonopoleSetup
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase) : Prop :=
  framework.grandUnifiedTransition phase ∧
    framework.UncorrelatedHiggsBubbleFamily family phase

theorem uncorrelated_higgs_bubble_family_exposes_distinct_independent_members
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase) :
    ∃ left right,
      family left ∧
        family right ∧
        left ≠ right ∧
        framework.bubbleBelongsToTransition left phase ∧
        framework.bubbleBelongsToTransition right phase ∧
        ¬framework.bubblesInContact left right ∧
        framework.higgsOrientationsUncorrelated
          (framework.higgsOrientationIn left)
          (framework.higgsOrientationIn right) := by
  rcases uncorrelated.1 with
    ⟨left, right, leftIn, rightIn, distinct⟩
  have leftTransition := uncorrelated.2.1 left leftIn
  have rightTransition := uncorrelated.2.1 right rightIn
  have independence :=
    uncorrelated.2.2 left right leftIn rightIn distinct
  exact
    ⟨left, right, leftIn, rightIn, distinct, leftTransition,
      rightTransition, independence.1, independence.2⟩

/--
"Comparable within a few orders of magnitude" is represented by symmetric
multiplicative bounds using the paper-local order tolerance.
-/
def MonopoleCountComparableToBubbleCount
    (framework : InflationFramework T)
    (defect : T.Defect) (phase : T.Phase) : Prop :=
  let toleranceFactor :=
    10 ^ framework.monopoleBubbleCountOrderTolerance
  framework.monopoleCountAfterCoalescence defect phase ≤
      framework.bubbleCountAtCoalescence phase * toleranceFactor ∧
    framework.bubbleCountAtCoalescence phase ≤
      framework.monopoleCountAfterCoalescence defect phase *
        toleranceFactor

/--
Sections I-II and the Appendix: exact output of the standard-model
calculation and the paper's model-relative naturalness assessment.
-/
def StandardProblemsCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.belowPlanckInitialConditions initial →
    framework.radiationDominated framework.standardModel initial →
      framework.adiabaticExpansion framework.standardModel initial →
        framework.robertsonWalkerDescription
            framework.standardModel initial →
          framework.homogeneousInitialState initial →
            framework.isotropicInitialState initial →
              framework.thermalInitialState initial →
                framework.observedRegionHasManyCausallyDisconnectedPrecursors
                    initial ∧
                  framework.equalTemperatureAcrossDisconnectedPrecursors
                    initial ∧
                  framework.initialHubbleValueFineTuned initial ∧
                  framework.conservedCurvatureParameterStartlinglySmall
                    initial /\
                    framework.StandardHorizonSourceFormulaAt initial /\
                      framework.StandardFlatnessSourceFormulaAt initial

/--
Section III, equations (3.1)-(3.4): the entropy calculation removes the two
standard-model problems but moves rather than abolishes the horizon.
-/
def EntropyResolutionCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.nonadiabaticEntropyProduction initial →
    framework.entropyAmplificationSufficientForFlatness initial →
      framework.entropyAmplificationSufficientForHorizon initial →
        framework.mechanismProduces framework.inflationaryMechanism
            framework.standardModel initial framework.flatnessTarget ∧
          framework.mechanismProduces framework.inflationaryMechanism
            framework.standardModel initial framework.horizonTarget ∧
          framework.nearlyCriticalDensityProduced initial ∧
          framework.horizonStillExists initial ∧
          framework.horizonMovedBeyondObservedScale initial

/--
Section III: the supercooling, reheating, false-vacuum, and tunneling
calculations that realize the inflationary mechanism.
-/
def FalseVacuumMechanismCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) : Prop :=
  framework.firstOrderPhaseTransition phase →
    framework.lowNucleationRate rate phase →
      framework.supercoolsByRequiredAmount initial phase →
        framework.metastableFalseVacuum phase →
          framework.falseVacuumEnergyPositive phase →
            framework.falseVacuumEnergyDominates initial phase →
              framework.falseVacuumLorentzInvariant phase →
                framework.bubbleNucleationIsTunneling phase →
                  framework.zeroTemperatureNucleationVerySmall rate phase →
                    framework.latentHeatReleased phase ∧
                      framework.reheatsNearCriticalTemperature
                        initial phase ∧
                        framework.entropyDensityAmplified initial phase ∧
                          framework.equationThreeFourEntropyScaleFactorValueAt
                            initial phase ∧
                            framework.scaleFactorContinuousDuringReheating
                              initial phase ∧
                              framework.falseVacuumHasNegativePressure phase ∧
                                framework.exponentialCooling initial ∧
                                  framework.exponentialExpansion initial ∧
                                    framework.nonadiabaticEntropyProduction initial ∧
                                        framework.mechanismApplies
                                          framework.inflationaryMechanism
                                            framework.standardModel initial ∧
                                        framework.hugeExpansionBeforeTransitionPlausible
                                          initial phase ∧
                                          framework.FalseVacuumExpansionSourceFormulaAt
                                            initial phase

/--
Section III, pp. 16-17: only a sub-horizon locally equilibrated patch is
needed; inflation then expands it beyond the observed region.
-/
def LocalPatchCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region) : Prop :=
  framework.chaoticGlobalInitialStateAllowed initial →
    framework.hotLocalRegion region initial →
      framework.localThermalizationExpected region →
        framework.anisotropyDampingImported region →
          framework.inhomogeneityDampingExpected region →
            framework.exponentialExpansion initial →
              framework.locallyHomogeneous region ∧
                framework.locallyIsotropic region ∧
                framework.locallyThermal region ∧
                framework.localScaleBelowHorizon region ∧
                framework.inflationExpandsPatchBeyondObservedRegion
                  region initial ∧
                ¬framework.globalInitialHomogeneityRequired initial

/-- Section III: exact dilution output for a strictly conserved quantity. -/
def ConservedQuantityDilutionForPhase
    (framework : InflationFramework T)
    (quantity : T.Quantity) (initial : T.InitialCondition)
    (phase : T.Phase) : Prop :=
  framework.strictlyConserved quantity →
    framework.entropyDensityAmplified initial phase →
      framework.dilutedBelowMeasurability quantity initial ∧
        ¬framework.presentValueMeasurable quantity initial

/-- Section III: GUT baryon violation permits post-reheating regeneration. -/
def BaryonRecoveryCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) : Prop :=
  framework.dilutedBelowMeasurability framework.baryonNumber initial →
    framework.grandUnifiedBaryonViolation initial →
      framework.baryogenesisAfterReheating initial →
        framework.baryonObjectionAvoided initial

/--
Kibble's imported production argument: uncorrelated Higgs orientations in
the collectively coalescing bubble family obstruct uniform alignment and
produce magnetic Higgs knots at a count comparable to the bubble count.
-/
def KibbleMonopoleProductionCalculation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect) : Prop :=
  framework.UncorrelatedHiggsBubbleFamily family phase →
    framework.bubbleFamilyCoalescesToFillSpace family phase →
      ¬framework.higgsFieldsAlignUniformlyAcrossCoalescedFamily
          family phase ∧
        framework.coalescedBubbleFamilyProducesDefect
          family defect phase ∧
        framework.topologicalKnotInHiggsExpectationValue defect ∧
        framework.carriesMagneticCharge defect ∧
        framework.monopoleCreatedDuringTransition defect phase ∧
        framework.MonopoleCountComparableToBubbleCount defect phase

/--
Raw source premises interpreting Guth's monopole-formation token. The selected
grand-unified transition, uncorrelated bubble family, collective coalescence,
and explicitly imported Kibble calculation remain separate contracts.
-/
def GuthDefectFormationSourceObtains
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect) : GuthDefectFormationSource -> Prop
  | .importedKibbleBubbleCoalescenceMechanism =>
      framework.grandUnifiedTransition phase ∧
        framework.UncorrelatedHiggsBubbleFamily family phase ∧
          framework.bubbleFamilyCoalescesToFillSpace family phase ∧
            framework.KibbleMonopoleProductionCalculation family phase defect

/--
Guth's monopole route realizes the neutral causal-domain defect-formation
vocabulary with bubbles as domains, Higgs orientations as order-parameter
values, phase-wide coalescence as the collective assembly, and the selected
Higgs knot as both obstruction and produced defect.

Magnetic charge, topological stability, count comparability, abundance bounds,
and inflationary suppression remain Guth-local.
-/
def toCausalDomainDefectFormationContext
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect) :
    CausalDomainDefectFormationContext
      T.Model T.Phase T.Bubble T.HiggsOrientation T.Phase
        T.Defect T.Defect Unit where
  selectedDescription := framework.standardModel
  selectedTransition := phase
  selectedDomainFamily := family
  selectedLocalOrderParameter := framework.higgsOrientationIn
  selectedAssembly := phase
  selectedObstruction := defect
  selectedDefect := defect
  selectedRegime := ()
  descriptionValidAt := fun model _ =>
    model = framework.standardModel
  orderedTransitionSelectedAt := fun phase _ =>
    framework.grandUnifiedTransition phase
  domainBelongsToTransitionAt := fun bubble phase _ =>
    framework.bubbleBelongsToTransition bubble phase
  domainsSufficientlySeparatedAt := fun left right _ _ =>
    ¬framework.bubblesInContact left right
  localOrderParameterAssignmentSelectedAt := fun assignment _ _ _ =>
    assignment = framework.higgsOrientationIn
  orderParameterChoicesUncorrelatedAt := fun left right _ _ =>
    framework.higgsOrientationsUncorrelated left right
  domainsCollectivelyAssembleAt := fun family assignment assembly phase _ =>
    assignment = framework.higgsOrientationIn ∧
      assembly = phase ∧
        framework.bubbleFamilyCoalescesToFillSpace family phase
  globalOrderParameterExtensionExistsAt := fun family assignment _ phase _ =>
    assignment = framework.higgsOrientationIn ∧
      framework.higgsFieldsAlignUniformlyAcrossCoalescedFamily
        family phase
  topologicalObstructionAt := fun obstruction _ assignment _ _ _ =>
    assignment = framework.higgsOrientationIn ∧
      framework.topologicalKnotInHiggsExpectationValue obstruction
  assemblyProducesDefectAt :=
    fun family assignment _ obstruction defect phase _ =>
      assignment = framework.higgsOrientationIn ∧
        obstruction = defect ∧
          framework.coalescedBubbleFamilyProducesDefect
              family defect phase ∧
            framework.topologicalKnotInHiggsExpectationValue defect ∧
              framework.carriesMagneticCharge defect ∧
                framework.monopoleCreatedDuringTransition defect phase

def sharedDefectFormationModel
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect) :
    CausalDomainDefectFormationModel
      T.Model T.Phase T.Bubble T.HiggsOrientation T.Phase T.Defect
        T.Defect Unit :=
  (framework.toCausalDomainDefectFormationContext family phase defect)
    |>.selectedModel

theorem defect_formation_model_retains_paper_semantics
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.SelectedDefectFormationSemanticsAt
        (framework.sharedDefectFormationModel family phase defect) :=
  rfl

theorem paper_inputs_make_shared_selected_defect_formation_setup
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (setup :
      framework.SelectedIndependentBubbleMonopoleSetup family phase) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.SelectedDefectFormationSetupAt
        (framework.sharedDefectFormationModel family phase defect) := by
  rcases setup with ⟨gut, uncorrelated⟩
  exact
    ⟨framework.defect_formation_model_retains_paper_semantics
        family phase defect,
      ⟨rfl, gut, uncorrelated.1, uncorrelated.2.1, rfl,
        uncorrelated.2.2⟩⟩

/--
Interpret Guth's exact selected bubble-family model once the independent,
uncorrelated Higgs-orientation setup is available. Coalescence, the imported
Kibble calculation, and monopole production remain downstream.
-/
def toCausalDomainDefectFormationInterpretation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect) :
    CausalDomainDefectFormationInterpretation
      GuthDefectFormationTheory GuthDefectFormationWorld
        T.Model T.Phase T.Bubble T.HiggsOrientation T.Phase T.Defect
          T.Defect Unit where
  theoryUsesDefectFormationModel := fun theory model =>
    theory = .grandUnifiedMonopoleProduction ∧
      model = framework.sharedDefectFormationModel family phase defect
  defectFormationModelRepresentsWorld := fun model world =>
    world = .selectedGrandUnifiedTransition ∧
      model = framework.sharedDefectFormationModel family phase defect
  theoryClaim := fun _ model claim =>
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.SharedClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.SharedClaimHoldsAt model claim

/-- Section IV: imported abundance-bound and supercooling calculations. -/
def MonopoleCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (defect : T.Defect) (rate : T.Rate) : Prop :=
  framework.grandUnifiedTransition phase →
    framework.IsMagneticMonopole defect →
      framework.monopoleAbsentInHighTemperaturePhase defect phase →
        framework.monopoleCreatedDuringTransition defect phase →
          framework.standardTransitionOverproducesMonopoles defect phase →
            framework.MonopoleHorizonSourceFormulaAt defect phase →
              framework.StrongTransitionMonopoleRevisionSourceFormulaAt
                  initial phase →
                framework.sufficientSupercoolingForMonopoleBound
                    initial phase →
                  framework.monopoleAbundanceSuppressed defect initial ∧
                    (framework.rapidNucleationAvoidsExponentialGrowth
                        rate initial →
                      framework.rapidNucleationOverproducesMonopoles
                        rate defect initial) ∧
                    framework.monopoleProblemFavorsInflation defect initial

/--
Section V: Guth presumes that an inflationary nucleation rate lies below the
unknown critical percolation threshold. This is not supplied by slowness alone.
-/
def PercolationRegimeAssessment
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) : Prop :=
  framework.slowNucleationRelativeToExpansion rate initial →
    framework.inflationaryRateBelowPercolationThreshold
      rate initial phase

/-- Section V: imported connectivity result in the presumed subcritical
regime. Large spatial conversion is derived separately from survival and averaging. -/
def PercolationCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) : Prop :=
  framework.inflationaryRateBelowPercolationThreshold
      rate initial phase →
    ¬framework.newPhasePercolates initial phase ∧
      framework.finiteSeparatedNewPhaseClusters initial phase ∧
      framework.fewLargestBubblesPerFiniteCluster initial phase

/--
Section V, points (i), (iii), and (v): finite clusters containing few of the
largest bubbles cannot provide the large-bubble wall collisions needed for
thermalization.
-/
def ClusterThermalizationCalculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  framework.latentHeatInitiallyInBubbleWalls phase →
    framework.thermalizationRequiresManyWallCollisions phase →
      framework.enormousBubbleSizeRange initial phase →
        framework.finiteSeparatedNewPhaseClusters initial phase →
          framework.fewLargestBubblesPerFiniteCluster initial phase →
            ¬framework.sufficientLargeBubbleCollisions initial phase

/--
Section V: random bubbles without sufficient wall collisions yield Guth's
inhomogeneous-exit assessment. This remains short of an impossibility proof.
-/
def GracefulExitAssessment
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  framework.randomBubbleFormation initial phase →
    ¬framework.sufficientLargeBubbleCollisions initial phase →
      framework.grossInhomogeneityProduced initial ∧
        ¬framework.smoothExitFromInflation initial ∧
        framework.sideEffect framework.inflationaryMechanism
          framework.standardModel initial
            framework.inhomogeneityConsequence ∧
        framework.sideEffect framework.inflationaryMechanism
          framework.standardModel initial
            framework.incompleteTransitionConsequence

/--
Section VI: the sharp-nucleation modification is conditional and remains
unestablished at the required supercooling; particle production is omitted.
The imported assessment returns those physical and epistemic facts, not the
downstream conclusion that a viable modification has been established.
-/
def ModificationAssessment
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate) : Prop :=
  ¬framework.selectedViabilityContext.Viable
      framework.inflationaryMechanism framework.standardModel →
    framework.sharplyRisingNucleationRate rate phase →
      framework.colemanWeinbergCandidate phase →
        framework.approximatelyUniformBubbleSize initial phase ∧
          framework.bubblesFillSpace initial phase ∧
          framework.avoidsBubbleInhomogeneity initial ∧
          ¬framework.requiredLateTriggerEstablished phase ∧
          ¬framework.gravitationalParticleProductionIncluded initial ∧
          framework.gravitationalParticleProductionMayMatter initial

/--
An established viable modification must establish the late trigger needed for
the advertised supercooling and include gravitational particle production
whenever that omitted effect may matter. This is an explicit interpretive
requirement, not a calculation hidden inside `ModificationAssessment`.
-/
def ViableModificationEstablishmentRequirements
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) : Prop :=
  framework.viableModificationEstablished initial →
    framework.requiredLateTriggerEstablished phase ∧
      (framework.gravitationalParticleProductionMayMatter initial →
        framework.gravitationalParticleProductionIncluded initial)

theorem standard_model_calculation_exposes_horizon_and_flatness_problems
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (belowPlanck : framework.belowPlanckInitialConditions initial)
    (radiation :
      framework.radiationDominated framework.standardModel initial)
    (adiabatic :
      framework.adiabaticExpansion framework.standardModel initial)
    (rw :
      framework.robertsonWalkerDescription
        framework.standardModel initial)
    (homogeneous : framework.homogeneousInitialState initial)
    (isotropic : framework.isotropicInitialState initial)
    (thermal : framework.thermalInitialState initial)
    (calculation : framework.StandardProblemsCalculation initial)
    (identification :
      framework.StandardProblemTargetIdentification initial) :
    framework.observedRegionHasManyCausallyDisconnectedPrecursors initial ∧
      framework.equalTemperatureAcrossDisconnectedPrecursors initial ∧
      framework.initialHubbleValueFineTuned initial ∧
      framework.conservedCurvatureParameterStartlinglySmall initial ∧
      framework.HorizonProblem initial ∧
      framework.FlatnessProblem initial ∧
      framework.targetObtains framework.standardModel initial
        framework.horizonTarget ∧
      framework.targetObtains framework.standardModel initial
        framework.flatnessTarget := by
  have result :=
    calculation belowPlanck radiation adiabatic rw homogeneous isotropic thermal
  have horizonProblem : framework.HorizonProblem initial :=
    ⟨result.1, result.2.1⟩
  have flatnessProblem : framework.FlatnessProblem initial :=
    ⟨result.2.2.1, result.2.2.2.1⟩
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      horizonProblem, flatnessProblem,
      identification.1.mpr horizonProblem,
      identification.2.mpr flatnessProblem⟩

/--
The standard-model calculation retains Guth's p. 8 horizon formula chain
rather than allowing the causal-disconnection output to stand in for it.
-/
theorem standard_model_calculation_retains_horizon_source_formula
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (belowPlanck : framework.belowPlanckInitialConditions initial)
    (radiation :
      framework.radiationDominated framework.standardModel initial)
    (adiabatic :
      framework.adiabaticExpansion framework.standardModel initial)
    (rw :
      framework.robertsonWalkerDescription
        framework.standardModel initial)
    (homogeneous : framework.homogeneousInitialState initial)
    (isotropic : framework.isotropicInitialState initial)
    (thermal : framework.thermalInitialState initial)
    (calculation : framework.StandardProblemsCalculation initial) :
    framework.StandardHorizonSourceFormulaAt initial := by
  have result :=
    calculation belowPlanck radiation adiabatic rw homogeneous isotropic thermal
  exact result.2.2.2.2.1

theorem the_standard_cosmology_calculation_exposes_actual_causal_reachability
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (belowPlanck : framework.belowPlanckInitialConditions initial)
    (radiation : framework.radiationDominated framework.standardModel initial)
    (adiabatic : framework.adiabaticExpansion framework.standardModel initial)
    (rw : framework.robertsonWalkerDescription framework.standardModel initial)
    (homogeneous : framework.homogeneousInitialState initial)
    (isotropic : framework.isotropicInitialState initial)
    (thermal : framework.thermalInitialState initial)
    (calculation : framework.StandardProblemsCalculation initial) :
    framework.standardHorizonFormulaReadoutRepresentsAt framework.standardHorizonFormulaReadout initial ∧
      ∃ normalization : Real, 0 < normalization ∧ ∀ time : Real, 0 < time →
        framework.standardHorizonFormulaReadout.horizonDistanceValueAt time = 2 * time ∧
        ∀ coordinate : Real, RadiationHorizon.Reachable normalization time coordinate ↔
          framework.standardHorizonFormulaReadout.scaleFactorValueAt time * |coordinate| <
            framework.standardHorizonFormulaReadout.horizonDistanceValueAt time := by
  have source := framework.standard_model_calculation_retains_horizon_source_formula initial
    belowPlanck radiation adiabatic rw homogeneous isotropic thermal calculation
  exact ⟨source.1, framework.standardHorizonFormulaReadout.source_formulas_determine_the_actual_radial_causal_region
    source.2⟩

/--
The standard-model calculation retains Guth's pp. 6-7 flatness formula chain
rather than allowing the fine-tuning output to stand in for it.
-/
theorem standard_model_calculation_retains_flatness_source_formula
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (belowPlanck : framework.belowPlanckInitialConditions initial)
    (radiation :
      framework.radiationDominated framework.standardModel initial)
    (adiabatic :
      framework.adiabaticExpansion framework.standardModel initial)
    (rw :
      framework.robertsonWalkerDescription
        framework.standardModel initial)
    (homogeneous : framework.homogeneousInitialState initial)
    (isotropic : framework.isotropicInitialState initial)
    (thermal : framework.thermalInitialState initial)
    (calculation : framework.StandardProblemsCalculation initial) :
    framework.StandardFlatnessSourceFormulaAt initial := by
  have result :=
    calculation belowPlanck radiation adiabatic rw homogeneous isotropic thermal
  exact result.2.2.2.2.2

/--
Guth's appendix makes the naturalness comparison explicit and interpretive:
at least one admissible baseline is judged natural, while naturally judged
initial conditions do not realize the observed-flatness target that the
standard model reaches only by extreme initial-value tuning.
-/
def FlatnessNaturalnessJudgment
    (framework : InflationFramework T) : Prop :=
  (∃ baseline,
      framework.admissibleInitial framework.standardModel baseline ∧
        framework.naturalInitial framework.standardModel baseline) ∧
    ∀ initial,
      framework.admissibleInitial framework.standardModel initial →
        framework.naturalInitial framework.standardModel initial →
          ¬framework.targetObtains
            framework.standardModel initial framework.flatnessTarget

/--
Preprint pp. 2-4 and appendix pp. 24-25: the numerical flatness diagnosis,
target-identification bridge, and separately stated naturalness judgment
realize the neutral nonvacuous fine-tuning proposition.
-/
theorem standard_model_flatness_diagnosis_realizes_shared_fine_tuning
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (belowPlanck : framework.belowPlanckInitialConditions initial)
    (radiation :
      framework.radiationDominated framework.standardModel initial)
    (adiabatic :
      framework.adiabaticExpansion framework.standardModel initial)
    (rw :
      framework.robertsonWalkerDescription
        framework.standardModel initial)
    (homogeneous : framework.homogeneousInitialState initial)
    (isotropic : framework.isotropicInitialState initial)
    (thermal : framework.thermalInitialState initial)
    (calculation : framework.StandardProblemsCalculation initial)
    (identification :
      framework.StandardProblemTargetIdentification initial)
    (naturalness : framework.FlatnessNaturalnessJudgment) :
    framework.selectedFineTuningContext
      |>.RequiresFineTunedInitialConditions
        framework.standardModel framework.flatnessTarget := by
  have diagnosis :=
    framework.standard_model_calculation_exposes_horizon_and_flatness_problems
      initial belowPlanck radiation adiabatic rw homogeneous isotropic thermal
        calculation identification
  have flatnessProblem : framework.FlatnessProblem initial :=
    diagnosis.2.2.2.2.2.1
  have target := identification.2.mpr flatnessProblem
  exact ⟨⟨initial, admissible, target⟩, naturalness.1, naturalness.2⟩

theorem sufficient_entropy_production_solves_both_standard_problems
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (entropy : framework.nonadiabaticEntropyProduction initial)
    (flatness :
      framework.entropyAmplificationSufficientForFlatness initial)
    (horizon :
      framework.entropyAmplificationSufficientForHorizon initial)
    (calculation : framework.EntropyResolutionCalculation initial) :
    framework.mechanismProduces framework.inflationaryMechanism
        framework.standardModel initial framework.flatnessTarget ∧
      framework.mechanismProduces framework.inflationaryMechanism
        framework.standardModel initial framework.horizonTarget ∧
      framework.nearlyCriticalDensityProduced initial ∧
      framework.horizonStillExists initial ∧
      framework.horizonMovedBeyondObservedScale initial :=
  calculation entropy flatness horizon

theorem false_vacuum_supercooling_realizes_inflationary_mechanism
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (transition : framework.firstOrderPhaseTransition phase)
    (lowRate : framework.lowNucleationRate rate phase)
    (supercooling :
      framework.supercoolsByRequiredAmount initial phase)
    (falseVacuum : framework.metastableFalseVacuum phase)
    (positive : framework.falseVacuumEnergyPositive phase)
    (dominates : framework.falseVacuumEnergyDominates initial phase)
    (lorentz : framework.falseVacuumLorentzInvariant phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (smallRate :
      framework.zeroTemperatureNucleationVerySmall rate phase)
    (calculation :
      framework.FalseVacuumMechanismCalculation initial phase rate) :
    framework.latentHeatReleased phase ∧
      framework.reheatsNearCriticalTemperature initial phase ∧
      framework.entropyDensityAmplified initial phase ∧
      framework.equationThreeFourEntropyScaleFactorValueAt initial phase ∧
      framework.scaleFactorContinuousDuringReheating initial phase ∧
      framework.falseVacuumHasNegativePressure phase ∧
      framework.exponentialCooling initial ∧
      framework.exponentialExpansion initial ∧
      framework.nonadiabaticEntropyProduction initial ∧
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial ∧
      framework.hugeExpansionBeforeTransitionPlausible initial phase ∧
      framework.FalseVacuumExpansionSourceFormulaAt initial phase :=
  calculation transition lowRate supercooling falseVacuum positive dominates
    lorentz tunneling smallRate

/--
The completed false-vacuum calculation retains Guth's displayed reheating
ratio, not merely a named entropy-density amplification claim.
-/
theorem false_vacuum_supercooling_retains_equation_three_four_entropy_scale_factor
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (transition : framework.firstOrderPhaseTransition phase)
    (lowRate : framework.lowNucleationRate rate phase)
    (supercooling :
      framework.supercoolsByRequiredAmount initial phase)
    (falseVacuum : framework.metastableFalseVacuum phase)
    (positive : framework.falseVacuumEnergyPositive phase)
    (dominates : framework.falseVacuumEnergyDominates initial phase)
    (lorentz : framework.falseVacuumLorentzInvariant phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (smallRate :
      framework.zeroTemperatureNucleationVerySmall rate phase)
    (calculation :
      framework.FalseVacuumMechanismCalculation initial phase rate) :
    framework.equationThreeFourEntropyScaleFactorValueAt initial phase :=
  (calculation transition lowRate supercooling falseVacuum positive dominates
    lorentz tunneling smallRate).2.2.2.1

/--
The completed false-vacuum calculation retains the equations that make
Guth's exponential-expansion output physical: the shifted density law,
temperature Friedmann equation, curvature split, approximate cooling law,
and scale-factor/Hubble relations.
-/
theorem false_vacuum_supercooling_retains_expansion_source_formula
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (transition : framework.firstOrderPhaseTransition phase)
    (lowRate : framework.lowNucleationRate rate phase)
    (supercooling :
      framework.supercoolsByRequiredAmount initial phase)
    (falseVacuum : framework.metastableFalseVacuum phase)
    (positive : framework.falseVacuumEnergyPositive phase)
    (dominates : framework.falseVacuumEnergyDominates initial phase)
    (lorentz : framework.falseVacuumLorentzInvariant phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (smallRate :
      framework.zeroTemperatureNucleationVerySmall rate phase)
    (calculation :
      framework.FalseVacuumMechanismCalculation initial phase rate) :
    framework.FalseVacuumExpansionSourceFormulaAt initial phase := by
  rcases calculation transition lowRate supercooling falseVacuum positive
      dominates lorentz tunneling smallRate with
    ⟨_, _, _, _, _, _, _, _, _, _, _, formula⟩
  exact formula

theorem local_subhorizon_patch_can_generate_observed_homogeneity
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (calculation : framework.LocalPatchCalculation initial region) :
    framework.locallyHomogeneous region ∧
      framework.locallyIsotropic region ∧
      framework.locallyThermal region ∧
      framework.localScaleBelowHorizon region ∧
      framework.inflationExpandsPatchBeyondObservedRegion region initial ∧
      ¬framework.globalInitialHomogeneityRequired initial :=
  calculation chaotic hot thermalization anisotropy inhomogeneity expansion

theorem inflation_dilutes_strictly_conserved_quantities
    (framework : InflationFramework T)
    (quantity : T.Quantity) (initial : T.InitialCondition)
    (phase : T.Phase)
    (conserved : framework.strictlyConserved quantity)
    (entropyAmplified :
      framework.entropyDensityAmplified initial phase)
    (calculation :
      framework.ConservedQuantityDilutionForPhase quantity initial phase) :
    framework.dilutedBelowMeasurability quantity initial ∧
      ¬framework.presentValueMeasurable quantity initial :=
  calculation conserved entropyAmplified

theorem exact_baryon_conservation_would_fail_but_post_reheating_baryogenesis_can_avoid_it
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (diluted :
      framework.dilutedBelowMeasurability
        framework.baryonNumber initial)
    (exactFailure :
      framework.exactBaryonConservation initial →
        framework.exactConservationMakesScenarioUntenable
          framework.baryonNumber initial)
    (violation : framework.grandUnifiedBaryonViolation initial)
    (regeneration : framework.baryogenesisAfterReheating initial)
    (calculation : framework.BaryonRecoveryCalculation initial) :
    (framework.exactBaryonConservation initial →
      framework.exactConservationMakesScenarioUntenable
        framework.baryonNumber initial) ∧
      framework.baryonObjectionAvoided initial :=
  ⟨exactFailure, calculation diluted violation regeneration⟩

theorem uncorrelated_coalescing_higgs_bubble_family_produces_magnetic_monopole
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (stable : framework.monopoleTopologicallyStable defect)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect) :
    framework.IsMagneticMonopole defect ∧
      ¬framework.higgsFieldsAlignUniformlyAcrossCoalescedFamily
        family phase ∧
      framework.coalescedBubbleFamilyProducesDefect
        family defect phase ∧
      framework.monopoleCreatedDuringTransition defect phase ∧
      framework.MonopoleCountComparableToBubbleCount defect phase := by
  have result := calculation uncorrelated coalescence
  exact
    ⟨⟨result.2.2.1, result.2.2.2.1, stable⟩,
      result.1, result.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2⟩

theorem kibble_monopole_inputs_make_shared_defect_formation_applicable
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (gut : framework.grandUnifiedTransition phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.DefectFormationRouteApplicableAt
        (framework.sharedDefectFormationModel family phase defect) := by
  let shared :=
    framework.toCausalDomainDefectFormationContext family phase defect
  let model := framework.sharedDefectFormationModel family phase defect
  have selectedSetup : shared.SelectedDefectFormationSetupAt model :=
    framework.paper_inputs_make_shared_selected_defect_formation_setup
      family phase defect ⟨gut, uncorrelated⟩
  have sharedAssembly : shared.CollectiveAssemblyAt model := by
    exact ⟨rfl, rfl, coalescence⟩
  have result := calculation uncorrelated coalescence
  have sharedCalculation :
      shared.TopologicalObstructionCalculationAt model := by
    intro _ _
    exact
      ⟨(fun extension => result.1 extension.2),
        ⟨rfl, result.2.2.1⟩⟩
  have sharedInterpretation :
      shared.DefectInterpretationAt model := by
    intro _ _ _
    exact
      ⟨rfl, rfl, result.2.1, result.2.2.1,
        result.2.2.2.1, result.2.2.2.2.1⟩
  exact
    shared.setup_assembly_calculation_and_interpretation_make_route_applicable
      selectedSetup.1 selectedSetup.2 sharedAssembly sharedCalculation
        sharedInterpretation

theorem kibble_monopole_route_realizes_shared_defect_formation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (gut : framework.grandUnifiedTransition phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.EstablishedCausalDomainDefectFormationAt
        (framework.sharedDefectFormationModel family phase defect) :=
  framework.toCausalDomainDefectFormationContext family phase defect
    |>.applicable_route_establishes_causal_domain_defect_formation
      (framework
        |>.kibble_monopole_inputs_make_shared_defect_formation_applicable
          family phase defect gut uncorrelated coalescence calculation)

theorem
    kibble_monopole_route_exhibits_nonvacuous_shared_defect_formation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (gut : framework.grandUnifiedTransition phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.NonvacuousCausalDomainDefectFormationAt
        (framework.sharedDefectFormationModel family phase defect) :=
  framework.toCausalDomainDefectFormationContext family phase defect
    |>.established_formation_exhibits_nonvacuous_causal_domain_defect_formation
      (framework
        |>.kibble_monopole_route_realizes_shared_defect_formation
          family phase defect gut uncorrelated coalescence calculation)

/--
Guth's selected bubble-family realization of Kibble's argument structurally
explains the selected transition defect only after coalescence, failed global
Higgs alignment, the knot calculation, and the physical monopole bridge.
-/
theorem kibble_monopole_route_realizes_structural_defect_formation_explanation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (gut : framework.grandUnifiedTransition phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.DirectStructuralDefectFormationExplanationAt
        (framework.sharedDefectFormationModel family phase defect) :=
  framework.toCausalDomainDefectFormationContext family phase defect
    |>.applicable_route_realizes_structural_defect_formation_explanation
      (framework
        |>.kibble_monopole_inputs_make_shared_defect_formation_applicable
          family phase defect gut uncorrelated coalescence calculation)

/-
Source: original SLAC preprint pp. 18-19. Guth explicitly attributes the
bubble-coalescence production mechanism to Kibble, specializes its independent
order parameters to Higgs orientations, and only then adds abundance bounds.
-/
theorem
    guth_imported_kibble_inputs_realize_source_structural_defect_formation_explanation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (gut : framework.grandUnifiedTransition phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation family phase defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.SourceStructuralCausalDomainDefectFormationExplanationAt
        (framework.sharedDefectFormationModel family phase defect)
        .importedKibbleBubbleCoalescenceMechanism
        (framework.GuthDefectFormationSourceObtains
          family phase defect) := by
  have applicable :=
    framework.kibble_monopole_inputs_make_shared_defect_formation_applicable
      family phase defect gut uncorrelated coalescence calculation
  exact
    (framework.toCausalDomainDefectFormationContext family phase defect)
      |>.source_derivation_and_applicable_route_realize_source_structural_defect_formation_explanation
        .importedKibbleBubbleCoalescenceMechanism
        (framework.GuthDefectFormationSourceObtains family phase defect)
        ⟨gut, uncorrelated, coalescence, calculation⟩
        applicable

theorem established_guth_defect_formation_realizes_every_shared_claim
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (established :
      framework.toCausalDomainDefectFormationContext family phase defect
        |>.EstablishedCausalDomainDefectFormationAt
          (framework.sharedDefectFormationModel family phase defect)) :
    ∀ claim,
      framework.toCausalDomainDefectFormationContext family phase defect
        |>.SharedClaimHoldsAt
          (framework.sharedDefectFormationModel family phase defect)
            claim :=
  framework.toCausalDomainDefectFormationContext family phase defect
    |>.established_formation_realizes_every_shared_claim
      (framework.sharedDefectFormationModel family phase defect)
        established

/--
Ground Guth's selected bubble-family model from exact retained semantics and
the independent-domain setup, before collective coalescence, obstruction, or
defect production is established.
-/
theorem guth_defect_model_inputs_establish_grounding
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (setup :
      framework.SelectedIndependentBubbleMonopoleSetup family phase) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.TheoryModelGroundingAt
        (framework.toCausalDomainDefectFormationInterpretation
          family phase defect)
        .grandUnifiedMonopoleProduction .selectedGrandUnifiedTransition
          (framework.sharedDefectFormationModel family phase defect) := by
  apply
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.theory_model_inputs_establish_grounding
        (framework.toCausalDomainDefectFormationInterpretation
          family phase defect)
        .grandUnifiedMonopoleProduction .selectedGrandUnifiedTransition
          (framework.sharedDefectFormationModel family phase defect)
  · exact
      framework.defect_formation_model_retains_paper_semantics
        family phase defect
  · exact
      framework.paper_inputs_make_shared_selected_defect_formation_setup
        family phase defect setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem kibble_monopole_inputs_establish_grounded_shared_defect_formation
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (gut : framework.grandUnifiedTransition phase)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (calculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect) :
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.TheoryModelGroundedCausalDomainDefectFormationAt
        (framework.toCausalDomainDefectFormationInterpretation
          family phase defect)
        .grandUnifiedMonopoleProduction .selectedGrandUnifiedTransition
          (framework.sharedDefectFormationModel family phase defect) := by
  have established :=
    framework.kibble_monopole_route_realizes_shared_defect_formation
      family phase defect gut uncorrelated coalescence calculation
  exact
    framework.toCausalDomainDefectFormationContext family phase defect
      |>.established_formation_and_grounding_establish_grounded_result
        (framework.toCausalDomainDefectFormationInterpretation
          family phase defect)
        established
        (framework
          |>.guth_defect_model_inputs_establish_grounding
            family phase defect ⟨gut, uncorrelated⟩)

theorem grounded_guth_defect_formation_transfers_every_shared_claim
    (framework : InflationFramework T)
    (family : T.Bubble → Prop) (phase : T.Phase)
    (defect : T.Defect)
    (grounded :
      framework.toCausalDomainDefectFormationContext family phase defect
        |>.TheoryModelGroundedCausalDomainDefectFormationAt
          (framework.toCausalDomainDefectFormationInterpretation
            family phase defect)
          .grandUnifiedMonopoleProduction .selectedGrandUnifiedTransition
            (framework.sharedDefectFormationModel family phase defect)) :
    ∀ claim,
      (framework.toCausalDomainDefectFormationContext family phase defect
        |>.toTheoryModelContext
          (framework.toCausalDomainDefectFormationInterpretation
            family phase defect)
        |>.theoryEntails
          (CausalDomainDefectFormationContext.defectFormationTheoryAt
            GuthDefectFormationTheory.grandUnifiedMonopoleProduction
              (framework.sharedDefectFormationModel
                family phase defect))
          claim ()) ∧
        (framework.toCausalDomainDefectFormationContext family phase defect
          |>.toTheoryModelContext
            (framework.toCausalDomainDefectFormationInterpretation
              family phase defect)
          |>.trueIn
            (CausalDomainDefectFormationContext.defectFormationWorldAt
              GuthDefectFormationWorld.selectedGrandUnifiedTransition
                (framework.sharedDefectFormationModel
                  family phase defect))
            claim ()) :=
  framework.toCausalDomainDefectFormationContext family phase defect
    |>.grounded_formation_transfers_every_claim_to_theory_and_world
      grounded

theorem monopole_production_problem_also_favors_inflation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (family : T.Bubble → Prop) (defect : T.Defect) (rate : T.Rate)
    (gut : framework.grandUnifiedTransition phase)
    (stable : framework.monopoleTopologicallyStable defect)
    (uncorrelated :
      framework.UncorrelatedHiggsBubbleFamily family phase)
    (coalescence :
      framework.bubbleFamilyCoalescesToFillSpace family phase)
    (kibbleCalculation :
      framework.KibbleMonopoleProductionCalculation
        family phase defect)
    (absent :
      framework.monopoleAbsentInHighTemperaturePhase defect phase)
    (overproduction :
      framework.standardTransitionOverproducesMonopoles defect phase)
    (bound : framework.MonopoleHorizonSourceFormulaAt defect phase)
    (revision :
      framework.StrongTransitionMonopoleRevisionSourceFormulaAt
        initial phase)
    (supercooling :
      framework.sufficientSupercoolingForMonopoleBound initial phase)
    (calculation :
      framework.MonopoleCalculation initial phase defect rate) :
    framework.IsMagneticMonopole defect ∧
      ¬framework.higgsFieldsAlignUniformlyAcrossCoalescedFamily
        family phase ∧
      framework.coalescedBubbleFamilyProducesDefect
        family defect phase ∧
      framework.monopoleCreatedDuringTransition defect phase ∧
      framework.MonopoleCountComparableToBubbleCount defect phase ∧
      framework.monopoleAbundanceSuppressed defect initial ∧
      (framework.rapidNucleationAvoidsExponentialGrowth rate initial →
        framework.rapidNucleationOverproducesMonopoles
          rate defect initial) ∧
      framework.monopoleProblemFavorsInflation defect initial := by
  have production :=
    framework.uncorrelated_coalescing_higgs_bubble_family_produces_magnetic_monopole
      family phase defect stable uncorrelated coalescence
        kibbleCalculation
  have abundance :=
    calculation gut production.1 absent production.2.2.2.1
      overproduction bound revision supercooling
  exact
    ⟨production.1, production.2.1, production.2.2.1,
      production.2.2.2.1, production.2.2.2.2,
      abundance.1, abundance.2.1, abundance.2.2⟩

theorem presumed_subcritical_rate_yields_finite_clusters
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (calculation :
      framework.PercolationCalculation initial phase rate) :
    ¬framework.newPhasePercolates initial phase ∧
      framework.finiteSeparatedNewPhaseClusters initial phase ∧
      framework.fewLargestBubblesPerFiniteCluster initial phase := by
  have result := calculation (regimeAssessment slow)
  exact result

/--
Guth's point (iv): volume conversion and connectivity are distinct. Even as
the converted new-phase fraction becomes arbitrarily large, a subcritical
bubble system need not percolate.
-/
theorem presumed_subcritical_rate_allows_large_fraction_without_percolation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (conversion : framework.arbitrarilyLargeNewPhaseVolumeFraction initial phase)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (calculation :
      framework.PercolationCalculation initial phase rate) :
    framework.arbitrarilyLargeNewPhaseVolumeFraction initial phase ∧
      ¬framework.newPhasePercolates initial phase := by
  have result := calculation (regimeAssessment slow)
  exact ⟨conversion, result.1⟩

theorem finite_clusters_block_large_bubble_thermalization
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (finiteClusters :
      framework.finiteSeparatedNewPhaseClusters initial phase)
    (fewLargest :
      framework.fewLargestBubblesPerFiniteCluster initial phase)
    (calculation :
      framework.ClusterThermalizationCalculation initial phase) :
    ¬framework.sufficientLargeBubbleCollisions initial phase :=
  calculation walls collisions range finiteClusters fewLargest

theorem failed_large_bubble_thermalization_yields_inhomogeneous_exit
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (random : framework.randomBubbleFormation initial phase)
    (insufficientCollisions :
      ¬framework.sufficientLargeBubbleCollisions initial phase)
    (assessment :
      framework.GracefulExitAssessment initial phase) :
    framework.grossInhomogeneityProduced initial ∧
      ¬framework.smoothExitFromInflation initial ∧
      framework.sideEffect framework.inflationaryMechanism
        framework.standardModel initial
          framework.inhomogeneityConsequence ∧
      framework.sideEffect framework.inflationaryMechanism
        framework.standardModel initial
          framework.incompleteTransitionConsequence :=
  assessment random insufficientCollisions

/--
Raw source premises for Guth preprint pp. 20-22. The relation retains the
separate first-order setup, slow-nucleation regime assessment, imported
percolation calculation, finite-cluster thermalization calculation, and
graceful-exit interpretation without storing a shared obstruction endpoint.
-/
def guthBubbleCompletionDerivationObtains
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase) (rate : T.Rate) :
    GuthBubbleCompletionDerivation -> Prop
  | .slowNucleationPercolationAndThermalizationFailure =>
      framework.firstOrderPhaseTransition phase ∧
        framework.bubbleNucleationIsTunneling phase ∧
          framework.exponentialExpansion initial ∧
            framework.hugeExpansionBeforeTransitionPlausible initial phase ∧
              framework.slowNucleationRelativeToExpansion rate initial ∧
                framework.randomBubbleFormation initial phase ∧
                  framework.latentHeatInitiallyInBubbleWalls phase ∧
                    framework.thermalizationRequiresManyWallCollisions phase ∧
                      framework.enormousBubbleSizeRange initial phase ∧
                        framework.PercolationRegimeAssessment
                          initial phase rate ∧
                          framework.PercolationCalculation
                            initial phase rate ∧
                            framework.ClusterThermalizationCalculation
                              initial phase ∧
                              framework.GracefulExitAssessment initial phase

theorem slow_nucleation_realizes_shared_bubble_competition_calculation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (calculation :
      framework.PercolationCalculation initial phase rate) :
    framework.toBubbleTransitionCompletionContext initial rate phase
        |>.BubbleCompetitionCalculationAt initial rate phase := by
  intro _
  have belowThreshold := regimeAssessment slow
  have percolation := calculation belowThreshold
  exact ⟨⟨slow, belowThreshold⟩, percolation.1⟩

theorem percolation_thermalization_realizes_shared_incomplete_transition_bridge
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
        |>.IncompleteTransitionBridgeAt initial rate phase := by
  intro _ competition _
  have percolation := percolationCalculation competition.2
  have insufficientCollisions :=
    thermalizationCalculation walls collisions range
      percolation.2.1 percolation.2.2
  exact (exitAssessment random insufficientCollisions).2.2.2

theorem slow_nucleation_inputs_make_shared_bubble_route_applicable
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.BubbleCompletionRouteApplicableAt initial rate phase :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.setup_calculation_and_bridge_make_route_applicable
      (framework.bubble_transition_inputs_realize_shared_selected_setup
        initial phase rate firstOrder tunneling expansion hugeExpansion)
      (framework.slow_nucleation_realizes_shared_bubble_competition_calculation
        initial phase rate slow regimeAssessment percolationCalculation)
      (framework
        |>.percolation_thermalization_realizes_shared_incomplete_transition_bridge
          initial phase rate random walls collisions range
            percolationCalculation thermalizationCalculation exitAssessment)

/--
Guth's typed source reconstructs the raw shared route; it does not store the
established obstruction as source data.
-/
theorem guth_bubble_source_derivation_makes_shared_route_applicable
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (source :
      framework.guthBubbleCompletionDerivationObtains initial phase rate
        .slowNucleationPercolationAndThermalizationFailure) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.BubbleCompletionRouteApplicableAt initial rate phase := by
  rcases source with
    ⟨firstOrder, tunneling, expansion, hugeExpansion, slow, random, walls,
      collisions, range, regimeAssessment, percolationCalculation,
      thermalizationCalculation, exitAssessment⟩
  exact
    framework
      |>.slow_nucleation_inputs_make_shared_bubble_route_applicable
        initial phase rate firstOrder tunneling expansion hugeExpansion
          slow random walls collisions range regimeAssessment
            percolationCalculation thermalizationCalculation exitAssessment

/-- The raw Guth route realizes the ordinary shared structural explanation. -/
theorem
    slow_nucleation_inputs_realize_structural_bubble_completion_obstruction_explanation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.DirectStructuralBubbleCompletionObstructionExplanationAt
        initial rate phase :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.applicable_route_realizes_structural_bubble_completion_obstruction_explanation
      (framework
        |>.slow_nucleation_inputs_make_shared_bubble_route_applicable
          initial phase rate firstOrder tunneling expansion hugeExpansion
            slow random walls collisions range regimeAssessment
              percolationCalculation thermalizationCalculation exitAssessment)

/--
The original slow-nucleation route realizes a source-sensitive shared
explanation without consuming an established bubble obstruction.
-/
theorem
    slow_nucleation_source_inputs_realize_source_structural_bubble_completion_obstruction_explanation
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (source :
      framework.guthBubbleCompletionDerivationObtains initial phase rate
        .slowNucleationPercolationAndThermalizationFailure) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
        initial rate phase
          .slowNucleationPercolationAndThermalizationFailure
          (framework.guthBubbleCompletionDerivationObtains
            initial phase rate) :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.source_derivation_and_applicable_route_realize_source_structural_bubble_completion_obstruction_explanation
      .slowNucleationPercolationAndThermalizationFailure
      (framework.guthBubbleCompletionDerivationObtains initial phase rate)
      source
      (framework.guth_bubble_source_derivation_makes_shared_route_applicable
        initial phase rate source)

theorem slow_nucleation_realizes_shared_bubble_completion_obstruction
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
        |>.EstablishedBubbleCompletionObstructionAt
          initial rate phase := by
  exact
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.applicable_route_establishes_bubble_completion_obstruction
        (framework
          |>.slow_nucleation_inputs_make_shared_bubble_route_applicable
            initial phase rate firstOrder tunneling expansion hugeExpansion
              slow random walls collisions range regimeAssessment
                percolationCalculation thermalizationCalculation
                  exitAssessment)

/--
Preprint pp. 20-22: the slow-nucleation route has an actual bubble setup,
expansion dominance, failed connected completion, and the selected incomplete-
transition side effect, rather than only vacuous implication-valued bridges.
-/
theorem
    slow_nucleation_exhibits_nonvacuous_shared_bubble_completion_obstruction
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    (framework.bubbleTransitionModel initial rate phase)
      |>.NonvacuousBubbleCompletionObstructionAt :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.established_obstruction_exhibits_nonvacuous_bubble_completion_obstruction
      (framework
        |>.slow_nucleation_realizes_shared_bubble_completion_obstruction
          initial phase rate firstOrder tunneling expansion hugeExpansion
            slow random walls collisions range regimeAssessment
              percolationCalculation thermalizationCalculation
                exitAssessment)

theorem established_guth_bubble_obstruction_realizes_every_shared_claim
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (phase : T.Phase)
    (rate : T.Rate)
    (established :
      framework.toBubbleTransitionCompletionContext initial rate phase
        |>.EstablishedBubbleCompletionObstructionAt
          initial rate phase) :
    ∀ claim,
      framework.toBubbleTransitionCompletionContext initial rate phase
        |>.BubbleTransitionClaimHoldsAt
          (framework.bubbleTransitionModel initial rate phase) claim :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.established_obstruction_realizes_every_shared_claim established

/--
Preprint pp. 21-22: the failed-collision route supplies the selected side
effect; its classification as unacceptable remains an explicit premise.
-/
theorem established_guth_bubble_obstruction_and_unacceptability_realize_scoped_viability_failure
    (framework : InflationFramework T)
    {initial : T.InitialCondition} {phase : T.Phase} {rate : T.Rate}
    (established :
      framework.toBubbleTransitionCompletionContext initial rate phase
        |>.EstablishedBubbleCompletionObstructionAt initial rate phase)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (unacceptable :
      framework.unacceptable framework.standardModel
        framework.incompleteTransitionConsequence) :
    framework.selectedViabilityContext.FailsViabilityAt
      framework.inflationaryMechanism framework.standardModel initial :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.established_obstruction_and_unacceptability_establish_scoped_viability_failure
      established admissible applies unacceptable

theorem bubble_transition_model_inputs_establish_theory_model_grounding
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.TheoryModelGroundingAt
        (framework.toBubbleTransitionInterpretation initial rate phase)
        .oldInflationTheory .selectedFalseVacuumCosmology
        initial rate phase := by
  apply
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.theory_model_inputs_establish_grounding
        (framework.toBubbleTransitionInterpretation initial rate phase)
  · exact
      framework.bubble_transition_inputs_realize_shared_selected_setup
        initial phase rate firstOrder tunneling expansion hugeExpansion
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim conclusion
    exact conclusion
  · intro _claim conclusion
    exact conclusion

theorem slow_nucleation_establishes_theory_model_grounded_bubble_obstruction
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (expansion : framework.exponentialExpansion initial)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.TheoryModelGroundedBubbleCompletionObstructionAt
        (framework.toBubbleTransitionInterpretation initial rate phase)
        .oldInflationTheory .selectedFalseVacuumCosmology
        initial rate phase := by
  have established :=
    framework.slow_nucleation_realizes_shared_bubble_completion_obstruction
      initial phase rate firstOrder tunneling expansion hugeExpansion slow
        random walls collisions range regimeAssessment percolationCalculation
        thermalizationCalculation exitAssessment
  exact
    framework.toBubbleTransitionCompletionContext initial rate phase
      |>.established_obstruction_and_grounding_establish_grounded_obstruction
        (framework.toBubbleTransitionInterpretation initial rate phase)
        established
        (framework
          |>.bubble_transition_model_inputs_establish_theory_model_grounding
            initial phase rate firstOrder tunneling expansion hugeExpansion)

theorem grounded_guth_bubble_obstruction_transfers_every_shared_claim
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (phase : T.Phase)
    (rate : T.Rate)
    (grounded :
      framework.toBubbleTransitionCompletionContext initial rate phase
        |>.TheoryModelGroundedBubbleCompletionObstructionAt
          (framework.toBubbleTransitionInterpretation initial rate phase)
          .oldInflationTheory .selectedFalseVacuumCosmology
          initial rate phase) :
    ∀ claim,
      (framework.toBubbleTransitionCompletionContext initial rate phase
        |>.toTheoryModelContext
          (framework.toBubbleTransitionInterpretation initial rate phase)
        |>.theoryEntails
          (bubbleTransitionTheoryAt
            GuthBubbleTheory.oldInflationTheory
            (framework.bubbleTransitionModel initial rate phase))
          claim ()) ∧
        (framework.toBubbleTransitionCompletionContext initial rate phase
          |>.toTheoryModelContext
            (framework.toBubbleTransitionInterpretation initial rate phase)
          |>.trueIn
            (bubbleTransitionWorldAt
              GuthBubbleWorld.selectedFalseVacuumCosmology
              (framework.bubbleTransitionModel initial rate phase))
            claim ()) :=
  framework.toBubbleTransitionCompletionContext initial rate phase
    |>.grounded_obstruction_transfers_all_claims_to_theory_and_world
      grounded

theorem slow_nucleation_prevents_a_homogeneous_graceful_exit
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (slow :
      framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions :
      framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment :
      framework.GracefulExitAssessment initial phase) :
    framework.finiteSeparatedNewPhaseClusters initial phase ∧
      ¬framework.sufficientLargeBubbleCollisions initial phase ∧
      framework.grossInhomogeneityProduced initial ∧
      ¬framework.smoothExitFromInflation initial ∧
      framework.sideEffect framework.inflationaryMechanism
        framework.standardModel initial
          framework.inhomogeneityConsequence ∧
      framework.sideEffect framework.inflationaryMechanism
        framework.standardModel initial
          framework.incompleteTransitionConsequence := by
  have percolation :=
    framework.presumed_subcritical_rate_yields_finite_clusters
      initial phase rate slow regimeAssessment percolationCalculation
  have insufficientCollisions :=
    framework.finite_clusters_block_large_bubble_thermalization
      initial phase walls collisions range percolation.2.1
        percolation.2.2 thermalizationCalculation
  have exit :=
    framework.failed_large_bubble_thermalization_yields_inhomogeneous_exit
      initial phase random insufficientCollisions exitAssessment
  exact
    ⟨percolation.2.1, insufficientCollisions, exit.1,
      exit.2.1, exit.2.2.1, exit.2.2.2⟩

def InflationarySolutionRule
    (framework : InflationFramework T) : Prop :=
  ∀ initial,
    framework.admissibleInitial framework.standardModel initial →
      framework.mechanismApplies framework.inflationaryMechanism
          framework.standardModel initial →
        framework.mechanismProduces framework.inflationaryMechanism
            framework.standardModel initial framework.horizonTarget ∧
        framework.mechanismProduces framework.inflationaryMechanism
            framework.standardModel initial framework.flatnessTarget

/--
Raw source premises for Guth's preprint pp. 9-10 and 16-17. A locally
equilibrated sub-horizon patch, accelerated expansion, coverage of the
observed region, and separate horizon/flatness transfer remain explicit.
The relation stores neither an established shared patch nor graceful-exit,
reheating, or monopole conclusions.
-/
def guthInflationaryPatchDerivationObtains
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region) :
    GuthInflationaryPatchDerivation → Prop
  | .localSubhorizonPatchExpansionAndProblemTransfer =>
      framework.chaoticGlobalInitialStateAllowed initial ∧
        framework.hotLocalRegion region initial ∧
          framework.localThermalizationExpected region ∧
            framework.anisotropyDampingImported region ∧
              framework.inhomogeneityDampingExpected region ∧
                framework.exponentialExpansion initial ∧
                  framework.LocalPatchCalculation initial region ∧
                    framework.admissibleInitial framework.standardModel initial ∧
                      framework.mechanismApplies
                          framework.inflationaryMechanism
                            framework.standardModel initial ∧
                        framework.InflationarySolutionRule ∧
                          framework.horizonTarget ≠ framework.flatnessTarget

theorem inflationary_solution_rule_realizes_shared_solution_semantics
    (framework : InflationFramework T)
    (rule : framework.InflationarySolutionRule) :
    framework.selectedSolutionContext.Solves
      framework.inflationaryMechanism framework.standardModel
        framework.InflationTargets := by
  intro initial admissible applies target selected
  rcases selected with rfl | rfl
  · exact (rule initial admissible applies).1
  · exact (rule initial admissible applies).2

theorem inflationary_solution_rule_realizes_shared_patch_homogeneity_bridge
    (framework : InflationFramework T)
    (rule : framework.InflationarySolutionRule)
    (region : T.Region) (initial : T.InitialCondition) :
    (framework.inflationaryPatchModel initial region)
      |>.HomogeneityTransferBridge := by
  intro admissible applies homogeneous expansion coverage
  exact (rule initial admissible applies).1

theorem inflationary_solution_rule_realizes_shared_patch_flatness_bridge
    (framework : InflationFramework T)
    (rule : framework.InflationarySolutionRule)
    (region : T.Region) (initial : T.InitialCondition) :
    (framework.inflationaryPatchModel initial region)
      |>.FlatnessTransferBridge := by
  intro admissible applies expansion
  exact (rule initial admissible applies).2

theorem local_patch_and_solution_rule_make_shared_patch_route_applicable
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation :
      framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule) :
    framework.toInflationaryPatchContext initial region
      |>.PatchExpansionRouteApplicableAt
        (framework.inflationaryPatchModel initial region) := by
  have localResult :=
    framework.local_subhorizon_patch_can_generate_observed_homogeneity
      initial region chaotic hot thermalization anisotropy
        inhomogeneity expansion localCalculation
  let shared := framework.toInflationaryPatchContext initial region
  have homogeneityBridge :
      (framework.inflationaryPatchModel initial region)
        |>.HomogeneityTransferBridge :=
    framework
      |>.inflationary_solution_rule_realizes_shared_patch_homogeneity_bridge
        solutionRule region initial
  have flatnessBridge :
      (framework.inflationaryPatchModel initial region)
        |>.FlatnessTransferBridge :=
    framework
      |>.inflationary_solution_rule_realizes_shared_patch_flatness_bridge
        solutionRule region initial
  exact
    shared.setup_and_bridges_make_patch_route_applicable
      (framework
        |>.inflationary_patch_model_retains_paper_selected_data
          initial region)
      ⟨admissible, applies, localResult.1, expansion,
        localResult.2.2.2.2.1⟩
      homogeneityBridge flatnessBridge

/--
Guth's typed local-patch source reconstructs the raw shared route rather than
storing an established patch endpoint.
-/
theorem
    guth_inflationary_patch_source_derivation_makes_shared_route_applicable
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region)
    (source :
      framework.guthInflationaryPatchDerivationObtains initial region
        .localSubhorizonPatchExpansionAndProblemTransfer) :
    framework.toInflationaryPatchContext initial region
      |>.PatchExpansionRouteApplicableAt
        (framework.inflationaryPatchModel initial region) := by
  rcases source with
    ⟨chaotic, hot, thermalization, anisotropy, inhomogeneity, expansion,
      localCalculation, admissible, applies, solutionRule, _distinctTargets⟩
  exact
    framework
      |>.local_patch_and_solution_rule_make_shared_patch_route_applicable
        initial region chaotic hot thermalization anisotropy inhomogeneity
          expansion localCalculation admissible applies solutionRule

/--
The original local-subhorizon-patch argument realizes the source-sensitive
shared explanation without consuming an established patch, bubble failure, or
monopole result.
-/
theorem
    local_subhorizon_patch_source_inputs_realize_source_structural_inflationary_patch_explanation
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region)
    (source :
      framework.guthInflationaryPatchDerivationObtains initial region
        .localSubhorizonPatchExpansionAndProblemTransfer) :
    framework.toInflationaryPatchContext initial region
      |>.DirectSourceStructuralInflationaryPatchExplanationAt
        (framework.inflationaryPatchModel initial region)
        GuthInflationaryPatchDerivation.localSubhorizonPatchExpansionAndProblemTransfer
        (framework.guthInflationaryPatchDerivationObtains initial region) := by
  rcases source with
    ⟨chaotic, hot, thermalization, anisotropy, inhomogeneity, expansion,
      localCalculation, admissible, applies, solutionRule, distinctTargets⟩
  have sourceRealized :
      framework.guthInflationaryPatchDerivationObtains initial region
        .localSubhorizonPatchExpansionAndProblemTransfer :=
    ⟨chaotic, hot, thermalization, anisotropy, inhomogeneity, expansion,
      localCalculation, admissible, applies, solutionRule, distinctTargets⟩
  have route :=
    framework
      |>.local_patch_and_solution_rule_make_shared_patch_route_applicable
        initial region chaotic hot thermalization anisotropy inhomogeneity
          expansion localCalculation admissible applies solutionRule
  have distinct :
      (framework.inflationaryPatchModel initial region).homogeneityTarget ≠
        (framework.inflationaryPatchModel initial region).flatnessTarget := by
    simpa [inflationaryPatchModel, toInflationaryPatchContext,
      InflationaryPatchContext.selectedCalculation,
      InflationaryPatchContext.calculationModelAt] using distinctTargets
  exact
    framework.toInflationaryPatchContext initial region
      |>.source_derivation_route_and_distinct_targets_realize_source_structural_inflationary_patch_explanation
        .localSubhorizonPatchExpansionAndProblemTransfer
        (framework.guthInflationaryPatchDerivationObtains initial region)
        sourceRealized route distinct

theorem local_patch_and_solution_rule_realize_shared_inflationary_patch
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation :
      framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget) :
    framework.toInflationaryPatchContext initial region
      |>.EstablishedInflationaryPatchAt
        (framework.inflationaryPatchModel initial region) := by
  let shared := framework.toInflationaryPatchContext initial region
  have applicable :
      shared.PatchExpansionRouteApplicableAt
        (framework.inflationaryPatchModel initial region) :=
    framework
      |>.local_patch_and_solution_rule_make_shared_patch_route_applicable
        initial region chaotic hot thermalization anisotropy inhomogeneity
          expansion localCalculation admissible applies solutionRule
  apply shared.applicable_patch_route_establishes_both_targets applicable
  simpa [inflationaryPatchModel, toInflationaryPatchContext,
    InflationaryPatchContext.selectedCalculation,
    InflationaryPatchContext.calculationModelAt] using distinctTargets

/--
Preprint pp. 8-9 and 16: Guth treats the horizon/homogeneity and flatness
problems as distinct targets, and the local-patch route reaches both directly.
-/
theorem
    local_patch_and_solution_rule_exhibit_nonvacuous_shared_inflationary_patch
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation :
      framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget) :
    (framework.inflationaryPatchModel initial region)
      |>.NonvacuousInflationaryPatchAt := by
  apply
    framework.toInflationaryPatchContext initial region
      |>.established_patch_exhibits_nonvacuous_inflationary_patch
        (framework
          |>.local_patch_and_solution_rule_realize_shared_inflationary_patch
            initial region chaotic hot thermalization anisotropy
              inhomogeneity expansion localCalculation admissible applies
                solutionRule distinctTargets)

/--
The source-local comparison retains the actual local-patch calculation,
slow-nucleation regime, percolation and thermalization steps, and graceful-exit
assessment; neither child framework supplies this same-mechanism argument.
-/
def guthInflationBubbleHandoffDerivationObtains
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (region : T.Region)
    (rate : T.Rate)
    (phase : T.Phase) :
    GuthInflationBubbleHandoffDerivation -> Prop
  | .localPatchSlowNucleationSameMechanismComparison =>
      framework.exponentialExpansion initial ∧
        framework.LocalPatchCalculation initial region ∧
          framework.InflationarySolutionRule ∧
            framework.hugeExpansionBeforeTransitionPlausible initial phase ∧
              framework.slowNucleationRelativeToExpansion rate initial ∧
                framework.randomBubbleFormation initial phase ∧
                  framework.latentHeatInitiallyInBubbleWalls phase ∧
                    framework.thermalizationRequiresManyWallCollisions phase ∧
                      framework.enormousBubbleSizeRange initial phase ∧
                        framework.PercolationRegimeAssessment
                            initial phase rate ∧
                          framework.PercolationCalculation
                              initial phase rate ∧
                            framework.ClusterThermalizationCalculation
                                initial phase ∧
                              framework.GracefulExitAssessment initial phase

/--
Guth's homogeneous-patch success and slow-nucleation graceful-exit failure
refer to the same selected mechanism, model, and initial condition. The
source-specific percolation and thermalization calculations remain explicit.
-/
def selectedSameMechanismInflationBubbleHandoff
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (rate : T.Rate) (phase : T.Phase) :
    InflationaryPatchBubbleObstructionHandoff
      T.Model T.InitialCondition T.Target T.Mechanism T.Region
        T.Rate T.Phase T.Consequence where
  patchCalculation := framework.inflationaryPatchModel initial region
  bubbleCalculation := framework.bubbleTransitionModel initial rate phase
  mechanismRelation := .sameMechanism
  paperLocalExpansionObstructionCalculationAt := fun patch bubble relation =>
    relation = .sameMechanism /\
      patch.region = region /\
        bubble.regime = rate /\
          bubble.phase = phase /\
            framework.exponentialExpansion initial /\
              framework.LocalPatchCalculation initial region /\
                framework.InflationarySolutionRule /\
                  framework.hugeExpansionBeforeTransitionPlausible
                      initial phase /\
                    framework.slowNucleationRelativeToExpansion rate initial /\
                      framework.randomBubbleFormation initial phase /\
                        framework.latentHeatInitiallyInBubbleWalls phase /\
                          framework.thermalizationRequiresManyWallCollisions
                              phase /\
                            framework.enormousBubbleSizeRange initial phase /\
                              framework.PercolationRegimeAssessment
                                  initial phase rate /\
                                framework.PercolationCalculation
                                    initial phase rate /\
                                  framework.ClusterThermalizationCalculation
                                      initial phase /\
                                    framework.GracefulExitAssessment
                                      initial phase

/--
The actual expanded local patch and the actual incomplete bubble transition
compose without promoting patch success to successful graceful exit.
-/
theorem
    local_patch_and_slow_nucleation_realize_composed_inflation_bubble_failure
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (rate : T.Rate) (phase : T.Phase)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation : framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow : framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions : framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment : framework.GracefulExitAssessment initial phase) :
    (framework.selectedSameMechanismInflationBubbleHandoff
      initial region rate phase)
        |>.NonvacuousInflationaryPatchBubbleObstructionAt := by
  apply
    InflationaryPatchBubbleObstructionHandoff.inflationary_patch_handoff_and_bubble_obstruction_realize_composition
      (framework.selectedSameMechanismInflationBubbleHandoff
        initial region rate phase)
  · exact
      framework.local_patch_and_solution_rule_exhibit_nonvacuous_shared_inflationary_patch
        initial region chaotic hot thermalization anisotropy inhomogeneity
          expansion localCalculation admissible applies solutionRule
            distinctTargets
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, expansion, localCalculation, solutionRule,
      hugeExpansion, slow, random, walls, collisions, range, regimeAssessment,
      percolationCalculation, thermalizationCalculation, exitAssessment⟩
  · exact
      framework.slow_nucleation_exhibits_nonvacuous_shared_bubble_completion_obstruction
        initial phase rate firstOrder tunneling expansion hugeExpansion slow
          random walls collisions range regimeAssessment percolationCalculation
            thermalizationCalculation exitAssessment

/--
The original same-mechanism comparison independently retains the successful
subhorizon-patch derivation, slow-nucleation failure derivation, and
paper-local argument that both concern the same false-vacuum mechanism.
-/
theorem
    local_patch_and_slow_nucleation_realize_source_sensitive_composed_inflation_bubble_failure
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (rate : T.Rate) (phase : T.Phase)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation : framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget)
    (firstOrder : framework.firstOrderPhaseTransition phase)
    (tunneling : framework.bubbleNucleationIsTunneling phase)
    (hugeExpansion :
      framework.hugeExpansionBeforeTransitionPlausible initial phase)
    (slow : framework.slowNucleationRelativeToExpansion rate initial)
    (random : framework.randomBubbleFormation initial phase)
    (walls : framework.latentHeatInitiallyInBubbleWalls phase)
    (collisions : framework.thermalizationRequiresManyWallCollisions phase)
    (range : framework.enormousBubbleSizeRange initial phase)
    (regimeAssessment :
      framework.PercolationRegimeAssessment initial phase rate)
    (percolationCalculation :
      framework.PercolationCalculation initial phase rate)
    (thermalizationCalculation :
      framework.ClusterThermalizationCalculation initial phase)
    (exitAssessment : framework.GracefulExitAssessment initial phase) :
    (framework.selectedSameMechanismInflationBubbleHandoff
      initial region rate phase)
        |>.SourceSensitiveInflationaryPatchBubbleObstructionAt
          (framework.toInflationaryPatchContext initial region)
            (framework.toBubbleTransitionCompletionContext
              initial rate phase)
              .localSubhorizonPatchExpansionAndProblemTransfer
                (framework.guthInflationaryPatchDerivationObtains
                  initial region)
                .slowNucleationPercolationAndThermalizationFailure
                  (framework.guthBubbleCompletionDerivationObtains
                    initial phase rate)
                  .localPatchSlowNucleationSameMechanismComparison
                    (framework.guthInflationBubbleHandoffDerivationObtains
                      initial region rate phase) := by
  let handoff :=
    framework.selectedSameMechanismInflationBubbleHandoff
      initial region rate phase
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_patch_bubble_composition
        (framework.toInflationaryPatchContext initial region)
          (framework.toBubbleTransitionCompletionContext
            initial rate phase)
  · exact
      framework
        |>.local_patch_and_slow_nucleation_realize_composed_inflation_bubble_failure
          initial region rate phase chaotic hot thermalization anisotropy
            inhomogeneity expansion localCalculation admissible applies
              solutionRule distinctTargets firstOrder tunneling hugeExpansion
                slow random walls collisions range regimeAssessment
                  percolationCalculation thermalizationCalculation
                    exitAssessment
  · exact
      framework.inflationary_patch_model_retains_paper_selected_data
        initial region
  · exact
      framework.bubble_transition_model_retains_paper_selected_data
        initial rate phase
  · exact
      framework
        |>.local_subhorizon_patch_source_inputs_realize_source_structural_inflationary_patch_explanation
          initial region
            ⟨chaotic, hot, thermalization, anisotropy, inhomogeneity,
              expansion, localCalculation, admissible, applies, solutionRule,
                distinctTargets⟩
  · exact
      framework
        |>.slow_nucleation_source_inputs_realize_source_structural_bubble_completion_obstruction_explanation
          initial phase rate
            ⟨firstOrder, tunneling, expansion, hugeExpansion, slow, random,
              walls, collisions, range, regimeAssessment,
                percolationCalculation, thermalizationCalculation,
                  exitAssessment⟩
  · exact
      ⟨expansion, localCalculation, solutionRule, hugeExpansion, slow,
        random, walls, collisions, range, regimeAssessment,
          percolationCalculation, thermalizationCalculation, exitAssessment⟩

theorem established_local_patch_realizes_every_shared_claim
    (framework : InflationFramework T)
    {initial : T.InitialCondition} {region : T.Region}
    (established :
      framework.toInflationaryPatchContext initial region
        |>.EstablishedInflationaryPatchAt
          (framework.inflationaryPatchModel initial region)) :
    ∀ claim,
      (framework.toInflationaryPatchContext initial region)
        |>.InflationaryPatchClaimHoldsAt
        (framework.inflationaryPatchModel initial region)
        claim :=
  framework.toInflationaryPatchContext initial region
    |>.established_patch_realizes_every_shared_claim established

/-- Preprint p. 16: the expanded local patch realizes only a scoped solution. -/
theorem established_local_patch_realizes_scoped_solution
    (framework : InflationFramework T)
    {initial : T.InitialCondition} {region : T.Region}
    (established :
      framework.toInflationaryPatchContext initial region
        |>.EstablishedInflationaryPatchAt
          (framework.inflationaryPatchModel initial region)) :
    framework.selectedSolutionContext.SolvesAt
      framework.inflationaryMechanism framework.standardModel initial
        framework.InflationTargets := by
  simpa [InflationTargets, InflationaryPatchContext.SelectedTargets] using
    (framework.toInflationaryPatchContext initial region
      |>.established_patch_realizes_scoped_solution established)

/--
Preprint pp. 16 and 21-22: retain target success and graceful-exit failure for
the same selected mechanism without globalizing the local-patch result.
-/
theorem established_patch_and_bubble_obstruction_retain_scoped_solution_failure
    (framework : InflationFramework T)
    {initial : T.InitialCondition} {region : T.Region}
    {phase : T.Phase} {rate : T.Rate}
    (patch :
      framework.toInflationaryPatchContext initial region
        |>.EstablishedInflationaryPatchAt
          (framework.inflationaryPatchModel initial region))
    (obstruction :
      framework.toBubbleTransitionCompletionContext initial rate phase
        |>.EstablishedBubbleCompletionObstructionAt initial rate phase)
    (unacceptable :
      framework.unacceptable framework.standardModel
        framework.incompleteTransitionConsequence) :
    framework.selectedSolutionContext.SolvesAt
        framework.inflationaryMechanism framework.standardModel initial
          framework.InflationTargets ∧
      framework.selectedViabilityContext.FailsViabilityAt
        framework.inflationaryMechanism framework.standardModel initial := by
  have solution :=
    framework.established_local_patch_realizes_scoped_solution patch
  exact
    ⟨solution,
      framework
        |>.established_guth_bubble_obstruction_and_unacceptability_realize_scoped_viability_failure
          obstruction solution.1 solution.2.1 unacceptable⟩

/--
The exact Guth patch model, its selected admissible homogeneous setup, and
its theory/world roles establish grounding without assuming expansion,
coverage, either transfer bridge, or either produced target.
-/
theorem guth_inputs_realize_selected_inflationary_patch_setup
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (homogeneous : framework.locallyHomogeneous region)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget) :
    (framework.toInflationaryPatchContext initial region)
      |>.SelectedInflationaryPatchSetupAt
        (framework.inflationaryPatchModel initial region) :=
  ⟨framework.inflationary_patch_model_retains_paper_selected_data
      initial region,
    admissible, applies, homogeneous,
    by
      simpa [inflationaryPatchModel, toInflationaryPatchContext,
        InflationaryPatchContext.selectedCalculation,
        InflationaryPatchContext.calculationModelAt] using distinctTargets⟩

theorem inflationary_patch_model_inputs_establish_theory_model_grounding
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (homogeneous : framework.locallyHomogeneous region)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget) :
    (framework.toInflationaryPatchContext initial region).TheoryModelGroundingAt
      (framework.toInflationaryPatchInterpretation initial region)
        .localPatchInflationTheory .selectedExpandedPatchCosmology
          (framework.inflationaryPatchModel initial region) := by
  let calculation := framework.inflationaryPatchModel initial region
  have theoryUse :
      framework.toInflationaryPatchInterpretation initial region
        |>.theoryUsesInflationaryPatchModel
          .localPatchInflationTheory calculation :=
    ⟨rfl, rfl⟩
  have represents :
      framework.toInflationaryPatchInterpretation initial region
        |>.inflationaryPatchModelRepresentsWorld
          calculation .selectedExpandedPatchCosmology :=
    ⟨rfl, rfl⟩
  apply
    framework.toInflationaryPatchContext initial region
      |>.theory_model_inputs_establish_grounding
        (framework.toInflationaryPatchInterpretation initial region)
        (framework.guth_inputs_realize_selected_inflationary_patch_setup
          initial region admissible applies homogeneous distinctTargets)
        theoryUse represents
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem local_patch_and_solution_rule_establish_theory_model_grounded_patch
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation :
      framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget) :
    framework.toInflationaryPatchContext initial region
      |>.TheoryModelGroundedInflationaryPatchAt
        (framework.toInflationaryPatchInterpretation initial region)
          .localPatchInflationTheory .selectedExpandedPatchCosmology
            (framework.inflationaryPatchModel initial region) := by
  have established :=
    framework.local_patch_and_solution_rule_realize_shared_inflationary_patch
      initial region chaotic hot thermalization anisotropy inhomogeneity
        expansion localCalculation admissible applies solutionRule
          distinctTargets
  exact
    framework.toInflationaryPatchContext initial region
      |>.established_patch_and_grounding_establish_grounded_patch
        (framework.toInflationaryPatchInterpretation initial region)
        established
          (framework
            |>.inflationary_patch_model_inputs_establish_theory_model_grounding
              initial region admissible applies
                (framework
                  |>.local_subhorizon_patch_can_generate_observed_homogeneity
                    initial region chaotic hot thermalization anisotropy
                      inhomogeneity expansion localCalculation).1
                distinctTargets)

theorem grounded_local_patch_transfers_every_shared_claim
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (region : T.Region)
    (chaotic : framework.chaoticGlobalInitialStateAllowed initial)
    (hot : framework.hotLocalRegion region initial)
    (thermalization : framework.localThermalizationExpected region)
    (anisotropy : framework.anisotropyDampingImported region)
    (inhomogeneity : framework.inhomogeneityDampingExpected region)
    (expansion : framework.exponentialExpansion initial)
    (localCalculation :
      framework.LocalPatchCalculation initial region)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (solutionRule : framework.InflationarySolutionRule)
    (distinctTargets :
      framework.horizonTarget ≠ framework.flatnessTarget)
    (claim : InflationaryPatchClaim) :
    ((framework.toInflationaryPatchContext initial region)
      |>.toTheoryModelContext
        (framework.toInflationaryPatchInterpretation initial region)).theoryEntails
        (inflationaryPatchTheoryAt
          GuthInflationaryTheory.localPatchInflationTheory
          (framework.inflationaryPatchModel initial region))
        claim () ∧
      ((framework.toInflationaryPatchContext initial region)
        |>.toTheoryModelContext
          (framework.toInflationaryPatchInterpretation initial region)).trueIn
          (inflationaryPatchWorldAt
            GuthInflationaryWorld.selectedExpandedPatchCosmology
            (framework.inflationaryPatchModel initial region))
          claim () := by
  have grounded :=
    framework.local_patch_and_solution_rule_establish_theory_model_grounded_patch
      initial region chaotic hot thermalization anisotropy inhomogeneity
        expansion localCalculation admissible applies solutionRule
          distinctTargets
  exact
    framework.toInflationaryPatchContext initial region
      |>.grounded_patch_transfers_all_patch_claims_to_theory_and_world
        grounded claim

theorem unacceptable_graceful_exit_effect_makes_original_scenario_nonviable
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (sideEffect :
      framework.sideEffect framework.inflationaryMechanism
        framework.standardModel initial
          framework.inhomogeneityConsequence)
    (unacceptable :
      framework.unacceptable framework.standardModel
        framework.inhomogeneityConsequence) :
    ¬framework.selectedViabilityContext.Viable
      framework.inflationaryMechanism framework.standardModel := by
  intro viable
  exact
    (viable initial admissible applies
      framework.inhomogeneityConsequence sideEffect) unacceptable

theorem inflation_can_solve_targets_while_original_scenario_is_nonviable
    (framework : InflationFramework T)
    (initial : T.InitialCondition)
    (solutionRule : framework.InflationarySolutionRule)
    (admissible :
      framework.admissibleInitial framework.standardModel initial)
    (applies :
      framework.mechanismApplies framework.inflationaryMechanism
        framework.standardModel initial)
    (sideEffect :
      framework.sideEffect framework.inflationaryMechanism
        framework.standardModel initial
          framework.inhomogeneityConsequence)
    (unacceptable :
      framework.unacceptable framework.standardModel
        framework.inhomogeneityConsequence) :
    framework.selectedSolutionContext.Solves
        framework.inflationaryMechanism framework.standardModel
          framework.InflationTargets ∧
      ¬framework.selectedViabilityContext.Viable
        framework.inflationaryMechanism framework.standardModel :=
  ⟨framework.inflationary_solution_rule_realizes_shared_solution_semantics
      solutionRule,
    framework.unacceptable_graceful_exit_effect_makes_original_scenario_nonviable
      initial admissible applies sideEffect unacceptable⟩

theorem missing_required_trigger_blocks_established_modification
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (requirements :
      framework.ViableModificationEstablishmentRequirements initial phase)
    (triggerMissing :
      ¬framework.requiredLateTriggerEstablished phase) :
    ¬framework.viableModificationEstablished initial := by
  intro established
  exact triggerMissing (requirements established).1

theorem omitted_relevant_particle_production_blocks_established_modification
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (requirements :
      framework.ViableModificationEstablishmentRequirements initial phase)
    (productionOmitted :
      ¬framework.gravitationalParticleProductionIncluded initial)
    (productionMayMatter :
      framework.gravitationalParticleProductionMayMatter initial) :
    ¬framework.viableModificationEstablished initial := by
  intro established
  exact productionOmitted ((requirements established).2 productionMayMatter)

theorem sharp_nucleation_is_only_an_unestablished_modification
    (framework : InflationFramework T)
    (initial : T.InitialCondition) (phase : T.Phase)
    (rate : T.Rate)
    (nonviable :
      ¬framework.selectedViabilityContext.Viable
        framework.inflationaryMechanism framework.standardModel)
    (sharp : framework.sharplyRisingNucleationRate rate phase)
    (candidate : framework.colemanWeinbergCandidate phase)
    (assessment : framework.ModificationAssessment initial phase rate)
    (requirements :
      framework.ViableModificationEstablishmentRequirements initial phase) :
    framework.approximatelyUniformBubbleSize initial phase ∧
      framework.bubblesFillSpace initial phase ∧
      framework.avoidsBubbleInhomogeneity initial ∧
      ¬framework.requiredLateTriggerEstablished phase ∧
      ¬framework.gravitationalParticleProductionIncluded initial ∧
      framework.gravitationalParticleProductionMayMatter initial ∧
      ¬framework.viableModificationEstablished initial := by
  have result := assessment nonviable sharp candidate
  have triggerObstruction :=
    framework.missing_required_trigger_blocks_established_modification
      initial phase requirements result.2.2.2.1
  have particleObstruction :=
    framework.omitted_relevant_particle_production_blocks_established_modification
      initial phase requirements result.2.2.2.2.1 result.2.2.2.2.2
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2,
      (And.intro triggerObstruction particleObstruction).1⟩

namespace Countermodels

theorem negative_pressure_alone_does_not_supply_false_vacuum_equation_of_state :
    ∃ energyDensity pressure : Real,
      0 < energyDensity ∧
        pressure < 0 ∧
          pressure ≠ -energyDensity := by
  exact ⟨1, -2, by norm_num, by norm_num, by norm_num⟩

/--
A named entropy-amplification output does not determine Guth's p. 10
equation (3.4) ratio between reheating and supercooling temperatures.
-/
structure ReducedEntropyScaleFactorModel where
  supercoolingTemperatureValue : Nat
  reheatTemperatureValue : Nat
  entropyDensityAmplificationValue : Nat
  entropyScaleFactorValue : Nat

def hasNamedEntropyDensityAmplification
    (model : ReducedEntropyScaleFactorModel) : Prop :=
  0 < model.supercoolingTemperatureValue ∧
    model.supercoolingTemperatureValue < model.reheatTemperatureValue ∧
      model.entropyDensityAmplificationValue *
          model.supercoolingTemperatureValue ^ 3 =
        model.reheatTemperatureValue ^ 3

def retainsEquationThreeFourRatio
    (model : ReducedEntropyScaleFactorModel) : Prop :=
  model.entropyScaleFactorValue * model.supercoolingTemperatureValue =
    model.reheatTemperatureValue

def wrongEntropyScaleFactorModel : ReducedEntropyScaleFactorModel :=
  { supercoolingTemperatureValue := 1
    reheatTemperatureValue := 2
    entropyDensityAmplificationValue := 8
    entropyScaleFactorValue := 1 }

theorem entropy_amplification_label_does_not_supply_equation_three_four_ratio :
    hasNamedEntropyDensityAmplification wrongEntropyScaleFactorModel ∧
      ¬retainsEquationThreeFourRatio wrongEntropyScaleFactorModel := by
  constructor
  · norm_num [hasNamedEntropyDensityAmplification,
      wrongEntropyScaleFactorModel]
  · intro equality
    change (1 : Nat) * 1 = 2 at equality
    norm_num at equality

structure StandardProblemProfile where
  causallyDisconnectedPrecursorPairs : Nat
  maximumPrecursorTemperatureDifference : Nat
  hubbleFineTuningDecimalPlaces : Nat
  curvatureSuppressionDecimalPlaces : Nat

def StandardProblemProfile.HasHorizonProblem
    (profile : StandardProblemProfile) : Prop :=
  0 < profile.causallyDisconnectedPrecursorPairs ∧
    profile.maximumPrecursorTemperatureDifference = 0

def StandardProblemProfile.HasFlatnessProblem
    (profile : StandardProblemProfile) : Prop :=
  55 ≤ profile.hubbleFineTuningDecimalPlaces ∧
    55 ≤ profile.curvatureSuppressionDecimalPlaces

def horizonOnlyProfile : StandardProblemProfile where
  causallyDisconnectedPrecursorPairs := 1
  maximumPrecursorTemperatureDifference := 0
  hubbleFineTuningDecimalPlaces := 0
  curvatureSuppressionDecimalPlaces := 0

theorem horizon_problem_does_not_imply_flatness_problem :
    horizonOnlyProfile.HasHorizonProblem ∧
      ¬horizonOnlyProfile.HasFlatnessProblem := by
  simp [StandardProblemProfile.HasHorizonProblem,
    StandardProblemProfile.HasFlatnessProblem, horizonOnlyProfile]

structure ReducedDefectProfile where
  higgsWindingMagnitude : Nat
  magneticFluxMagnitude : Nat
  availableUnwindingChannels : Nat

def topologicalHiggsKnot (defect : ReducedDefectProfile) : Prop :=
  0 < defect.higgsWindingMagnitude

def magneticallyCharged (defect : ReducedDefectProfile) : Prop :=
  0 < defect.magneticFluxMagnitude

def topologicallyStable (defect : ReducedDefectProfile) : Prop :=
  defect.availableUnwindingChannels = 0

def isMagneticMonopole (defect : ReducedDefectProfile) : Prop :=
  topologicalHiggsKnot defect ∧
    magneticallyCharged defect ∧
    topologicallyStable defect

def stableNeutralKnot : ReducedDefectProfile where
  higgsWindingMagnitude := 1
  magneticFluxMagnitude := 0
  availableUnwindingChannels := 0

theorem topological_stability_alone_does_not_define_magnetic_monopole :
    topologicalHiggsKnot stableNeutralKnot ∧
      topologicallyStable stableNeutralKnot ∧
      ¬isMagneticMonopole stableNeutralKnot := by
  norm_num [topologicalHiggsKnot, magneticallyCharged,
    topologicallyStable, isMagneticMonopole, stableNeutralKnot]

inductive TestBubble where
  | left
  | right
deriving DecidableEq

def higgsOrientation : TestBubble → Nat
  | .left => 0
  | .right => 1

def bubbleRadius : TestBubble → Nat
  | .left => 1
  | .right => 1

def bubbleSeparation : TestBubble → TestBubble → Nat
  | .left, .left => 0
  | .right, .right => 0
  | .left, .right => 10
  | .right, .left => 10

def inContact (first second : TestBubble) : Prop :=
  bubbleSeparation first second ≤
    bubbleRadius first + bubbleRadius second

def selectedBubbleFamily (bubble : TestBubble) : Prop :=
  0 < bubbleRadius bubble

def hasDistinctUncorrelatedMembers
    (family : TestBubble → Prop) : Prop :=
  ∃ first second,
    family first ∧ family second ∧ first ≠ second ∧
      ¬inContact first second ∧
        higgsOrientation first ≠ higgsOrientation second

def familyCoalescesToFillSpace
    (family : TestBubble → Prop) : Prop :=
  ∀ first second,
    family first → family second → inContact first second

def familyProducesDefect
    (family : TestBubble → Prop) : Prop :=
  familyCoalescesToFillSpace family

theorem uncorrelated_bubble_family_without_collective_coalescence_does_not_produce_defect :
    hasDistinctUncorrelatedMembers selectedBubbleFamily ∧
      ¬familyProducesDefect selectedBubbleFamily := by
  constructor
  · refine ⟨.left, .right,
      by norm_num [selectedBubbleFamily, bubbleRadius],
      by norm_num [selectedBubbleFamily, bubbleRadius], by decide, ?_,
      by decide⟩
    norm_num [inContact, bubbleSeparation, bubbleRadius]
  · intro production
    have contact := production .left .right
      (by norm_num [selectedBubbleFamily, bubbleRadius])
      (by norm_num [selectedBubbleFamily, bubbleRadius])
    norm_num [inContact, bubbleSeparation, bubbleRadius] at contact

def bubbleCount : Nat := 100

def monopoleCount : Nat := 100

def cosmologicallyAllowedMonopoleCount : Nat := 1

def comparableProductionCount : Prop :=
  monopoleCount = bubbleCount

def satisfiesCosmologicalAbundanceBound : Prop :=
  monopoleCount ≤ cosmologicallyAllowedMonopoleCount

theorem bubble_comparable_production_can_violate_cosmological_bound :
    comparableProductionCount ∧
      ¬satisfiesCosmologicalAbundanceBound := by
  constructor
  · rfl
  · intro bound
    have impossible : ¬(100 ≤ 1) := by decide
    exact impossible bound

inductive ExitEpoch where
  | onset
  | afterExpansion
deriving DecidableEq

structure ExitHistory where
  scaleFactor : ExitEpoch → Nat
  convertedVolumeAfterExpansion : Nat
  totalVolumeAfterExpansion : Nat

def ExitHistory.Expanded
    (history : ExitHistory) : Prop :=
  history.scaleFactor .onset <
    history.scaleFactor .afterExpansion

def ExitHistory.TransitionCompleted
    (history : ExitHistory) : Prop :=
  history.convertedVolumeAfterExpansion =
    history.totalVolumeAfterExpansion

def expandingButIncomplete : ExitHistory where
  scaleFactor
    | .onset => 1
    | .afterExpansion => 100
  convertedVolumeAfterExpansion := 1
  totalVolumeAfterExpansion := 100

theorem exponential_expansion_does_not_imply_phase_transition_completion :
    expandingButIncomplete.Expanded ∧
      ¬expandingButIncomplete.TransitionCompleted := by
  simp [ExitHistory.Expanded, ExitHistory.TransitionCompleted,
    expandingButIncomplete]

structure NucleationPercolationRegime where
  rateToExpansionRatio : Nat
  percolationThreshold : Nat

def NucleationPercolationRegime.Slow
    (regime : NucleationPercolationRegime) : Prop :=
  regime.rateToExpansionRatio < 10

def NucleationPercolationRegime.BelowPercolationThreshold
    (regime : NucleationPercolationRegime) : Prop :=
  regime.rateToExpansionRatio < regime.percolationThreshold

def slowButNotSubcritical : NucleationPercolationRegime where
  rateToExpansionRatio := 1
  percolationThreshold := 1

theorem slow_nucleation_does_not_establish_subcritical_percolation :
    slowButNotSubcritical.Slow ∧
      ¬slowButNotSubcritical.BelowPercolationThreshold := by
  simp [NucleationPercolationRegime.Slow,
    NucleationPercolationRegime.BelowPercolationThreshold,
    slowButNotSubcritical]

noncomputable def fragmentedNearCompleteConversion : ConvertedRegionGeometry.ConversionHistory :=
  ConvertedRegionGeometry.separatedGrowingRegions

/--
An actual increasing three-dimensional converted region approaches unit
spatial density while every connected component remains bounded. The entire
converted region is unbounded; that is not the same as percolation.
-/
theorem arbitrarily_large_converted_fraction_does_not_imply_percolation :
    fragmentedNearCompleteConversion.ArbitrarilyLargeConvertedFraction /\
      ¬fragmentedNearCompleteConversion.EverPercolates /\
      ∀ time, 0 < time -> ¬Bornology.IsBounded (fragmentedNearCompleteConversion.convertedAt time) :=
  ConvertedRegionGeometry.arbitrarily_large_spatial_fraction_can_coexist_with_no_percolation

inductive TestTarget where
  | horizon
  | flatness
deriving DecidableEq

inductive TestConsequence where
  | inhomogeneousExit
deriving DecidableEq

inductive TestInflationModel where
  | falseVacuumUniverse
deriving DecidableEq

inductive TestInitialPatch where
  | homogeneousPatch
deriving DecidableEq

inductive TestInflationMechanism where
  | supercoolingExpansion
deriving DecidableEq

def achievedExpansionOrders : TestInitialPatch → Nat
  | .homogeneousPatch => 28

def requiredExpansionOrders : TestInflationModel → Nat
  | .falseVacuumUniverse => 28

def inflatedPatchRadius : TestInitialPatch → Nat
  | .homogeneousPatch => 100

def observedRegionRadius : TestInflationModel → Nat
  | .falseVacuumUniverse => 10

def finalCurvatureDeviationUnits : TestInitialPatch → Nat
  | .homogeneousPatch => 0

def allowedCurvatureDeviationUnits : TestInflationModel → Nat
  | .falseVacuumUniverse => 1

def bubbleDiameterSpread : TestInitialPatch → Nat
  | .homogeneousPatch => 100

def allowedBubbleDiameterSpread : TestInflationModel → Nat
  | .falseVacuumUniverse => 1

def successfulInflationSolution :
    Explanation.MechanismSolutionContext TestInflationModel TestInitialPatch
      TestTarget TestInflationMechanism where
  admissible := fun model initial =>
    0 < inflatedPatchRadius initial ∧
      0 < observedRegionRadius model
  mechanismApplies := fun _ model initial =>
    requiredExpansionOrders model ≤ achievedExpansionOrders initial
  mechanismProduces := fun _ model initial target =>
    match target with
    | .horizon => observedRegionRadius model ≤ inflatedPatchRadius initial
    | .flatness =>
      finalCurvatureDeviationUnits initial ≤
        allowedCurvatureDeviationUnits model

def nonviableInflation :
    Explanation.MechanismViabilityContext TestInflationModel TestInitialPatch
      TestInflationMechanism TestConsequence where
  admissible := fun model initial =>
    0 < inflatedPatchRadius initial ∧
      0 < observedRegionRadius model
  mechanismApplies := fun _ model initial =>
    requiredExpansionOrders model ≤ achievedExpansionOrders initial
  sideEffect := fun _ model initial consequence =>
    consequence = .inhomogeneousExit ∧
      allowedBubbleDiameterSpread model < bubbleDiameterSpread initial
  unacceptable := fun model consequence =>
    consequence = .inhomogeneousExit ∧
      0 < allowedBubbleDiameterSpread model

theorem countermodel_solves_horizon_and_flatness :
    successfulInflationSolution.Solves
      .supercoolingExpansion .falseVacuumUniverse (fun target =>
        target = .horizon ∨ target = .flatness) := by
  intro initial admissible applies target selected
  cases initial; cases target <;>
    norm_num [successfulInflationSolution, inflatedPatchRadius,
      observedRegionRadius, finalCurvatureDeviationUnits,
      allowedCurvatureDeviationUnits]

theorem countermodel_is_not_viable :
    ¬nonviableInflation.Viable
      .supercoolingExpansion .falseVacuumUniverse := by
  intro viable
  have forbidden := viable .homogeneousPatch
    (by norm_num [nonviableInflation, inflatedPatchRadius,
      observedRegionRadius])
    (by norm_num [nonviableInflation, requiredExpansionOrders,
      achievedExpansionOrders])
    .inhomogeneousExit
    (by norm_num [nonviableInflation, allowedBubbleDiameterSpread,
      bubbleDiameterSpread])
  exact forbidden
    (by norm_num [nonviableInflation, allowedBubbleDiameterSpread])

theorem solving_horizon_and_flatness_does_not_imply_viability :
    successfulInflationSolution.Solves
        .supercoolingExpansion .falseVacuumUniverse (fun target =>
          target = .horizon ∨ target = .flatness) ∧
      ¬nonviableInflation.Viable
        .supercoolingExpansion .falseVacuumUniverse :=
  ⟨countermodel_solves_horizon_and_flatness,
    countermodel_is_not_viable⟩

structure HorizonGeometry where
  scaleNormalization : Real
  age : Real
  observedRadius : Real

def HorizonGeometry.HorizonExists
  (geometry : HorizonGeometry) : Prop :=
  0 < geometry.scaleNormalization ∧ 0 < geometry.age ∧
    ∃ coordinate : Real,
      0 < RadiationHorizon.scaleFactor geometry.scaleNormalization geometry.age * |coordinate| ∧
      ¬RadiationHorizon.Reachable geometry.scaleNormalization geometry.age coordinate

def HorizonGeometry.HorizonBeyondObservedScale
  (geometry : HorizonGeometry) : Prop :=
  0 < geometry.observedRadius ∧ ∀ coordinate : Real,
    RadiationHorizon.scaleFactor geometry.scaleNormalization geometry.age * |coordinate| ≤
      geometry.observedRadius →
        RadiationHorizon.Reachable geometry.scaleNormalization geometry.age coordinate

def displacedHorizon : HorizonGeometry where
  scaleNormalization := 1
  age := 50
  observedRadius := 10

theorem resolving_observed_horizon_problem_does_not_remove_horizon :
    displacedHorizon.HorizonExists ∧
      displacedHorizon.HorizonBeyondObservedScale := by
  have comparison :=
    RadiationHorizon.entropy_rescaling_can_cover_the_selected_region_without_removing_the_horizon
      1 50 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num [displacedHorizon], by norm_num [displacedHorizon], comparison.2.1⟩,
    ⟨by norm_num [displacedHorizon], ?_⟩⟩
  simpa only [div_one] using comparison.1

inductive AbundanceEpoch where
  | beforeExpansion
  | afterExpansion
  | afterReheating
deriving DecidableEq

structure AbundanceHistory where
  abundance : AbundanceEpoch → Nat

def AbundanceHistory.DilutedByExpansion
    (history : AbundanceHistory) : Prop :=
  history.abundance .afterExpansion <
    history.abundance .beforeExpansion

def AbundanceHistory.RegeneratedAfterReheating
    (history : AbundanceHistory) : Prop :=
  history.abundance .afterExpansion <
    history.abundance .afterReheating

def dilutedWithoutRegeneration : AbundanceHistory where
  abundance
    | .beforeExpansion => 100
    | .afterExpansion => 1
    | .afterReheating => 1

theorem entropy_dilution_does_not_supply_baryogenesis :
    dilutedWithoutRegeneration.DilutedByExpansion ∧
      ¬dilutedWithoutRegeneration.RegeneratedAfterReheating := by
  simp [AbundanceHistory.DilutedByExpansion,
    AbundanceHistory.RegeneratedAfterReheating,
    dilutedWithoutRegeneration]

structure ModificationEvidence where
  bubbleDiameterSpread : Nat
  convertedVolume : Nat
  totalVolume : Nat
  establishedSupercoolingOrders : Nat
  requiredSupercoolingOrders : Nat
  includedParticleProductionTerms : Nat

def ModificationEvidence.ConditionallyRepairsBubbleExit
    (evidence : ModificationEvidence) : Prop :=
  evidence.bubbleDiameterSpread = 0 ∧
    evidence.convertedVolume = evidence.totalVolume

def ModificationEvidence.RequiredLateTriggerEstablished
    (evidence : ModificationEvidence) : Prop :=
  evidence.requiredSupercoolingOrders ≤
    evidence.establishedSupercoolingOrders

def ModificationEvidence.ParticleProductionIncluded
    (evidence : ModificationEvidence) : Prop :=
  0 < evidence.includedParticleProductionTerms

def ModificationEvidence.ViableModificationEstablished
    (evidence : ModificationEvidence) : Prop :=
  evidence.ConditionallyRepairsBubbleExit ∧
    evidence.RequiredLateTriggerEstablished ∧
    evidence.ParticleProductionIncluded

def uniformBubblesWithUnresolvedObligations : ModificationEvidence where
  bubbleDiameterSpread := 0
  convertedVolume := 100
  totalVolume := 100
  establishedSupercoolingOrders := 0
  requiredSupercoolingOrders := 28
  includedParticleProductionTerms := 0

theorem conditional_bubble_repair_does_not_establish_modified_viability :
    uniformBubblesWithUnresolvedObligations.ConditionallyRepairsBubbleExit ∧
      ¬uniformBubblesWithUnresolvedObligations.RequiredLateTriggerEstablished ∧
      ¬uniformBubblesWithUnresolvedObligations.ParticleProductionIncluded ∧
      ¬uniformBubblesWithUnresolvedObligations.ViableModificationEstablished := by
  simp [ModificationEvidence.ConditionallyRepairsBubbleExit,
    ModificationEvidence.RequiredLateTriggerEstablished,
    ModificationEvidence.ParticleProductionIncluded,
    ModificationEvidence.ViableModificationEstablished,
    uniformBubblesWithUnresolvedObligations]

end Countermodels

end InflationFramework

end PhysicsLogic.Papers.Guth1981
