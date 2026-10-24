import PhysicsLogic.Framework.CongruenceFocusing
import PhysicsLogic.Framework.TrappedSurfaceStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
An independent test of the local optical argument in Penrose 1965, p. 59.
Ingoing null rays normal to a unit sphere in Minkowski space focus at affine
parameter one. They remain actual smooth null geodesics for every real
parameter. The outgoing family expands, so this sphere is not future trapped.
This is a boundary test for the global theorem, not a model of collapse that
satisfies its trapped-surface premise.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.GeodesicFocusing

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Framework

abbrev Point := Fin 4 -> Real
abbrev SpatialDirection := Fin 3 -> Real
abbrev NullFamily := SpatialDirection -> Real -> Point

def minkowskiInner (first second : Point) : Real :=
  first 0 * second 0 - first 1 * second 1 -
    first 2 * second 2 - first 3 * second 3

def UnitDirection (direction : SpatialDirection) : Prop :=
  direction 0 ^ 2 + direction 1 ^ 2 + direction 2 ^ 2 = 1

def FutureNull (velocity : Point) : Prop :=
  0 < velocity 0 ∧ minkowskiInner velocity velocity = 0

def affineLine (initial velocity : Point) (parameter : Real) : Point :=
  initial + parameter • velocity

/-- The flat geodesic equation with actual derivatives, on all affine time. -/
def CompleteFutureNullGeodesic (curve : Real -> Point) : Prop :=
  ∀ parameter,
    HasDerivAt curve (deriv curve parameter) parameter ∧
      HasDerivAt (deriv curve) 0 parameter ∧ FutureNull (deriv curve parameter)

theorem affine_line_has_derivative (initial velocity : Point) (parameter : Real) :
    HasDerivAt (affineLine initial velocity) velocity parameter := by
  change HasDerivAt (fun value => initial + value • velocity) velocity parameter
  simpa only [one_smul] using
    ((hasDerivAt_id parameter).smul_const velocity).const_add initial

theorem affine_line_is_complete_null (initial velocity : Point) (null : FutureNull velocity) :
    CompleteFutureNullGeodesic (affineLine initial velocity) := by
  have derivative : deriv (affineLine initial velocity) = fun _ => velocity :=
    funext (fun parameter => (affine_line_has_derivative initial velocity parameter).deriv)
  intro parameter
  rw [derivative]
  exact ⟨affine_line_has_derivative initial velocity parameter,
    hasDerivAt_const parameter velocity, null⟩

theorem every_flat_future_null_initial_datum_has_a_global_geodesic
    (initial velocity : Point) (null : FutureNull velocity) :
    ∃ curve : Real -> Point,
      curve 0 = initial ∧ HasDerivAt curve velocity 0 ∧ CompleteFutureNullGeodesic curve := by
  refine ⟨affineLine initial velocity, ?_, affine_line_has_derivative _ _ _,
    affine_line_is_complete_null _ _ null⟩
  simp [affineLine]

def spherePoint (direction : SpatialDirection) : Point :=
  ![0, direction 0, direction 1, direction 2]

def radialVelocity (sense : Real) (direction : SpatialDirection) : Point :=
  ![1, sense * direction 0, sense * direction 1, sense * direction 2]

def inwardVelocity (direction : SpatialDirection) : Point := radialVelocity (-1) direction
def outwardVelocity (direction : SpatialDirection) : Point :=
  radialVelocity 1 direction

def radialRay (sense : Real) (direction : SpatialDirection) : Real -> Point :=
  affineLine (spherePoint direction) (radialVelocity sense direction)

def ingoingRay (direction : SpatialDirection) : Real -> Point :=
  radialRay (-1) direction

def outgoingRay (direction : SpatialDirection) : Real -> Point :=
  radialRay 1 direction

theorem inward_velocity_is_future_null (direction : SpatialDirection)
    (unit : UnitDirection direction) : FutureNull (inwardVelocity direction) := by
  constructor
  · norm_num [inwardVelocity, radialVelocity]
  · simp [minkowskiInner, inwardVelocity, radialVelocity]
    unfold UnitDirection at unit
    nlinarith

theorem outward_velocity_is_future_null (direction : SpatialDirection)
    (unit : UnitDirection direction) : FutureNull (outwardVelocity direction) := by
  constructor
  · norm_num [outwardVelocity, radialVelocity]
  · simp [minkowskiInner, outwardVelocity, radialVelocity]
    unfold UnitDirection at unit
    nlinarith

theorem ingoing_rays_are_complete (direction : SpatialDirection) (unit : UnitDirection direction) :
    CompleteFutureNullGeodesic (ingoingRay direction) :=
  affine_line_is_complete_null _ _ (inward_velocity_is_future_null direction unit)

theorem outgoing_rays_are_complete (direction : SpatialDirection) (unit : UnitDirection direction) :
    CompleteFutureNullGeodesic (outgoingRay direction) :=
  affine_line_is_complete_null _ _ (outward_velocity_is_future_null direction unit)

def focalEvent : Point := ![1, 0, 0, 0]

theorem every_ingoing_ray_meets_focal_event (direction : SpatialDirection) :
    ingoingRay direction 1 = focalEvent := by
  ext index
  fin_cases index <;> simp [ingoingRay, radialRay, affineLine, spherePoint, radialVelocity, focalEvent]

def firstMeridian (angle : Real) : SpatialDirection := ![Real.sin angle, 0, Real.cos angle]
def secondMeridian (angle : Real) : SpatialDirection := ![0, Real.sin angle, Real.cos angle]

theorem meridians_are_unit_directions (angle : Real) :
    UnitDirection (firstMeridian angle) ∧ UnitDirection (secondMeridian angle) := by
  simp [UnitDirection, firstMeridian, secondMeridian, Real.sin_sq_add_cos_sq]

def firstJacobi (sense parameter : Real) : Point := ![0, 1 + parameter * sense, 0, 0]
def secondJacobi (sense parameter : Real) : Point := ![0, 0, 1 + parameter * sense, 0]

theorem first_jacobi_is_actual_ray_variation (sense parameter : Real) :
    HasDerivAt (fun angle => radialRay sense (firstMeridian angle) parameter)
      (firstJacobi sense parameter) 0 := by
  apply hasDerivAt_pi.mpr
  intro index
  fin_cases index
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, firstMeridian, firstJacobi] using
      hasDerivAt_const (0 : Real) parameter
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, firstMeridian, firstJacobi] using
      (Real.hasDerivAt_sin 0).add
        (((Real.hasDerivAt_sin 0).const_mul sense).const_mul parameter)
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, firstMeridian, firstJacobi] using
      hasDerivAt_const (0 : Real) (0 : Real)
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, firstMeridian, firstJacobi] using
      (Real.hasDerivAt_cos 0).add
        (((Real.hasDerivAt_cos 0).const_mul sense).const_mul parameter)

theorem second_jacobi_is_actual_ray_variation (sense parameter : Real) :
    HasDerivAt (fun angle => radialRay sense (secondMeridian angle) parameter)
      (secondJacobi sense parameter) 0 := by
  apply hasDerivAt_pi.mpr
  intro index
  fin_cases index
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, secondMeridian, secondJacobi] using
      hasDerivAt_const (0 : Real) parameter
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, secondMeridian, secondJacobi] using
      hasDerivAt_const (0 : Real) (0 : Real)
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, secondMeridian, secondJacobi] using
      (Real.hasDerivAt_sin 0).add
        (((Real.hasDerivAt_sin 0).const_mul sense).const_mul parameter)
  · simpa [radialRay, affineLine, spherePoint, radialVelocity, secondMeridian, secondJacobi] using
      (Real.hasDerivAt_cos 0).add
        (((Real.hasDerivAt_cos 0).const_mul sense).const_mul parameter)

def RadialJacobiGeometryAt (sense parameter : Real) : Prop :=
  HasDerivAt (fun angle => radialRay sense (firstMeridian angle) parameter)
      (firstJacobi sense parameter) 0 ∧
    HasDerivAt (fun angle => radialRay sense (secondMeridian angle) parameter)
        (secondJacobi sense parameter) 0 ∧
      minkowskiInner (radialVelocity sense (firstMeridian 0)) (firstJacobi sense parameter) = 0 ∧
        minkowskiInner (radialVelocity sense (firstMeridian 0)) (secondJacobi sense parameter) = 0

theorem actual_ray_variations_realize_transverse_geometry (sense parameter : Real) :
    RadialJacobiGeometryAt sense parameter := by
  refine ⟨first_jacobi_is_actual_ray_variation sense parameter,
    second_jacobi_is_actual_ray_variation sense parameter, ?_, ?_⟩ <;>
    norm_num [minkowskiInner, radialVelocity, firstMeridian, firstJacobi, secondJacobi,
      Matrix.cons_val_two, Matrix.cons_val_three]

def transverseGramDeterminant (sense parameter : Real) : Real :=
  minkowskiInner (firstJacobi sense parameter) (firstJacobi sense parameter) *
      minkowskiInner (secondJacobi sense parameter) (secondJacobi sense parameter) -
    minkowskiInner (firstJacobi sense parameter) (secondJacobi sense parameter) ^ 2

def transverseAreaDensity (sense parameter : Real) : Real :=
  Real.sqrt (transverseGramDeterminant sense parameter)

def radialScale (sense parameter : Real) : Real := 1 + parameter * sense
def inwardScale : Real -> Real := radialScale (-1)
def outwardScale : Real -> Real := radialScale 1

theorem jacobi_gram_area_is_scale_squared (sense parameter : Real) :
    transverseAreaDensity sense parameter = radialScale sense parameter ^ 2 := by
  have determinant : transverseGramDeterminant sense parameter = (1 + parameter * sense) ^ 4 := by
    simp [transverseGramDeterminant, minkowskiInner, firstJacobi, secondJacobi]
    ring
  rw [transverseAreaDensity, determinant]
  change Real.sqrt ((1 + parameter * sense) ^ 4) = (1 + parameter * sense) ^ 2
  rw [show (1 + parameter * sense) ^ 4 = ((1 + parameter * sense) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

theorem radial_scale_derivative (sense parameter : Real) :
    HasDerivAt (radialScale sense) sense parameter := by
  simpa only [one_mul] using ((hasDerivAt_id parameter).mul_const sense).const_add 1

theorem inward_scale_derivative (parameter : Real) : HasDerivAt inwardScale (-1) parameter :=
  radial_scale_derivative (-1) parameter

theorem actual_root_area_initial_derivative (sense : Real) :
    HasDerivAt (fun parameter => Real.sqrt (transverseAreaDensity sense parameter)) sense 0 := by
  have positive : 0 < radialScale sense 0 := by norm_num [radialScale]
  have derivative := (hasDerivAt_abs_pos positive).comp 0 (radial_scale_derivative sense 0)
  simpa only [jacobi_gram_area_is_scale_squared, Real.sqrt_sq_eq_abs, one_mul] using derivative

theorem root_area_agrees_with_inward_scale_before_caustic
    (parameter : Real) (inside : parameter ∈ Set.Icc (0 : Real) 1) :
    Real.sqrt (transverseAreaDensity (-1) parameter) = inwardScale parameter := by
  rw [jacobi_gram_area_is_scale_squared, Real.sqrt_sq_eq_abs]
  exact abs_of_nonneg (by dsimp [radialScale]; linarith [inside.2])

theorem inward_scale_positive_region_evolution :
    TransverseScale.PositiveRegionEvolutionOn inwardScale 0 1 := by
  refine ⟨by unfold inwardScale radialScale; fun_prop, ?_⟩
  intro parameter _ _
  have derivative : deriv inwardScale = fun _ => (-1 : Real) :=
    funext (fun value => (inward_scale_derivative value).deriv)
  refine ⟨(inward_scale_derivative parameter).differentiableAt, ?_, ?_⟩
  · rw [derivative]
    fun_prop
  · rw [derivative]
    simp

theorem source_focusing_calculus_finds_the_caustic :
    ∃ parameter ∈ Set.Ioc (0 : Real) 1, inwardScale parameter = 0 := by
  simpa using TransverseScale.positive_convergence_gives_finite_zero inwardScale 0 1
    (by norm_num [inwardScale, radialScale]) (by norm_num)
    (by simpa [inwardScale, radialScale] using inward_scale_derivative 0)
    (by simpa using inward_scale_positive_region_evolution)

def initialSphere : Set Point :=
  {point | point 0 = 0 ∧ point 1 ^ 2 + point 2 ^ 2 + point 3 ^ 2 = 1}

def focusingContext :
    CongruenceFocusingContext (Point -> Point -> Real) NullFamily (Set Point)
      (Real -> Real) Real Real (Set Real) where
  selectedDescription := minkowskiInner
  selectedCongruence := ingoingRay
  selectedInitialSection := initialSphere
  selectedTransverseProfile := inwardScale
  selectedDirection := 1
  selectedInitialParameter := 0
  selectedFocusParameter := 1
  selectedRegime := Set.Icc 0 1
  validity := ⟨fun metric interval => metric = minkowskiInner ∧ (0 : Real) ∈ interval⟩
  congruenceInDescriptionAt := fun family metric _ =>
    metric = minkowskiInner ∧ ∀ direction, UnitDirection direction ->
      CompleteFutureNullGeodesic (family direction)
  sectionOfCongruenceAt := fun initialSection family initial _ =>
    ∀ direction, UnitDirection direction -> family direction initial ∈ initialSection
  profileRepresentsTransverseSizeAt := fun scale initialSection family initial interval =>
    initialSection = initialSphere ∧ family = ingoingRay ∧ initial = 0 ∧
      ∀ parameter ∈ interval,
        RadialJacobiGeometryAt (-1) parameter ∧
          Real.sqrt (transverseAreaDensity (-1) parameter) = scale parameter
  profilePositiveAt := fun scale parameter _ => 0 < scale parameter
  initiallyContractingTowardAt := fun scale _ orientation initial _ =>
    orientation = 1 ∧ HasDerivAt scale (deriv scale initial) initial ∧ deriv scale initial < 0
  nonpositiveSecondVariationTowardAt := fun scale _ orientation interval =>
    orientation = 1 ∧ interval = Set.Icc 0 1 ∧ TransverseScale.PositiveRegionEvolutionOn scale 0 1
  finiteParameterSeparationToward := fun initial terminal orientation =>
    orientation = 1 ∧ initial < terminal
  profileVanishesAt := fun scale _ parameter _ => scale parameter = 0
  congruenceFocusesAt := fun family orientation parameter _ =>
    orientation = 1 ∧ ∃ event, ∀ direction, UnitDirection direction -> family direction parameter = event

theorem sphere_focusing_setup : focusingContext.selectedModel.CongruenceSetup := by
  refine ⟨⟨rfl, by change (0 : Real) ∈ Set.Icc 0 1; norm_num⟩,
    ⟨rfl, ingoing_rays_are_complete⟩, ?_, ?_, ?_⟩
  · intro direction unit
    change ingoingRay direction 0 ∈ initialSphere
    simpa [initialSphere, ingoingRay, radialRay, affineLine, spherePoint, UnitDirection] using
      (show (0 : Real) = 0 ∧ UnitDirection direction from ⟨rfl, unit⟩)
  · exact ⟨rfl, rfl, rfl, fun parameter inside =>
      ⟨actual_ray_variations_realize_transverse_geometry (-1) parameter,
        root_area_agrees_with_inward_scale_before_caustic parameter inside⟩⟩
  · norm_num [focusingContext, CongruenceFocusingContext.selectedModel,
      CongruenceFocusingContext.modelAt, inwardScale, radialScale]

theorem sphere_focusing_evolution : focusingContext.selectedModel.FocusingEvolution := by
  have derivative := (inward_scale_derivative 0).deriv
  refine ⟨⟨rfl, (inward_scale_derivative 0).differentiableAt.hasDerivAt, ?_⟩,
    rfl, rfl, inward_scale_positive_region_evolution⟩
  change deriv inwardScale 0 < 0
  rw [derivative]
  norm_num

theorem sphere_focusing_is_nonvacuous :
    focusingContext.selectedModel.NonvacuousFiniteParameterCongruenceFocusingAt := by
  have calculation : focusingContext.selectedModel.FiniteParameterCollapseCalculation := by
    intro _ _
    obtain ⟨parameter, member, zero⟩ := source_focusing_calculus_finds_the_caustic
    have atOne : parameter = 1 := by dsimp [inwardScale, radialScale] at zero; linarith
    subst parameter
    exact ⟨⟨rfl, member.1⟩, zero⟩
  have interpretation : focusingContext.selectedModel.CollapseInterpretation := by
    intro _
    exact ⟨rfl, focalEvent, fun direction _ => every_ingoing_ray_meets_focal_event direction⟩
  exact focusingContext.established_focusing_exhibits_nonvacuous_finite_parameter_congruence_focusing
    (focusingContext.applicable_route_establishes_finite_parameter_focusing
      (focusingContext.setup_evolution_calculation_and_interpretation_make_route_applicable
        rfl sphere_focusing_setup sphere_focusing_evolution calculation interpretation))

def BothFutureFamiliesContractAtInitialSphere : Prop :=
  deriv (fun parameter => Real.sqrt (transverseAreaDensity (-1) parameter)) 0 < 0 ∧
    deriv (fun parameter => Real.sqrt (transverseAreaDensity 1 parameter)) 0 < 0

theorem initial_sphere_is_not_future_trapped : ¬BothFutureFamiliesContractAtInitialSphere := by
  have outward := actual_root_area_initial_derivative 1
  intro trapped
  have positiveDerivative := outward.deriv
  have negativeDerivative := trapped.2
  rw [positiveDerivative] at negativeDerivative
  norm_num at negativeDerivative

def north : SpatialDirection := ![0, 0, 1]
def south : SpatialDirection := ![0, 0, -1]

/-- Substantive focusing with two distinct initial rays and globally defined
null-geodesic continuations. Neither trapping nor incompleteness follows. -/
theorem caustic_does_not_end_null_geodesics :
    focusingContext.selectedModel.NonvacuousFiniteParameterCongruenceFocusingAt ∧
      CompleteFutureNullGeodesic (ingoingRay north) ∧
        CompleteFutureNullGeodesic (ingoingRay south) ∧
          ingoingRay north 0 ≠ ingoingRay south 0 ∧
            ingoingRay north 1 = ingoingRay south 1 ∧
              RadialJacobiGeometryAt 1 0 ∧ ¬BothFutureFamiliesContractAtInitialSphere := by
  refine ⟨sphere_focusing_is_nonvacuous,
    ingoing_rays_are_complete north (by change (0 : Real)^2 + 0^2 + 1^2 = 1; norm_num),
    ingoing_rays_are_complete south (by change (0 : Real)^2 + 0^2 + (-1)^2 = 1; norm_num), ?_, ?_,
    actual_ray_variations_realize_transverse_geometry 1 0,
    initial_sphere_is_not_future_trapped⟩
  · intro equal
    have component := congrArg (fun point : Point => point 3) equal
    simp only [ingoingRay, radialRay, affineLine, zero_smul, add_zero] at component
    change (1 : Real) = -1 at component
    norm_num at component
  · rw [every_ingoing_ray_meets_focal_event, every_ingoing_ray_meets_focal_event]

/-- Local contraction and the correct evolution law do not supply an
extension over the full interval required by the focusing bound. -/
theorem a_short_regular_segment_need_not_contain_a_caustic :
    HasDerivAt inwardScale (-1) 0 ∧
      TransverseScale.PositiveRegionEvolutionOn inwardScale 0 (1 / 2) ∧
        (∀ parameter ∈ Set.Icc (0 : Real) (1 / 2), 0 < inwardScale parameter) ∧
          ¬∃ parameter ∈ Set.Ioc (0 : Real) (1 / 2), inwardScale parameter = 0 := by
  have positive (parameter : Real) (inside : parameter ∈ Set.Icc (0 : Real) (1 / 2)) :
      0 < inwardScale parameter := by
    dsimp [inwardScale, radialScale]
    linarith [inside.2]
  refine ⟨inward_scale_derivative 0, ?_, positive, ?_⟩
  · refine ⟨inward_scale_positive_region_evolution.1.mono ?_, ?_⟩
    · intro parameter inside
      exact ⟨inside.1, le_trans inside.2 (by norm_num)⟩
    · intro parameter inside positiveScale
      exact inward_scale_positive_region_evolution.2 parameter
        ⟨inside.1, lt_of_lt_of_le inside.2 (by norm_num)⟩ positiveScale
  · rintro ⟨parameter, inside, zero⟩
    have strictlyPositive := positive parameter ⟨inside.1.le, inside.2⟩
    linarith

namespace NormalAreaReuse

open NullSurfaceGeometry
open scoped Manifold

/-- Local radial null-frame components over the unit sphere. The area density
is compared below with the independently differentiated Minkowski ray family. -/
def sphereReadout : NullSurfaceReadout where
  Point := RoundPoint
  topology := inferInstance
  charts := inferInstance
  frameAt := fun _ => LinearEquiv.refl Real NormalCoordinate
  futureTimeAt := fun _ => ![1, 1 / 2, 0, 0]
  tangentAt := fun _ index => if index = 0 then ![0, 0, 1, 0] else ![0, 0, 0, 1]
  normalAt := fun _ outward => if outward then ![2, 0, 0, 0] else ![0, 1, 0, 0]
  initialParameter := 0
  areaNearAt := fun _ displacement => (1 + displacement 0 / 2 - displacement 1) ^ 2
  normalFlowAt := fun _ outward parameter =>
    parameter • (if outward then ![2, 0, 0, 0] else ![0, 1, 0, 0])

theorem the_flat_sphere_has_regular_future_normal_geometry :
    sphereReadout.RegularGeometryAt .future := by
  refine ⟨?_, ?_⟩
  · change Nonempty RoundPoint ∧ CompactSpace RoundPoint ∧ T2Space RoundPoint ∧
      IsManifold (𝓡 2) 1 RoundPoint
    refine ⟨?_, inferInstance, inferInstance, inferInstance⟩
    exact (NormedSpace.sphere_nonempty.mpr (show (0 : Real) ≤ 1 by norm_num)).coe_sort
  · dsimp only [NullSurfaceReadout.metricAt, sphereReadout, LinearEquiv.refl_apply]
    intro point
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
    · intro first second nonzero
      have positive : 0 < first ^ 2 + second ^ 2 := by
        by_cases zero : first = 0
        · have secondNonzero : second ≠ 0 := by
            intro secondZero
            exact nonzero (by simp [zero, secondZero])
          simpa [zero] using sq_pos_of_ne_zero secondNonzero
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero zero) (sq_nonneg second)
      norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
      nlinarith
    · norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
    · intro outward
      refine ⟨?_, ?_, ?_⟩
      · cases outward <;> norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
      · cases outward <;> norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
      · intro tangent
        fin_cases tangent <;> cases outward <;>
          norm_num [nullFrameMetric, Matrix.cons_val_two, Matrix.cons_val_three]
    · refine ⟨by norm_num [NullSurfaceReadout.initialAreaAt], by fun_prop, ?_⟩
      intro outward
      refine ⟨by simp, ?_⟩
      simpa using (hasDerivAt_id (0 : Real)).smul_const
        (if outward then (![2, 0, 0, 0] : NormalCoordinate) else ![0, 1, 0, 0])

theorem the_library_recognizes_the_actual_closed_spacelike_sphere :
    sphereReadout.ClosedSpacelikeDomainAt :=
  sphereReadout.regular_normal_geometry_has_a_closed_spacelike_domain .future
    the_flat_sphere_has_regular_future_normal_geometry

theorem the_shared_area_is_the_actual_jacobi_density
    (point : RoundPoint) (outward : Bool) (parameter : Real) :
    sphereReadout.areaAt point outward parameter =
      transverseAreaDensity (if outward then 1 else -1) parameter := by
  rw [jacobi_gram_area_is_scale_squared]
  cases outward <;> simp [NullSurfaceReadout.areaAt, sphereReadout, radialScale] <;> ring

theorem the_library_uses_the_same_actual_normal_in_the_area_derivative
    (point : RoundPoint) (outward : Bool) :
    HasDerivAt (sphereReadout.areaAt point outward)
      ((fderiv Real (sphereReadout.areaNearAt point) 0) (sphereReadout.normalAt point outward)) 0 :=
  sphereReadout.the_area_profile_derivative_uses_its_actual_normal .future
    the_flat_sphere_has_regular_future_normal_geometry point outward

theorem both_shared_convergences_are_computed_from_the_actual_rays
    (point : RoundPoint) (outward : Bool) :
    sphereReadout.convergenceAt point outward = if outward then -1 else 1 := by
  let sense : Real := if outward then 1 else -1
  have curve : sphereReadout.areaAt point outward =
      fun parameter => (1 + parameter * sense) ^ 2 := by
    funext parameter
    rw [the_shared_area_is_the_actual_jacobi_density, jacobi_gram_area_is_scale_squared]
    rfl
  have derivative : HasDerivAt (fun parameter : Real => (1 + parameter * sense) ^ 2) (2 * sense) 0 := by
    convert (((hasDerivAt_id (0 : Real)).mul_const sense).const_add 1).pow 2 using 1
    dsimp
    ring
  change -(deriv (sphereReadout.areaAt point outward) 0 / sphereReadout.initialAreaAt point) / 2 = _
  have initial : sphereReadout.initialAreaAt point = 1 := by
    change ((1 : Real) + 0 / 2 - 0) ^ 2 = 1
    norm_num
  rw [curve, derivative.deriv, initial]
  cases outward <;> norm_num [sense]

theorem actual_focusing_and_closed_geometry_do_not_supply_shared_trapping :
    focusingContext.selectedModel.NonvacuousFiniteParameterCongruenceFocusingAt ∧
      sphereReadout.ClosedSpacelikeDomainAt ∧
        ¬sphereReadout.NonvacuousOrientedTrappingAt .future := by
  refine ⟨sphere_focusing_is_nonvacuous, the_library_recognizes_the_actual_closed_spacelike_sphere, ?_⟩
  intro trapped
  obtain ⟨point⟩ := the_flat_sphere_has_regular_future_normal_geometry.1.1
  have positive := sphereReadout.oriented_trapping_has_positive_convergence .future trapped point true
  rw [both_shared_convergences_are_computed_from_the_actual_rays] at positive
  norm_num at positive

end NormalAreaReuse

end PhysicsLogicConsumer.GeodesicFocusing
