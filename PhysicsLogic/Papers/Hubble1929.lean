import PhysicsLogic.Framework.NebularDistanceVelocityCalibration
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.UncertaintyAssessment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Hubble 1929

This module parses Edwin Hubble's original paper
*A Relation between Distance and Radial Velocity among Extra-Galactic
Nebulae*, PNAS 15 (1929), 168-173.

The formalization keeps the paper's logical stages distinct:

* distance estimates are constructed from resolved-star and luminosity
  criteria whose accuracy is explicitly qualified;
* measured radial velocities and the selected distance sample are fitted both
  object-by-object and in directional-distance groups;
* the two fitted distance coefficients motivate an adopted round value;
* residual, additional-sample, luminosity-distribution, and distant-cluster
  checks support the relation without removing peculiar-motion or distance
  uncertainty;
* the conclusion is a roughly linear first approximation over a restricted
  range, not an exact universal law;
* a de Sitter interpretation is recorded as possible, while detailed
  cosmological consequences remain premature.

The numerical reductions and astronomical measurements remain explicit
proposition-valued inputs. Lean checks their composition and epistemic scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hubble1929

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.UncertaintyAssessment

universe u

structure Hubble1929Types where
  Description : Type u
  NebulaSample : Type u
  DistanceData : Type u
  VelocityData : Type u
  Grouping : Type u
  Relation : Type u
  Coefficient : Type u
  SolarMotion : Type u
  ResidualProfile : Type u
  DistantObject : Type u
  Interpretation : Type u
  Regime : Type u

/-- Typed source token for Hubble's qualified calibration route. -/
inductive HubbleQualifiedCalibrationDerivation where
  | selectedSampleFitValidationAndQualifiedAssessment
deriving DecidableEq, Repr

inductive Hubble1929Theory where
  | empiricalNebularKinematics
deriving DecidableEq, Repr

inductive Hubble1929World where
  | observedExtraGalacticNebulae
deriving DecidableEq, Repr

/-- Distinct sources in the original fit's explicitly nonexhaustive assessment. -/
inductive HubbleCoefficientUncertaintySource where
  | quotedIndividualFit
  | sharedVirgoPeculiarMotion
  | distanceScaleCalibration
deriving DecidableEq, Repr

/-- The Cartesian coefficients in the p. 170 equation are the solar reflex
contribution to a nebula's measured radial velocity, in km/s. -/
structure SolarReflexReadout where
  x : Real
  y : Real
  z : Real

namespace SolarReflexReadout

noncomputable def atDirection (solar : SolarReflexReadout) (rightAscension declination : Real) : Real :=
  solar.x * Real.cos rightAscension * Real.cos declination +
    solar.y * Real.sin rightAscension * Real.cos declination + solar.z * Real.sin declination

theorem the_equatorial_zero_direction_selects_the_x_reflex (solar : SolarReflexReadout) :
    solar.atDirection 0 0 = solar.x := by
  simp [atDirection]

theorem antipodal_directions_have_opposite_solar_reflex
    (solar : SolarReflexReadout) (rightAscension declination : Real) :
    solar.atDirection (rightAscension + Real.pi) (-declination) =
      -solar.atDirection rightAscension declination := by
  simp only [atDirection, Real.cos_add_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg]
  ring

end SolarReflexReadout

/-- Printed apex coordinates are degrees; speed is km/s. These are reported
central values, not an assertion of exact compatibility with Cartesian reports. -/
structure SolarApexReport where
  rightAscensionDegree : Real
  declinationDegree : Real
  speedKilometersPerSecond : Real

def individualSolarReflexReport : SolarReflexReadout := ⟨-65, 226, -195⟩
def groupedSolarReflexReport : SolarReflexReadout := ⟨3, 230, -133⟩
def individualSolarApexReport : SolarApexReport := ⟨286, 40, 306⟩
def groupedSolarApexReport : SolarApexReport := ⟨269, 33, 247⟩
def adoptedSolarApexReport : SolarApexReport := ⟨277, 36, 280⟩

/-- The p. 170 equation and pp. 171-172 corrections use three distinct
velocity contributions. The distance effect is K*r, not an inferred distance. -/
structure RadialVelocityReadout where
  observed : Real
  solarReflex : Real
  distanceEffect : Real

namespace RadialVelocityReadout

def corrected (data : RadialVelocityReadout) : Real := data.observed - data.solarReflex

def peculiar (data : RadialVelocityReadout) : Real := data.corrected - data.distanceEffect

def EquationOfConditionAt (data : RadialVelocityReadout) (residual : Real) : Prop :=
  data.distanceEffect + data.solarReflex + residual = data.observed

theorem the_fitted_residual_is_the_solar_corrected_peculiar_velocity
    (data : RadialVelocityReadout) (residual : Real) (equation : data.EquationOfConditionAt residual) :
    residual = data.peculiar := by
  dsimp [EquationOfConditionAt, peculiar, corrected] at *
  linarith

theorem corrected_velocity_is_distance_effect_plus_residual
    (data : RadialVelocityReadout) (residual : Real) (equation : data.EquationOfConditionAt residual) :
    data.corrected = data.distanceEffect + residual := by
  dsimp [EquationOfConditionAt, corrected] at *
  linarith

/-- An explicit interpretation of relative smallness for a chosen distance.
Hubble supplies no numerical tolerance, nor an individual NGC 404 distance. -/
def RelativeSmallnessAt (data : RadialVelocityReadout) (tolerance : Real) : Prop :=
  0 < data.distanceEffect ∧ 0 ≤ tolerance ∧ tolerance < 1 ∧
    |data.corrected| ≤ tolerance * data.distanceEffect

def ComparablePeculiarMotionAt (data : RadialVelocityReadout) (tolerance : Real) : Prop :=
  data.peculiar < 0 ∧
    (1 - tolerance) * data.distanceEffect ≤ |data.peculiar| ∧
      |data.peculiar| ≤ (1 + tolerance) * data.distanceEffect

theorem relative_smallness_of_corrected_velocity_bounds_the_peculiar_motion
    (data : RadialVelocityReadout) (tolerance : Real)
    (small : data.RelativeSmallnessAt tolerance) : data.ComparablePeculiarMotionAt tolerance := by
  obtain ⟨positive, nonnegative, belowOne, bound⟩ := small
  obtain ⟨lower, upper⟩ := abs_le.mp bound
  have belowDistance : data.corrected < data.distanceEffect := by
    nlinarith
  have negative : data.peculiar < 0 := sub_neg.mpr belowDistance
  refine ⟨negative, ?_, ?_⟩ <;> rw [abs_of_neg negative] <;> dsimp [peculiar] <;> nlinarith

theorem positive_small_corrected_velocity_gives_less_than_the_full_distance_effect
    (data : RadialVelocityReadout) (tolerance : Real)
    (small : data.RelativeSmallnessAt tolerance) (positive : 0 < data.corrected) :
    0 < |data.peculiar| ∧ |data.peculiar| < data.distanceEffect := by
  have negative := (data.relative_smallness_of_corrected_velocity_bounds_the_peculiar_motion
    tolerance small).1
  rw [abs_of_neg negative]
  dsimp [peculiar] at *
  constructor <;> linarith

/-- A consistent change of observer changes both the measured velocity and
its solar reflex contribution by the same projected velocity. -/
def changeObserver (data : RadialVelocityReadout) (offset : Real) : RadialVelocityReadout :=
  { data with observed := data.observed - offset, solarReflex := data.solarReflex - offset }

theorem consistent_observer_change_preserves_corrected_and_peculiar_velocities
    (data : RadialVelocityReadout) (offset : Real) :
    (data.changeObserver offset).corrected = data.corrected ∧
      (data.changeObserver offset).peculiar = data.peculiar := by
  dsimp [changeObserver, corrected, peculiar]
  constructor <;> ring

theorem consistent_observer_change_preserves_relative_smallness
    (data : RadialVelocityReadout) (offset tolerance : Real) :
    (data.changeObserver offset).RelativeSmallnessAt tolerance ↔ data.RelativeSmallnessAt tolerance := by
  unfold RelativeSmallnessAt
  rw [(data.consistent_observer_change_preserves_corrected_and_peculiar_velocities offset).1]
  rfl

end RadialVelocityReadout

/-! The radial fit fixes a velocity-distance product, not the independent
absolute distance calibration. These data and bounds make the dependence
on the distance scale explicit without supplying a fitting algorithm. -/
namespace DistanceScaleCalibration

-- Source: original pp. 168 and 170. The Cepheid zero point fixes the distance
-- scale independently of the numerical radial-velocity fit. No new distance
-- calibration, historical fit, or particular fitting algorithm is claimed.
structure Data (Object : Type u) where
  distance : Object -> Real
  observedVelocity : Object -> Real
  rightAscension : Object -> Real
  declination : Object -> Real
  solar : SolarReflexReadout
  coefficient : Real

noncomputable section

variable {Object : Type u}

def Data.radialReadout (data : Data Object) (object : Object) : RadialVelocityReadout where
  observed := data.observedVelocity object
  solarReflex := data.solar.atDirection (data.rightAscension object) (data.declination object)
  distanceEffect := data.coefficient * data.distance object

def Data.rescaleDistance (data : Data Object) (scale : Real) : Data Object :=
  { data with
    distance := fun object => scale * data.distance object
    coefficient := data.coefficient / scale }

def Data.PhysicalFitOn (data : Data Object) (sample : Set Object) (tolerance : Real) : Prop :=
  sample.Finite ∧ sample.Nonempty ∧ 0 < data.coefficient ∧ 0 < tolerance ∧
    ∀ object ∈ sample, 0 < data.distance object ∧ |(data.radialReadout object).peculiar| ≤ tolerance

def Data.sharedRadialData (data : Data Object) : NebularRadialData Object where
  distance := data.distance
  observedVelocity := data.observedVelocity
  solarReflex object := data.solar.atDirection (data.rightAscension object) (data.declination object)
  coefficient := data.coefficient

theorem the_shared_radial_adapter_retains_the_actual_solar_correction
    (data : Data Object) (object : Object) :
    data.sharedRadialData.correctedVelocity object = (data.radialReadout object).corrected ∧
      data.sharedRadialData.residual object = (data.radialReadout object).peculiar := ⟨rfl, rfl⟩

theorem the_shared_radial_adapter_commutes_with_prescribed_calibration
    (data : Data Object) (scale : Real) :
    (data.rescaleDistance scale).sharedRadialData = data.sharedRadialData.rescaleDistance scale := rfl

theorem the_actual_finite_fit_realizes_shared_radial_scale_comparison
    (data : Data Object) (sample : Finset Object) (tolerance scale : Real)
    (fit : data.PhysicalFitOn (↑sample : Set Object) tolerance) (positive : 0 < scale) :
    data.sharedRadialData.NonvacuousScaleComparisonAt sample scale := by
  have physical : data.sharedRadialData.PositiveFiniteDistances sample := by
    obtain ⟨object, member⟩ := fit.2.1
    exact ⟨⟨object, member⟩, fun object member => (fit.2.2.2.2 object member).1⟩
  exact NebularRadialData.positive_calibration_realizes_nonvacuous_scale_comparison
    data.sharedRadialData sample scale physical positive

theorem rescaling_distance_and_coefficient_preserves_each_radial_readout
    (data : Data Object) (scale : Real) (nonzero : scale ≠ 0) (object : Object) :
    (data.rescaleDistance scale).radialReadout object = data.radialReadout object := by
  have product : data.coefficient / scale * (scale * data.distance object) = data.coefficient * data.distance object := by
    exact NebularRadialData.distance_and_reciprocal_coefficient_preserve_the_radial_product
      data.sharedRadialData scale nonzero object
  simp only [Data.radialReadout, Data.rescaleDistance, product]

theorem rescaling_preserves_the_actual_observer_correction_and_residual
    (data : Data Object) (scale : Real) (nonzero : scale ≠ 0) (object : Object) :
    ((data.rescaleDistance scale).radialReadout object).corrected = (data.radialReadout object).corrected ∧
      ((data.rescaleDistance scale).radialReadout object).peculiar = (data.radialReadout object).peculiar := by
  rw [rescaling_distance_and_coefficient_preserves_each_radial_readout data scale nonzero object]
  exact ⟨rfl, rfl⟩

theorem a_positive_distance_rescaling_preserves_the_finite_physical_fit
    (data : Data Object) (scale : Real) (positive : 0 < scale)
    (sample : Set Object) (tolerance : Real) (fit : data.PhysicalFitOn sample tolerance) :
    (data.rescaleDistance scale).PhysicalFitOn sample tolerance := by
  refine ⟨fit.1, fit.2.1, div_pos fit.2.2.1 positive, fit.2.2.2.1, ?_⟩
  intro object member
  have original := fit.2.2.2.2 object member
  refine ⟨mul_pos positive original.1, ?_⟩
  rw [rescaling_distance_and_coefficient_preserves_each_radial_readout data scale positive.ne' object]
  exact original.2

theorem a_nontrivial_positive_rescaling_changes_the_inferred_coefficient
    (data : Data Object) (scale : Real) (positive : 0 < scale)
    (coefficientPositive : 0 < data.coefficient) (different : scale ≠ 1) :
    (data.rescaleDistance scale).coefficient ≠ data.coefficient := by
  intro same
  have product := (div_eq_iff positive.ne').mp same
  have zero : data.coefficient * (scale - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp zero with impossible | equal
  · exact coefficientPositive.ne' impossible
  · exact different (sub_eq_zero.mp equal)

def Data.weightedResidualLoss (data : Data Object) (sample : Finset Object)
    (weight : Object -> Real) : Real :=
  ∑ object ∈ sample, weight object * (data.radialReadout object).peculiar ^ 2

theorem the_shared_radial_adapter_retains_the_actual_fixed_weight_loss
    (data : Data Object) (sample : Finset Object) (weight : Object -> Real) :
    data.sharedRadialData.fixedWeightLoss sample weight = data.weightedResidualLoss sample weight := rfl

theorem distance_rescaling_preserves_the_actual_weighted_residual_loss
    (data : Data Object) (scale : Real) (nonzero : scale ≠ 0)
    (sample : Finset Object) (weight : Object -> Real) :
    (data.rescaleDistance scale).weightedResidualLoss sample weight = data.weightedResidualLoss sample weight := by
  exact NebularRadialData.reciprocal_distance_calibration_preserves_fixed_weight_loss
    data.sharedRadialData scale nonzero sample weight

/-- This is a degeneracy of the radial fit, not of the independent stellar
distance calibration. The solar solution, sample, and weights stay fixed. -/
theorem a_positive_recalibration_preserves_the_finite_fit_but_changes_its_coefficient
    (data : Data Object) (sample : Finset Object) (tolerance scale : Real)
    (fit : data.PhysicalFitOn (sample : Set Object) tolerance)
    (positive : 0 < scale) (different : scale ≠ 1) :
    (data.rescaleDistance scale).PhysicalFitOn (sample : Set Object) tolerance ∧
      (∀ object, (data.rescaleDistance scale).radialReadout object = data.radialReadout object) ∧
      (∀ weight : Object -> Real,
        (data.rescaleDistance scale).weightedResidualLoss sample weight =
          data.weightedResidualLoss sample weight) ∧
      (data.rescaleDistance scale).coefficient ≠ data.coefficient :=
  ⟨a_positive_distance_rescaling_preserves_the_finite_physical_fit
      data scale positive sample tolerance fit,
    rescaling_distance_and_coefficient_preserves_each_radial_readout data scale positive.ne',
    distance_rescaling_preserves_the_actual_weighted_residual_loss data scale positive.ne' sample,
    a_nontrivial_positive_rescaling_changes_the_inferred_coefficient
      data scale positive fit.2.2.1 different⟩

theorem an_exact_nonzero_distance_anchor_fixes_the_common_scale
    (data : Data Object) (scale : Real) (object : Object) (nonzero : data.distance object ≠ 0)
    (anchor : (data.rescaleDistance scale).distance object = data.distance object) : scale = 1 := by
  change scale * data.distance object = data.distance object at anchor
  have zero : (scale - 1) * data.distance object = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nonzero)

theorem a_controlled_positive_distance_anchor_bounds_the_common_scale
    (data : Data Object) (scale : Real) (object : Object) (positive : 0 < data.distance object)
    (error : Real) (anchor : |(data.rescaleDistance scale).distance object - data.distance object| ≤ error) :
    |scale - 1| ≤ error / data.distance object := by
  change |scale * data.distance object - data.distance object| ≤ error at anchor
  have factor : scale * data.distance object - data.distance object = (scale - 1) * data.distance object := by ring
  rw [factor, abs_mul, abs_of_pos positive] at anchor
  exact (le_div_iff₀ positive).mpr anchor

-- This is a sufficient conditional error budget, not Hubble's quoted
-- probable error or a reconstructed Cepheid calibration measurement.
theorem a_scale_floor_and_distance_anchor_bound_the_calibrated_coefficient
    (data : Data Object) (scale lower : Real) (object : Object) (error : Real)
    (floorPositive : 0 < lower) (floor : lower ≤ scale)
    (coefficientNonnegative : 0 ≤ data.coefficient) (distancePositive : 0 < data.distance object)
    (anchor : |(data.rescaleDistance scale).distance object - data.distance object| ≤ error) :
    |(data.rescaleDistance scale).coefficient - data.coefficient| ≤
      data.coefficient * error / (lower * data.distance object) := by
  have scalePositive : 0 < scale := lt_of_lt_of_le floorPositive floor
  have errorNonnegative : 0 ≤ error := le_trans (abs_nonneg _) anchor
  have controlled := a_controlled_positive_distance_anchor_bounds_the_common_scale data scale object distancePositive error anchor
  have value : data.coefficient / scale - data.coefficient = -(data.coefficient * (scale - 1) / scale) := by
    field_simp
    ring
  change |data.coefficient / scale - data.coefficient| ≤ _
  rw [value, abs_neg, abs_div, abs_mul, abs_of_nonneg coefficientNonnegative, abs_of_pos scalePositive]
  calc
    data.coefficient * |scale - 1| / scale ≤ data.coefficient * (error / data.distance object) / scale :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left controlled coefficientNonnegative) scalePositive.le
    _ ≤ data.coefficient * (error / data.distance object) / lower :=
      div_le_div_of_nonneg_left
        (mul_nonneg coefficientNonnegative (div_nonneg errorNonnegative distancePositive.le)) floorPositive floor
    _ = data.coefficient * error / (lower * data.distance object) := by ring

/-- A distance error smaller than the anchor distance supplies the positive
scale floor. This is a conditional bound, not a quoted probable error. -/
theorem a_subdistance_anchor_error_bounds_the_calibrated_coefficient
    (data : Data Object) (scale : Real) (object : Object) (error : Real)
    (coefficientNonnegative : 0 ≤ data.coefficient)
    (distancePositive : 0 < data.distance object) (resolved : error < data.distance object)
    (anchor : |(data.rescaleDistance scale).distance object - data.distance object| ≤ error) :
    0 < scale ∧
      |(data.rescaleDistance scale).coefficient - data.coefficient| ≤
        data.coefficient * error / (data.distance object - error) := by
  have controlled := a_controlled_positive_distance_anchor_bounds_the_common_scale
    data scale object distancePositive error anchor
  have fractionSmall : error / data.distance object < 1 :=
    (div_lt_one distancePositive).mpr resolved
  have floorPositive : 0 < 1 - error / data.distance object := sub_pos.mpr fractionSmall
  have lower := (abs_le.mp controlled).1
  have floor : 1 - error / data.distance object ≤ scale := by linarith
  refine ⟨lt_of_lt_of_le floorPositive floor, ?_⟩
  have bound := a_scale_floor_and_distance_anchor_bound_the_calibrated_coefficient
    data scale (1 - error / data.distance object) object error floorPositive floor
    coefficientNonnegative distancePositive anchor
  have denominator : (1 - error / data.distance object) * data.distance object =
      data.distance object - error := by
    field_simp
  simpa only [denominator] using bound

/-! The original p. 170 solves for the solar coefficients together with K.
These geometric inference tests use its same equation, but do not reconstruct
the historical sample, its grouping, or an unspecified fitting algorithm. -/

theorem an_antipodal_pair_decodes_the_coefficient_after_its_residuals_are_removed
    (data : Data Object) (first second : Object)
    (rightAscension : data.rightAscension second = data.rightAscension first + Real.pi)
    (declination : data.declination second = -data.declination first)
    (distanceSum : data.distance first + data.distance second ≠ 0) :
    data.coefficient =
      (data.observedVelocity first + data.observedVelocity second -
        ((data.radialReadout first).peculiar + (data.radialReadout second).peculiar)) /
        (data.distance first + data.distance second) := by
  apply (eq_div_iff distanceSum).mpr
  dsimp [Data.radialReadout, RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  rw [rightAscension, declination, SolarReflexReadout.antipodal_directions_have_opposite_solar_reflex]
  ring

theorem an_antipodal_pair_with_bounded_residuals_bounds_the_coefficient
    (data : Data Object) (first second : Object) (errorFirst errorSecond : Real)
    (rightAscension : data.rightAscension second = data.rightAscension first + Real.pi)
    (declination : data.declination second = -data.declination first)
    (distanceSum : 0 < data.distance first + data.distance second)
    (firstResidual : |(data.radialReadout first).peculiar| ≤ errorFirst)
    (secondResidual : |(data.radialReadout second).peculiar| ≤ errorSecond) :
    |data.coefficient -
      (data.observedVelocity first + data.observedVelocity second) /
        (data.distance first + data.distance second)| ≤
      (errorFirst + errorSecond) / (data.distance first + data.distance second) := by
  have decoded := an_antipodal_pair_decodes_the_coefficient_after_its_residuals_are_removed
    data first second rightAscension declination distanceSum.ne'
  have difference : data.coefficient -
      (data.observedVelocity first + data.observedVelocity second) /
        (data.distance first + data.distance second) =
      -((data.radialReadout first).peculiar + (data.radialReadout second).peculiar) /
        (data.distance first + data.distance second) := by
    rw [decoded]
    ring
  rw [difference, abs_div, abs_neg, abs_of_pos distanceSum]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add firstResidual secondResidual)) distanceSum.le

theorem an_antipodal_pair_identifies_the_coefficient_even_when_the_solar_solution_changes
    (data : Data Object) (first second : Object) (solar : SolarReflexReadout) (coefficient : Real)
    (rightAscension : data.rightAscension second = data.rightAscension first + Real.pi)
    (declination : data.declination second = -data.declination first)
    (distanceSum : data.distance first + data.distance second ≠ 0)
    (sameFirst : (({ data with solar := solar, coefficient := coefficient } : Data Object).radialReadout first).peculiar =
      (data.radialReadout first).peculiar)
    (sameSecond : (({ data with solar := solar, coefficient := coefficient } : Data Object).radialReadout second).peculiar =
      (data.radialReadout second).peculiar) : coefficient = data.coefficient := by
  have candidate := an_antipodal_pair_decodes_the_coefficient_after_its_residuals_are_removed
    ({ data with solar := solar, coefficient := coefficient } : Data Object)
    first second rightAscension declination distanceSum
  change coefficient = _ at candidate
  rw [sameFirst, sameSecond] at candidate
  exact candidate.trans
    (an_antipodal_pair_decodes_the_coefficient_after_its_residuals_are_removed
      data first second rightAscension declination distanceSum).symm

theorem a_same_direction_pair_at_distinct_distances_decodes_the_coefficient
    (data : Data Object) (first second : Object)
    (rightAscension : data.rightAscension second = data.rightAscension first)
    (declination : data.declination second = data.declination first)
    (distanceDifference : data.distance first - data.distance second ≠ 0) :
    data.coefficient =
      (data.observedVelocity first - data.observedVelocity second -
        ((data.radialReadout first).peculiar - (data.radialReadout second).peculiar)) /
        (data.distance first - data.distance second) := by
  apply (eq_div_iff distanceDifference).mpr
  dsimp [Data.radialReadout, RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  rw [rightAscension, declination]
  ring

theorem an_exact_distance_scale_does_not_remove_a_joint_solar_coefficient_degeneracy
    (data : Data Object) (sample : Finset Object) (tolerance distance shift : Real)
    (fit : data.PhysicalFitOn (sample : Set Object) tolerance)
    (positiveShift : 0 < shift)
    (distanceFollowsProjection : ∀ object ∈ sample,
      data.distance object = distance * Real.cos (data.rightAscension object) *
        Real.cos (data.declination object)) :
    let alternative : Data Object := { data with
      solar := ⟨data.solar.x - shift * distance, data.solar.y, data.solar.z⟩
      coefficient := data.coefficient + shift }
    alternative.PhysicalFitOn (sample : Set Object) tolerance ∧
    (∀ object ∈ sample, (alternative.radialReadout object).peculiar =
      (data.radialReadout object).peculiar) ∧
    (∀ weight, alternative.weightedResidualLoss sample weight = data.weightedResidualLoss sample weight) ∧
    alternative.distance = data.distance ∧ alternative.coefficient ≠ data.coefficient := by
  let alternative : Data Object := { data with
    solar := ⟨data.solar.x - shift * distance, data.solar.y, data.solar.z⟩
    coefficient := data.coefficient + shift }
  have residuals : ∀ object ∈ sample, (alternative.radialReadout object).peculiar =
      (data.radialReadout object).peculiar := by
    intro object member
    dsimp [alternative, Data.radialReadout, RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
    rw [distanceFollowsProjection object member]
    dsimp [SolarReflexReadout.atDirection]
    ring
  refine ⟨⟨fit.1, fit.2.1, add_pos fit.2.2.1 positiveShift, fit.2.2.2.1, ?_⟩,
    residuals, ?_, rfl, ?_⟩
  · intro object member
    exact ⟨(fit.2.2.2.2 object member).1,
      (residuals object member) ▸ (fit.2.2.2.2 object member).2⟩
  · intro weight
    apply Finset.sum_congr rfl
    intro object member
    rw [residuals object member]
  · change data.coefficient + shift ≠ data.coefficient
    linarith

namespace Countermodels

def control : Data (Fin 2) where
  distance object := if object = 0 then 1 else 2
  observedVelocity object := if object = 0 then 700 else 1050
  rightAscension _ := 0
  declination _ := 0
  solar := ⟨100, 0, 0⟩
  coefficient := 500

theorem the_control_has_two_positive_distances_and_nonzero_fit_residuals :
    control.PhysicalFitOn Set.univ 100 ∧
      (control.radialReadout 0).peculiar = 100 ∧ (control.radialReadout 1).peculiar = -50 := by
  have fit : control.PhysicalFitOn Set.univ 100 := by
    refine ⟨Set.finite_univ, Set.univ_nonempty, by norm_num [control], by norm_num, ?_⟩
    intro object _member
    fin_cases object
    · norm_num [control, Data.radialReadout, SolarReflexReadout.atDirection,
        RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
      exact (by norm_num : |(600 : Real) - 500| ≤ 100)
    · norm_num [control, Data.radialReadout, SolarReflexReadout.atDirection,
        RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
      exact (by norm_num : |(950 : Real) - 1000| ≤ 100)
  refine ⟨fit, ?_, ?_⟩
  · norm_num [control, Data.radialReadout, SolarReflexReadout.atDirection,
      RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
    exact (by norm_num : (600 : Real) - 500 = 100)
  · norm_num [control, Data.radialReadout, SolarReflexReadout.atDirection,
      RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
    exact (by norm_num : (950 : Real) - 1000 = -50)

theorem identical_fitted_velocities_and_residuals_do_not_fix_the_distance_scale_or_coefficient :
    control.PhysicalFitOn Set.univ 100 ∧ (control.rescaleDistance 2).PhysicalFitOn Set.univ 100 ∧
      (∀ object, (control.rescaleDistance 2).radialReadout object = control.radialReadout object) ∧
      (control.rescaleDistance 2).coefficient = 250 ∧
      (control.rescaleDistance 2).coefficient ≠ control.coefficient ∧
      (control.rescaleDistance 2).distance 0 ≠ control.distance 0 := by
  have original := the_control_has_two_positive_distances_and_nonzero_fit_residuals.1
  refine ⟨original, a_positive_distance_rescaling_preserves_the_finite_physical_fit
      control 2 (by norm_num) _ _ original,
    fun object => rescaling_distance_and_coefficient_preserves_each_radial_readout control 2 (by norm_num) object,
    ?_, ?_, ?_⟩
  · norm_num [Data.rescaleDistance, control]
    rfl
  · exact a_nontrivial_positive_rescaling_changes_the_inferred_coefficient control 2
      (by norm_num) (by norm_num [control]) (by norm_num)
  · norm_num [Data.rescaleDistance, control]

set_option backward.isDefEq.respectTransparency false in
theorem distinct_directions_and_exact_distances_can_retain_a_joint_fit_ambiguity :
    let data : Data (Fin 2) := { control with
      distance := fun object => if object = 0 then 1 else 1 / 2
      observedVelocity := fun object => if object = 0 then 700 else 350
      rightAscension := fun object => if object = 0 then 0 else Real.pi / 3 }
    let alternative : Data (Fin 2) := { data with
      solar := ⟨data.solar.x - 100, data.solar.y, data.solar.z⟩
      coefficient := data.coefficient + 100 }
    data.PhysicalFitOn Set.univ 100 ∧ alternative.PhysicalFitOn Set.univ 100 ∧
    (∀ object, (alternative.radialReadout object).peculiar = (data.radialReadout object).peculiar) ∧
    (∀ weight, alternative.weightedResidualLoss Finset.univ weight =
      data.weightedResidualLoss Finset.univ weight) ∧
    alternative.distance = data.distance ∧
    data.distance 0 ≠ data.distance 1 ∧ data.rightAscension 0 ≠ data.rightAscension 1 ∧
    (data.radialReadout 0).peculiar = 100 ∧ (data.radialReadout 1).peculiar = 50 ∧
    data.coefficient = 500 ∧ alternative.coefficient = 600 := by
  let data : Data (Fin 2) := { control with
    distance := fun object => if object = 0 then 1 else 1 / 2
    observedVelocity := fun object => if object = 0 then 700 else 350
    rightAscension := fun object => if object = 0 then 0 else Real.pi / 3 }
  have fit : data.PhysicalFitOn Set.univ 100 := by
    refine ⟨Set.finite_univ, Set.univ_nonempty, by norm_num [data, control], by norm_num, ?_⟩
    intro object _
    fin_cases object <;>
      norm_num [data, control, Data.radialReadout, SolarReflexReadout.atDirection,
        RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected, Real.cos_pi_div_three]
  have projection : ∀ object ∈ (Finset.univ : Finset (Fin 2)),
      data.distance object = 1 * Real.cos (data.rightAscension object) * Real.cos (data.declination object) := by
    intro object _
    fin_cases object <;> norm_num [data, control, Real.cos_pi_div_three]
  have family := an_exact_distance_scale_does_not_remove_a_joint_solar_coefficient_degeneracy
    data Finset.univ 100 1 100 (by simpa using fit) (by norm_num) projection
  simp only [mul_one] at family
  refine ⟨fit, ?_, ?_, family.2.2.1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_univ] using family.1
  · intro object
    exact family.2.1 object (Finset.mem_univ object)
  · norm_num [data]
  · norm_num [data, ne_of_gt Real.pi_pos]
    exact (div_pos Real.pi_pos (by norm_num : (0 : Real) < 3)).ne
  all_goals norm_num [data, control, Data.radialReadout, SolarReflexReadout.atDirection,
    RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected, Real.cos_pi_div_three]

set_option backward.isDefEq.respectTransparency false in
theorem nonzero_residuals_saturate_the_antipodal_coefficient_error_bound :
    let data : Data (Fin 2) := { control with
      rightAscension := fun object => if object = 0 then 0 else Real.pi }
    data.PhysicalFitOn Set.univ 150 ∧
    (data.radialReadout 0).peculiar = 100 ∧ (data.radialReadout 1).peculiar = 150 ∧
    (data.observedVelocity 0 + data.observedVelocity 1) / (data.distance 0 + data.distance 1) = 1750 / 3 ∧
    |data.coefficient - (data.observedVelocity 0 + data.observedVelocity 1) /
      (data.distance 0 + data.distance 1)| = 250 / 3 ∧
    |data.coefficient - (data.observedVelocity 0 + data.observedVelocity 1) /
      (data.distance 0 + data.distance 1)| ≤ (100 + 150) / (data.distance 0 + data.distance 1) := by
  let data : Data (Fin 2) := { control with
    rightAscension := fun object => if object = 0 then 0 else Real.pi }
  have first : (data.radialReadout 0).peculiar = 100 := by
    norm_num [data, control, Data.radialReadout, SolarReflexReadout.atDirection,
      RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  have second : (data.radialReadout 1).peculiar = 150 := by
    norm_num [data, control, Data.radialReadout, SolarReflexReadout.atDirection,
      RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  have fit : data.PhysicalFitOn Set.univ 150 := by
    refine ⟨Set.finite_univ, Set.univ_nonempty, by norm_num [data, control], by norm_num, ?_⟩
    intro object _
    fin_cases object <;>
      norm_num [data, control, Data.radialReadout, SolarReflexReadout.atDirection,
        RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  refine ⟨fit, first, second, ?_, ?_, ?_⟩
  · norm_num [data, control]
  · norm_num [data, control]
  · exact an_antipodal_pair_with_bounded_residuals_bounds_the_coefficient data 0 1 100 150
      (by norm_num [data]) (by norm_num [data, control]) (by norm_num [data, control])
      (by rw [first]; norm_num) (by rw [second]; norm_num)

set_option backward.isDefEq.respectTransparency false in
theorem bounded_antipodal_residuals_do_not_identify_an_exact_coefficient :
    let data : Data (Fin 2) := { control with
      rightAscension := fun object => if object = 0 then 0 else Real.pi }
    let alternative : Data (Fin 2) := { data with
      solar := ⟨350 / 3, 0, 0⟩
      coefficient := 1750 / 3 }
    data.PhysicalFitOn Set.univ 150 ∧ alternative.PhysicalFitOn Set.univ 150 ∧
    |(data.radialReadout 0).peculiar| ≤ 100 ∧ |(data.radialReadout 1).peculiar| ≤ 150 ∧
    (∀ object, (alternative.radialReadout object).peculiar = 0) ∧
    data.coefficient ≠ alternative.coefficient := by
  let data : Data (Fin 2) := { control with
    rightAscension := fun object => if object = 0 then 0 else Real.pi }
  let alternative : Data (Fin 2) := { data with
    solar := ⟨350 / 3, 0, 0⟩
    coefficient := 1750 / 3 }
  have zeroResidual : ∀ object, (alternative.radialReadout object).peculiar = 0 := by
    intro object
    fin_cases object <;>
      norm_num [alternative, data, control, Data.radialReadout, SolarReflexReadout.atDirection,
        RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  have actual := nonzero_residuals_saturate_the_antipodal_coefficient_error_bound
  refine ⟨actual.1, ?_, ?_, ?_, zeroResidual, ?_⟩
  · refine ⟨Set.finite_univ, Set.univ_nonempty, by norm_num [alternative], by norm_num, ?_⟩
    intro object _
    rw [zeroResidual object]
    fin_cases object <;> norm_num [alternative, data, control]
  · rw [actual.2.1]
    norm_num
  · rw [actual.2.2.1]
    norm_num
  · norm_num [alternative, data, control]

end Countermodels

end
end DistanceScaleCalibration

/--
Paper-local physical and observational data. No field stores a proof of a
distance estimate, fitted relation, validation result, or cosmological
interpretation.
-/
structure NebularRelationFramework (T : Hubble1929Types) where
  description : T.Description
  individualSample : T.NebulaSample
  groupedSample : T.NebulaSample
  additionalSample : T.NebulaSample
  velocityDerivedComparisonSample : T.NebulaSample
  virgoSample : T.NebulaSample
  distanceData : T.DistanceData
  velocityData : T.VelocityData
  grouping : T.Grouping
  velocityDistanceRelation : T.Relation
  individualCoefficient : T.Coefficient
  groupedCoefficient : T.Coefficient
  adoptedCoefficient : T.Coefficient
  individualSolarMotion : T.SolarMotion
  groupedSolarMotion : T.SolarMotion
  /-- The adopted correction used for the later velocity-derived checks. -/
  solarMotion : T.SolarMotion
  lowVelocityRelativeTolerance : Real
  individualResidualProfile : T.ResidualProfile
  groupedResidualProfile : T.ResidualProfile
  distantObject : T.DistantObject
  lowVelocityObject : T.DistantObject
  deSitterInterpretation : T.Interpretation
  observationalRegime : T.Regime

  coefficientValueAt : T.Coefficient → Real
  coefficientUncertaintyValueAt : T.Coefficient → Option Real
  residualMeanValueAt : T.ResidualProfile → Real
  distanceMillionParsecValueAt :
    T.DistanceData → T.DistantObject → Real
  radialVelocityKilometersPerSecondValueAt :
    T.VelocityData → T.DistantObject → Real
  rightAscensionRadianValueAt : T.DistantObject → Real
  declinationRadianValueAt : T.DistantObject → Real
  solarMotionXKilometersPerSecondValueAt : T.SolarMotion → Real
  solarMotionYKilometersPerSecondValueAt : T.SolarMotion → Real
  solarMotionZKilometersPerSecondValueAt : T.SolarMotion → Real
  reportedSolarApexAt : T.SolarMotion → SolarApexReport
  fitResidualKilometersPerSecondValueAt :
    T.ResidualProfile → T.DistantObject → Real

  descriptionValidAt : T.Description → T.Regime → Prop
  radialVelocitiesAvailableForCountAt :
    T.VelocityData → Nat → T.Regime → Prop
  sampleHasCountAt : T.NebulaSample → Nat → T.Regime → Prop
  sampleSelectedForReliableDistancesAt :
    T.NebulaSample → T.Regime → Prop
  cepheidZeroPointSetsDistanceScaleAt :
    T.DistanceData → T.Regime → Prop
  resolvedStarDistanceCriteriaAppliedAt :
    T.DistanceData → T.NebulaSample → T.Regime → Prop
  brightestStarCriterionRoughAndCautiousAt :
    T.DistanceData → T.NebulaSample → T.Regime → Prop
  clusterMeanLuminosityEstimatesMeanDistanceAt :
    T.DistanceData → T.NebulaSample → T.Regime → Prop
  individualDistancesAssignedAt :
    T.DistanceData → T.NebulaSample → T.Regime → Prop
  radialVelocitiesAssignedAt :
    T.VelocityData → T.NebulaSample → T.Regime → Prop
  distanceEstimatesHaveConsiderableProbableErrorsAt :
    T.DistanceData → T.NebulaSample → T.Regime → Prop

  dataIndicateLinearCorrelationAt :
    T.Relation → T.DistanceData → T.VelocityData →
      T.NebulaSample → T.Regime → Prop
  solarMotionEquationIncludesDistanceTermAt :
    T.SolarMotion → T.Relation → T.Regime → Prop
  proportionalVelocityDistanceModelSelectedAt :
    T.Relation → T.DistanceData → T.VelocityData →
      T.NebulaSample → T.Regime → Prop
  groupedDataConstructedAt :
    T.Grouping → T.NebulaSample → T.NebulaSample → T.Regime → Prop
  individualSolutionCalculatedAt :
    T.Coefficient → T.SolarMotion → T.Relation →
      T.NebulaSample → T.Regime → Prop
  groupedSolutionCalculatedAt :
    T.Coefficient → T.SolarMotion → T.Relation → T.Grouping →
      T.NebulaSample → T.Regime → Prop
  coefficientCalibratedAt :
    T.Coefficient → T.Relation → T.DistanceData → T.VelocityData →
      T.NebulaSample → T.Regime → Prop

  residualsCalculatedAt :
    T.ResidualProfile → T.Relation → T.NebulaSample → T.Regime → Prop
  residualsRepresentPeculiarMotionsAt :
    T.ResidualProfile → T.NebulaSample → T.Regime → Prop
  virgoClusterObjectsAt :
    T.NebulaSample → T.Regime → Prop
  virgoSharedMotionInfluencesFitAt :
    T.ResidualProfile → T.NebulaSample → T.Relation → T.Regime → Prop
  moreDistantDataNeededToReducePeculiarMotionAt :
    T.NebulaSample → T.Regime → Prop
  additionalSampleMeanCheckAt :
    T.NebulaSample → T.Coefficient → T.Relation → T.Regime → Prop
  objectBelongsToSampleAt :
    T.DistantObject → T.NebulaSample → T.Regime → Prop
  objectExcludedFromVelocityDerivedComparisonAt :
    T.DistantObject → T.NebulaSample → T.Regime → Prop
  distanceAssignmentKeepsPeculiarMotionAndMagnitudeInRangeAt :
    T.DistantObject → T.Relation → T.Regime → Prop
  objectNeedNotBeRelationExceptionAt :
    T.DistantObject → T.Relation → T.Regime → Prop
  independentMagnitudeDistributionAgreementAt :
    T.NebulaSample → T.NebulaSample → T.Regime → Prop
  distantObjectConsistentWithRelationAt :
    T.DistantObject → T.Relation → T.Coefficient → T.Regime → Prop
  independentChecksSupportRelationAt :
    T.Relation → T.Coefficient → T.Regime → Prop

  roughlyLinearRelationEstablishedAt :
    T.Relation → T.Coefficient → T.NebulaSample → T.Regime → Prop
  relationDominatesVelocityDistributionAt :
    T.Relation → T.NebulaSample → T.Regime → Prop
  observationalUncertaintyQualifiedAt :
    T.DistanceData → T.VelocityData → T.NebulaSample → T.Regime → Prop
  restrictedDistanceRangeAt :
    T.Relation → T.NebulaSample → T.Regime → Prop
  exactUniversalRelationEstablishedAt :
    T.Relation → T.NebulaSample → T.Regime → Prop
  futureDataMayModifySignificanceAt :
    T.Relation → T.Regime → Prop
  detailedConsequencesPrematureAt :
    T.Relation → T.Regime → Prop

  deSitterEffectPossibleAt :
    T.Interpretation → T.Relation → T.Regime → Prop
  deSitterEffectEstablishedAt :
    T.Interpretation → T.Relation → T.Regime → Prop
  deSitterInterpretationUsesTwoRedshiftSourcesAt :
    T.Interpretation → T.Regime → Prop

  theoryUsesSelectedCalibrationModelAt :
    Hubble1929Theory →
      NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Coefficient T.Regime →
      Prop
  selectedCalibrationModelRepresentsWorldAt :
    NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Coefficient T.Regime →
      Hubble1929World → Prop
  theoryAcceptsSharedClaimAt :
    Hubble1929Theory →
      NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Coefficient T.Regime →
      NebularDistanceVelocityCalibrationClaim → Prop
  worldRealizesSharedClaimAt :
    Hubble1929World →
      NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Coefficient T.Regime →
      NebularDistanceVelocityCalibrationClaim → Prop

namespace NebularRelationFramework

variable {T : Hubble1929Types}

/-- Sample inclusion is actual object-by-object membership implication, not
an uninterpreted label attached to the two selected samples. -/
def sampleIsSubsetOfAt
    (framework : NebularRelationFramework T)
    (selected parent : T.NebulaSample) (regime : T.Regime) : Prop :=
  ∀ object,
    framework.objectBelongsToSampleAt object selected regime →
      framework.objectBelongsToSampleAt object parent regime

/-- Original p. 169 assigns the inhabited four-object Virgo sample the
common distance of two million parsecs and identifies every member as at
least as distant as every object in the selected 24-nebula parent sample. -/
def sampleMostDistantWithinAt
    (framework : NebularRelationFramework T)
    (selected parent : T.NebulaSample) (regime : T.Regime) : Prop :=
  selected = framework.virgoSample ∧
    parent = framework.individualSample ∧
      regime = framework.observationalRegime ∧
        (∃ object, framework.objectBelongsToSampleAt object selected regime) ∧
          ∀ object,
            framework.objectBelongsToSampleAt object selected regime →
              framework.distanceMillionParsecValueAt
                  framework.distanceData object = 2 ∧
                ∀ comparison,
                  framework.objectBelongsToSampleAt comparison parent regime →
                    framework.distanceMillionParsecValueAt
                        framework.distanceData comparison ≤
                      framework.distanceMillionParsecValueAt
                        framework.distanceData object

/-- The actual angular contraction in the p. 170 equation. The three fits
select their own Cartesian solar reflex coefficients. -/
def solarReflexReadoutAt (framework : NebularRelationFramework T) (solar : T.SolarMotion) :
    SolarReflexReadout :=
  ⟨framework.solarMotionXKilometersPerSecondValueAt solar,
    framework.solarMotionYKilometersPerSecondValueAt solar,
    framework.solarMotionZKilometersPerSecondValueAt solar⟩

noncomputable def solarReflexContributionAt (framework : NebularRelationFramework T)
    (solar : T.SolarMotion) (object : T.DistantObject) : Real :=
  (framework.solarReflexReadoutAt solar).atDirection
    (framework.rightAscensionRadianValueAt object) (framework.declinationRadianValueAt object)

noncomputable def radialVelocityReadoutAt (framework : NebularRelationFramework T)
    (object : T.DistantObject) (coefficient : T.Coefficient) (solar : T.SolarMotion) :
    RadialVelocityReadout where
  observed := framework.radialVelocityKilometersPerSecondValueAt framework.velocityData object
  solarReflex := framework.solarReflexContributionAt solar object
  distanceEffect := framework.coefficientValueAt coefficient *
    framework.distanceMillionParsecValueAt framework.distanceData object

noncomputable def distanceCalibrationDataAt (framework : NebularRelationFramework T)
    (coefficient : T.Coefficient) (solar : T.SolarMotion) : DistanceScaleCalibration.Data T.DistantObject where
  distance := framework.distanceMillionParsecValueAt framework.distanceData
  observedVelocity := framework.radialVelocityKilometersPerSecondValueAt framework.velocityData
  rightAscension := framework.rightAscensionRadianValueAt
  declination := framework.declinationRadianValueAt
  solar := framework.solarReflexReadoutAt solar
  coefficient := framework.coefficientValueAt coefficient

theorem distance_calibration_uses_the_selected_radial_data
    (framework : NebularRelationFramework T) (coefficient : T.Coefficient)
    (solar : T.SolarMotion) (object : T.DistantObject) :
    (framework.distanceCalibrationDataAt coefficient solar).radialReadout object =
      framework.radialVelocityReadoutAt object coefficient solar := rfl

/-- This degeneracy belongs to the radial fit alone. It does not say that
every rescaling respects independently supplied Cepheid distance calibration. -/
noncomputable def RadialFitCalibrationDegeneracyAt (framework : NebularRelationFramework T)
    (coefficient : T.Coefficient) (solar : T.SolarMotion) : Prop :=
  0 < framework.coefficientValueAt coefficient ∧
    ∀ scale : Real, 0 < scale →
      (∀ object, ((framework.distanceCalibrationDataAt coefficient solar).rescaleDistance scale).radialReadout object =
        framework.radialVelocityReadoutAt object coefficient solar) ∧
      (scale ≠ 1 → ((framework.distanceCalibrationDataAt coefficient solar).rescaleDistance scale).coefficient ≠
        framework.coefficientValueAt coefficient)

noncomputable def SelectedRadialFitCalibrationDegeneracyAt (framework : NebularRelationFramework T) : Prop :=
  framework.RadialFitCalibrationDegeneracyAt framework.individualCoefficient framework.individualSolarMotion ∧
    framework.RadialFitCalibrationDegeneracyAt framework.groupedCoefficient framework.groupedSolarMotion ∧
    framework.RadialFitCalibrationDegeneracyAt framework.adoptedCoefficient framework.solarMotion

theorem positive_fitted_coefficient_retains_radial_fit_scale_degeneracy
    (framework : NebularRelationFramework T) (coefficient : T.Coefficient) (solar : T.SolarMotion)
    (positive : 0 < framework.coefficientValueAt coefficient) :
    framework.RadialFitCalibrationDegeneracyAt coefficient solar := by
  refine ⟨positive, ?_⟩
  intro scale scalePositive
  refine ⟨?_, ?_⟩
  · intro object
    exact (DistanceScaleCalibration.rescaling_distance_and_coefficient_preserves_each_radial_readout
      (framework.distanceCalibrationDataAt coefficient solar) scale scalePositive.ne' object).trans
      (framework.distance_calibration_uses_the_selected_radial_data coefficient solar object)
  · intro different
    exact DistanceScaleCalibration.a_nontrivial_positive_rescaling_changes_the_inferred_coefficient
      (framework.distanceCalibrationDataAt coefficient solar) scale scalePositive positive different

theorem an_independent_distance_anchor_removes_this_scale_freedom
    (framework : NebularRelationFramework T) (coefficient : T.Coefficient) (solar : T.SolarMotion)
    (scale : Real) (object : T.DistantObject)
    (nonzero : framework.distanceMillionParsecValueAt framework.distanceData object ≠ 0)
    (anchor : ((framework.distanceCalibrationDataAt coefficient solar).rescaleDistance scale).distance object =
      framework.distanceMillionParsecValueAt framework.distanceData object) : scale = 1 :=
  DistanceScaleCalibration.an_exact_nonzero_distance_anchor_fixes_the_common_scale
    (framework.distanceCalibrationDataAt coefficient solar) scale object nonzero anchor

noncomputable def adoptedVelocityReadoutAt (framework : NebularRelationFramework T) (object : T.DistantObject) :
    RadialVelocityReadout :=
  framework.radialVelocityReadoutAt object framework.adoptedCoefficient framework.solarMotion

def IndividualSolarSolutionReportedAt (framework : NebularRelationFramework T) : Prop :=
  framework.solarReflexReadoutAt framework.individualSolarMotion = individualSolarReflexReport ∧
    framework.reportedSolarApexAt framework.individualSolarMotion = individualSolarApexReport

def GroupedSolarSolutionReportedAt (framework : NebularRelationFramework T) : Prop :=
  framework.solarReflexReadoutAt framework.groupedSolarMotion = groupedSolarReflexReport ∧
    framework.reportedSolarApexAt framework.groupedSolarMotion = groupedSolarApexReport

def AdoptedSolarSolutionReportedAt (framework : NebularRelationFramework T) : Prop :=
  framework.reportedSolarApexAt framework.solarMotion = adoptedSolarApexReport

def SelectedSolarSolutionReportsAt (framework : NebularRelationFramework T) : Prop :=
  framework.IndividualSolarSolutionReportedAt ∧ framework.GroupedSolarSolutionReportedAt ∧
    framework.AdoptedSolarSolutionReportedAt

theorem the_three_reported_solar_solutions_require_distinct_selections
    (framework : NebularRelationFramework T) (reports : framework.SelectedSolarSolutionReportsAt) :
    framework.individualSolarMotion ≠ framework.groupedSolarMotion ∧
      framework.individualSolarMotion ≠ framework.solarMotion ∧
        framework.groupedSolarMotion ≠ framework.solarMotion := by
  obtain ⟨⟨_, individual⟩, ⟨_, grouped⟩, adopted⟩ := reports
  refine ⟨?_, ?_, ?_⟩ <;> intro same
  · rw [same, grouped] at individual
    have speed := congrArg SolarApexReport.speedKilometersPerSecond individual
    norm_num [groupedSolarApexReport, individualSolarApexReport] at speed
  · rw [same, adopted] at individual
    have speed := congrArg SolarApexReport.speedKilometersPerSecond individual
    norm_num [adoptedSolarApexReport, individualSolarApexReport] at speed
  · rw [same, adopted] at grouped
    have speed := congrArg SolarApexReport.speedKilometersPerSecond grouped
    norm_num [adoptedSolarApexReport, groupedSolarApexReport] at speed

/-- Hubble's selected positive distance effect is the adopted velocity per
million parsecs multiplied by the object's assigned distance. -/
def selectedDistanceEffectKilometersPerSecondValueAt
    (framework : NebularRelationFramework T)
    (object : T.DistantObject) : Real :=
  framework.coefficientValueAt framework.adoptedCoefficient *
    framework.distanceMillionParsecValueAt framework.distanceData object

/-- Table 2 gives NGC 404 v=-25 and v_s=-65 km/s. A relative-smallness
interpretation must concern v-v_s and an independently assigned distance.
The tolerance is an explicit formal parameter, not a number supplied by Hubble. -/
def correctedVelocitySmallComparedWithDistanceEffectAt
    (framework : NebularRelationFramework T)
    (object : T.DistantObject) (relation : T.Relation)
    (regime : T.Regime) : Prop :=
  object = framework.lowVelocityObject ∧
    relation = framework.velocityDistanceRelation ∧
      regime = framework.observationalRegime ∧
        framework.radialVelocityKilometersPerSecondValueAt
            framework.velocityData object = -25 ∧
          framework.solarReflexContributionAt framework.solarMotion object = -65 ∧
            (framework.adoptedVelocityReadoutAt object).RelativeSmallnessAt
              framework.lowVelocityRelativeTolerance

/-- The peculiar residual is compared with K*r only after solar correction.
Its two-sided bound retains the explicitly supplied relative tolerance. -/
def peculiarMotionComparableWithDistanceEffectAt
    (framework : NebularRelationFramework T)
    (object : T.DistantObject) (relation : T.Relation)
    (regime : T.Regime) : Prop :=
  object = framework.lowVelocityObject ∧
    relation = framework.velocityDistanceRelation ∧
      regime = framework.observationalRegime ∧
        (framework.adoptedVelocityReadoutAt object).ComparablePeculiarMotionAt
          framework.lowVelocityRelativeTolerance

theorem corrected_ngc_404_velocity_bounds_the_relative_peculiar_motion
    (framework : NebularRelationFramework T)
    (observed : framework.correctedVelocitySmallComparedWithDistanceEffectAt
      framework.lowVelocityObject framework.velocityDistanceRelation
        framework.observationalRegime) :
    framework.peculiarMotionComparableWithDistanceEffectAt
      framework.lowVelocityObject framework.velocityDistanceRelation
        framework.observationalRegime := by
  exact ⟨rfl, rfl, rfl,
    (framework.adoptedVelocityReadoutAt framework.lowVelocityObject)
      |>.relative_smallness_of_corrected_velocity_bounds_the_peculiar_motion
        framework.lowVelocityRelativeTolerance observed.2.2.2.2.2⟩

/--
Hubble p. 170 reports a fitted distance coefficient by its central value and,
when present, its quoted uncertainty. The values are in the paper's declared
km/s per million parsecs.
-/
def coefficientReportedAsAt
    (framework : NebularRelationFramework T)
    (coefficient : T.Coefficient) (centralValue : Int)
    (uncertainty : Option Nat) (_regime : T.Regime) : Prop :=
  framework.coefficientValueAt coefficient = (centralValue : Real) ∧
    framework.coefficientUncertaintyValueAt coefficient =
      uncertainty.map (fun value => (value : Real))

/-- Hubble p. 171 reports residual means in km/s. -/
def residualMeanReportedAsAt
    (framework : NebularRelationFramework T)
    (profile : T.ResidualProfile) (meanValue : Nat)
    (_regime : T.Regime) : Prop :=
  framework.residualMeanValueAt profile = (meanValue : Real)

theorem reported_fit_coefficients_retain_values_and_uncertainties
    (framework : NebularRelationFramework T)
    (individual :
      framework.coefficientReportedAsAt
        framework.individualCoefficient 465 (some 50)
          framework.observationalRegime)
    (grouped :
      framework.coefficientReportedAsAt
        framework.groupedCoefficient 513 (some 60)
          framework.observationalRegime)
    (adopted :
      framework.coefficientReportedAsAt
        framework.adoptedCoefficient 500 none
          framework.observationalRegime) :
    framework.coefficientValueAt framework.individualCoefficient =
        (465 : Real) ∧
      framework.coefficientUncertaintyValueAt framework.individualCoefficient =
        some (50 : Real) ∧
      framework.coefficientValueAt framework.groupedCoefficient =
        (513 : Real) ∧
      framework.coefficientUncertaintyValueAt framework.groupedCoefficient =
        some (60 : Real) ∧
      framework.coefficientValueAt framework.adoptedCoefficient =
        (500 : Real) ∧
      framework.coefficientUncertaintyValueAt framework.adoptedCoefficient =
        none := by
  exact
    ⟨individual.1, individual.2, grouped.1, grouped.2,
      adopted.1, adopted.2⟩

/-- "Intermediate" is the actual ordering of the three reported coefficients. -/
def adoptedCoefficientIntermediateBetweenSolutionsAt
    (framework : NebularRelationFramework T)
    (adopted individual grouped : T.Coefficient)
    (_regime : T.Regime) : Prop :=
  framework.coefficientValueAt individual <
      framework.coefficientValueAt adopted ∧
    framework.coefficientValueAt adopted <
      framework.coefficientValueAt grouped

/-- A quoted probable-error band does not assert statistical coverage. -/
def QuotedProbableErrorBandAt
    (framework : NebularRelationFramework T)
    (coefficient : T.Coefficient) (candidate : Real) : Prop :=
  ∃ width : Real,
    framework.coefficientUncertaintyValueAt coefficient = some width ∧
      0 < width ∧
        framework.coefficientValueAt coefficient - width ≤ candidate ∧
          candidate ≤ framework.coefficientValueAt coefficient + width

/--
The reported individual and grouped fits have overlapping, non-singleton
quoted bands. The fits use substantially the same observations, so this
arithmetic compatibility does not assert statistical independence.
-/
def ReportedFitBandCompatibility
    (framework : NebularRelationFramework T) : Prop :=
  framework.coefficientValueAt framework.individualCoefficient <
      framework.coefficientValueAt framework.groupedCoefficient ∧
    framework.QuotedProbableErrorBandAt framework.individualCoefficient
        (framework.coefficientValueAt framework.groupedCoefficient) ∧
      framework.QuotedProbableErrorBandAt framework.groupedCoefficient
          (framework.coefficientValueAt framework.individualCoefficient) ∧
        ∃ first second : Real,
          first ≠ second ∧
            framework.QuotedProbableErrorBandAt
                framework.individualCoefficient first ∧
              framework.QuotedProbableErrorBandAt
                  framework.groupedCoefficient first ∧
                framework.QuotedProbableErrorBandAt
                    framework.individualCoefficient second ∧
                  framework.QuotedProbableErrorBandAt
                    framework.groupedCoefficient second

/-- The separately adopted rounded coefficient is physically intermediate. -/
def AdoptedCoefficientPhysicalAgreement
    (framework : NebularRelationFramework T) : Prop :=
  framework.adoptedCoefficientIntermediateBetweenSolutionsAt
      framework.adoptedCoefficient framework.individualCoefficient
        framework.groupedCoefficient framework.observationalRegime ∧
    framework.QuotedProbableErrorBandAt framework.individualCoefficient
        (framework.coefficientValueAt framework.adoptedCoefficient) ∧
      framework.QuotedProbableErrorBandAt framework.groupedCoefficient
          (framework.coefficientValueAt framework.adoptedCoefficient) ∧
        framework.coefficientUncertaintyValueAt
          framework.adoptedCoefficient = none

theorem reported_fit_coefficients_derive_overlapping_probable_error_bands
    (framework : NebularRelationFramework T)
    (individual :
      framework.coefficientReportedAsAt
        framework.individualCoefficient 465 (some 50)
          framework.observationalRegime)
    (grouped :
      framework.coefficientReportedAsAt
        framework.groupedCoefficient 513 (some 60)
          framework.observationalRegime) :
    framework.ReportedFitBandCompatibility := by
  change framework.coefficientValueAt framework.individualCoefficient =
      (465 : Real) ∧
    framework.coefficientUncertaintyValueAt framework.individualCoefficient =
      some (50 : Real) at individual
  change framework.coefficientValueAt framework.groupedCoefficient =
      (513 : Real) ∧
    framework.coefficientUncertaintyValueAt framework.groupedCoefficient =
      some (60 : Real) at grouped
  refine ⟨?_, ?_, ?_, 475, 500, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [individual.1, grouped.1]
  · norm_num [QuotedProbableErrorBandAt, individual.1, individual.2,
      grouped.1]
  · norm_num [QuotedProbableErrorBandAt, individual.1, grouped.1,
      grouped.2]
  · norm_num
  · norm_num [QuotedProbableErrorBandAt, individual.1, individual.2]
  · norm_num [QuotedProbableErrorBandAt, grouped.1, grouped.2]
  · norm_num [QuotedProbableErrorBandAt, individual.1, individual.2]
  · norm_num [QuotedProbableErrorBandAt, grouped.1, grouped.2]

theorem reported_fit_and_adopted_coefficients_derive_physical_agreement
    (framework : NebularRelationFramework T)
    (individual :
      framework.coefficientReportedAsAt
        framework.individualCoefficient 465 (some 50)
          framework.observationalRegime)
    (grouped :
      framework.coefficientReportedAsAt
        framework.groupedCoefficient 513 (some 60)
          framework.observationalRegime)
    (adopted :
      framework.coefficientReportedAsAt
        framework.adoptedCoefficient 500 none
          framework.observationalRegime) :
    framework.AdoptedCoefficientPhysicalAgreement := by
  change framework.coefficientValueAt framework.individualCoefficient =
      (465 : Real) ∧
    framework.coefficientUncertaintyValueAt framework.individualCoefficient =
      some (50 : Real) at individual
  change framework.coefficientValueAt framework.groupedCoefficient =
      (513 : Real) ∧
    framework.coefficientUncertaintyValueAt framework.groupedCoefficient =
      some (60 : Real) at grouped
  change framework.coefficientValueAt framework.adoptedCoefficient =
      (500 : Real) ∧
    framework.coefficientUncertaintyValueAt framework.adoptedCoefficient =
      none at adopted
  refine ⟨?_, ?_, ?_, adopted.2⟩
  · norm_num [adoptedCoefficientIntermediateBetweenSolutionsAt,
      individual.1, grouped.1, adopted.1]
  · norm_num [QuotedProbableErrorBandAt, individual.1, individual.2,
      adopted.1]
  · norm_num [QuotedProbableErrorBandAt, grouped.1, grouped.2, adopted.1]

theorem reported_residual_means_retain_distinct_values
    (framework : NebularRelationFramework T)
    (individual :
      framework.residualMeanReportedAsAt
        framework.individualResidualProfile 150
          framework.observationalRegime)
    (grouped :
      framework.residualMeanReportedAsAt
        framework.groupedResidualProfile 110
          framework.observationalRegime) :
    framework.residualMeanValueAt framework.individualResidualProfile =
        (150 : Real) ∧
      framework.residualMeanValueAt framework.groupedResidualProfile =
        (110 : Real) ∧
      framework.residualMeanValueAt framework.individualResidualProfile ≠
        framework.residualMeanValueAt framework.groupedResidualProfile := by
  unfold residualMeanReportedAsAt at individual grouped
  refine ⟨individual, grouped, ?_⟩
  rw [individual, grouped]
  norm_num

/--
Journal p. 170 gives the equations of condition

`r K + X cos(alpha) cos(delta) + Y sin(alpha) cos(delta) +
  Z sin(delta) = v`.

The paper then solves an overdetermined fit and later reports residuals, so
the data-level equality keeps that residual explicit instead of silently
turning the fitted model into an exact law for every nebula.
-/
def ResidualAwareEquationOfConditionAt
    (framework : NebularRelationFramework T)
    (object : T.DistantObject) (coefficient : T.Coefficient)
    (solar : T.SolarMotion) (residualProfile : T.ResidualProfile) : Prop :=
  framework.distanceMillionParsecValueAt framework.distanceData object *
        framework.coefficientValueAt coefficient +
      framework.solarMotionXKilometersPerSecondValueAt solar *
          Real.cos (framework.rightAscensionRadianValueAt object) *
            Real.cos (framework.declinationRadianValueAt object) +
        framework.solarMotionYKilometersPerSecondValueAt solar *
            Real.sin (framework.rightAscensionRadianValueAt object) *
              Real.cos (framework.declinationRadianValueAt object) +
          framework.solarMotionZKilometersPerSecondValueAt
              solar *
              Real.sin (framework.declinationRadianValueAt object) +
            framework.fitResidualKilometersPerSecondValueAt
              residualProfile object =
    framework.radialVelocityKilometersPerSecondValueAt
      framework.velocityData object

/-- The printed p. 170 equation of condition, before a fit residual is added. -/
def PrintedEquationOfConditionAt
    (framework : NebularRelationFramework T)
    (object : T.DistantObject) (coefficient : T.Coefficient) (solar : T.SolarMotion) : Prop :=
  framework.distanceMillionParsecValueAt framework.distanceData object *
        framework.coefficientValueAt coefficient +
      framework.solarMotionXKilometersPerSecondValueAt solar *
          Real.cos (framework.rightAscensionRadianValueAt object) *
            Real.cos (framework.declinationRadianValueAt object) +
        framework.solarMotionYKilometersPerSecondValueAt solar *
            Real.sin (framework.rightAscensionRadianValueAt object) *
              Real.cos (framework.declinationRadianValueAt object) +
          framework.solarMotionZKilometersPerSecondValueAt
              solar *
              Real.sin (framework.declinationRadianValueAt object) =
    framework.radialVelocityKilometersPerSecondValueAt
      framework.velocityData object

/--
The selected 24-nebula individual fit retains the equation-of-condition
formula for every selected object, with the later residual profile kept
visible at the data boundary.
-/
def IndividualEquationOfConditionFormulaAt
    (framework : NebularRelationFramework T) : Prop :=
  ∀ object,
    framework.objectBelongsToSampleAt
        object framework.individualSample framework.observationalRegime →
      framework.ResidualAwareEquationOfConditionAt
        object framework.individualCoefficient framework.individualSolarMotion
          framework.individualResidualProfile

/-- Group records carry the separately reduced directions, distances, and
velocities. Their construction remains an input: the original does not list
the nine group memberships or specify a fitting algorithm. -/
def GroupedEquationOfConditionFormulaAt (framework : NebularRelationFramework T) : Prop :=
  ∀ object,
    framework.objectBelongsToSampleAt object framework.groupedSample framework.observationalRegime →
      framework.ResidualAwareEquationOfConditionAt object framework.groupedCoefficient
        framework.groupedSolarMotion framework.groupedResidualProfile

def IndividualAndGroupedSolarDataAt (framework : NebularRelationFramework T) : Prop :=
  framework.IndividualSolarSolutionReportedAt ∧ framework.GroupedSolarSolutionReportedAt ∧
    framework.GroupedEquationOfConditionFormulaAt ∧
      (∃ object, framework.objectBelongsToSampleAt
        object framework.individualSample framework.observationalRegime) ∧
      ∃ object, framework.objectBelongsToSampleAt
        object framework.groupedSample framework.observationalRegime

theorem the_source_equation_identifies_the_actual_corrected_residual
    (framework : NebularRelationFramework T) (object : T.DistantObject)
    (coefficient : T.Coefficient) (solar : T.SolarMotion) (profile : T.ResidualProfile)
    (formula : framework.ResidualAwareEquationOfConditionAt object coefficient solar profile) :
    (framework.radialVelocityReadoutAt object coefficient solar).EquationOfConditionAt
        (framework.fitResidualKilometersPerSecondValueAt profile object) ∧
      framework.fitResidualKilometersPerSecondValueAt profile object =
        (framework.radialVelocityReadoutAt object coefficient solar).peculiar ∧
      (framework.radialVelocityReadoutAt object coefficient solar).corrected =
        (framework.radialVelocityReadoutAt object coefficient solar).distanceEffect +
          framework.fitResidualKilometersPerSecondValueAt profile object := by
  have equation :
      (framework.radialVelocityReadoutAt object coefficient solar).EquationOfConditionAt
        (framework.fitResidualKilometersPerSecondValueAt profile object) := by
    dsimp [RadialVelocityReadout.EquationOfConditionAt, radialVelocityReadoutAt,
      solarReflexContributionAt, solarReflexReadoutAt, SolarReflexReadout.atDirection]
    dsimp [ResidualAwareEquationOfConditionAt] at formula
    nlinarith [formula]
  exact ⟨equation,
    RadialVelocityReadout.the_fitted_residual_is_the_solar_corrected_peculiar_velocity _ _ equation,
    RadialVelocityReadout.corrected_velocity_is_distance_effect_plus_residual _ _ equation⟩

/--
When a selected residual vanishes, the residual-aware data equation reduces
to the exact equation printed on p. 170. This is a checked algebraic
projection, not an assertion that Hubble's noisy fit has zero residuals.
-/
theorem zero_residual_recovers_printed_equation_of_condition
    (framework : NebularRelationFramework T)
    (object : T.DistantObject) (coefficient : T.Coefficient)
    (solar : T.SolarMotion) (residualProfile : T.ResidualProfile)
    (formula :
      framework.ResidualAwareEquationOfConditionAt
        object coefficient solar residualProfile)
    (zeroResidual :
      framework.fitResidualKilometersPerSecondValueAt
        residualProfile object = 0) :
    framework.PrintedEquationOfConditionAt object coefficient solar := by
  unfold ResidualAwareEquationOfConditionAt at formula
  unfold PrintedEquationOfConditionAt
  simpa [zeroResidual] using formula

def ObservationalDataSetup
    (framework : NebularRelationFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.observationalRegime ∧
    framework.radialVelocitiesAvailableForCountAt
        framework.velocityData 46 framework.observationalRegime ∧
      framework.sampleHasCountAt
          framework.individualSample 24 framework.observationalRegime ∧
        framework.sampleSelectedForReliableDistancesAt
            framework.individualSample framework.observationalRegime ∧
          framework.cepheidZeroPointSetsDistanceScaleAt
              framework.distanceData framework.observationalRegime ∧
            framework.resolvedStarDistanceCriteriaAppliedAt
                framework.distanceData framework.individualSample
                  framework.observationalRegime ∧
              framework.brightestStarCriterionRoughAndCautiousAt
                  framework.distanceData framework.individualSample
                    framework.observationalRegime ∧
                framework.clusterMeanLuminosityEstimatesMeanDistanceAt
                    framework.distanceData framework.individualSample
                      framework.observationalRegime ∧
                  framework.individualDistancesAssignedAt
                      framework.distanceData framework.individualSample
                        framework.observationalRegime ∧
                    framework.radialVelocitiesAssignedAt
                        framework.velocityData framework.individualSample
                          framework.observationalRegime ∧
                      framework.distanceEstimatesHaveConsiderableProbableErrorsAt
                        framework.distanceData framework.individualSample
                          framework.observationalRegime

theorem selected_reliable_sample_has_distance_and_velocity_data
    (framework : NebularRelationFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.observationalRegime)
    (velocityCount :
      framework.radialVelocitiesAvailableForCountAt
        framework.velocityData 46 framework.observationalRegime)
    (sampleCount :
      framework.sampleHasCountAt
        framework.individualSample 24 framework.observationalRegime)
    (sampleSelected :
      framework.sampleSelectedForReliableDistancesAt
        framework.individualSample framework.observationalRegime)
    (zeroPoint :
      framework.cepheidZeroPointSetsDistanceScaleAt
        framework.distanceData framework.observationalRegime)
    (resolvedStars :
      framework.resolvedStarDistanceCriteriaAppliedAt
        framework.distanceData framework.individualSample
          framework.observationalRegime)
    (brightestStars :
      framework.brightestStarCriterionRoughAndCautiousAt
        framework.distanceData framework.individualSample
          framework.observationalRegime)
    (clusterMeans :
      framework.clusterMeanLuminosityEstimatesMeanDistanceAt
        framework.distanceData framework.individualSample
          framework.observationalRegime)
    (distances :
      framework.individualDistancesAssignedAt
        framework.distanceData framework.individualSample
          framework.observationalRegime)
    (velocities :
      framework.radialVelocitiesAssignedAt
        framework.velocityData framework.individualSample
          framework.observationalRegime)
    (errors :
      framework.distanceEstimatesHaveConsiderableProbableErrorsAt
        framework.distanceData framework.individualSample
          framework.observationalRegime) :
    framework.ObservationalDataSetup :=
  ⟨valid, velocityCount, sampleCount, sampleSelected, zeroPoint,
    resolvedStars, brightestStars, clusterMeans, distances, velocities,
    errors⟩

/--
Journal p. 170 first turns the indicated distance-velocity correlation into a
new solar-motion equation whose distance coefficient is the proportional
velocity-distance effect. This model choice precedes either numerical fit.
-/
def ProportionalModelSelectionCalculation
    (framework : NebularRelationFramework T) : Prop :=
  framework.ObservationalDataSetup →
    framework.dataIndicateLinearCorrelationAt
        framework.velocityDistanceRelation framework.distanceData
          framework.velocityData framework.individualSample
            framework.observationalRegime ∧
      framework.solarMotionEquationIncludesDistanceTermAt
          framework.individualSolarMotion framework.velocityDistanceRelation
            framework.observationalRegime ∧
        framework.proportionalVelocityDistanceModelSelectedAt
          framework.velocityDistanceRelation framework.distanceData
            framework.velocityData framework.individualSample
              framework.observationalRegime ∧
          framework.IndividualEquationOfConditionFormulaAt

def EstablishedProportionalModel
    (framework : NebularRelationFramework T) : Prop :=
  framework.ObservationalDataSetup ∧
    framework.ProportionalModelSelectionCalculation ∧
      framework.dataIndicateLinearCorrelationAt
          framework.velocityDistanceRelation framework.distanceData
            framework.velocityData framework.individualSample
              framework.observationalRegime ∧
        framework.solarMotionEquationIncludesDistanceTermAt
            framework.individualSolarMotion framework.velocityDistanceRelation
              framework.observationalRegime ∧
          framework.proportionalVelocityDistanceModelSelectedAt
            framework.velocityDistanceRelation framework.distanceData
            framework.velocityData framework.individualSample
                framework.observationalRegime ∧
            framework.IndividualEquationOfConditionFormulaAt

theorem indicated_correlation_selects_distance_weighted_solar_motion_model
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (calculation : framework.ProportionalModelSelectionCalculation) :
    framework.EstablishedProportionalModel :=
  ⟨setup, calculation, calculation setup⟩

/--
The established proportional model exposes the literal equation-of-condition
schema; it is not recoverable merely from the name of the selected relation.
-/
theorem established_proportional_model_retains_equation_of_condition_formula
    (framework : NebularRelationFramework T)
    (model : framework.EstablishedProportionalModel) :
    framework.IndividualEquationOfConditionFormulaAt := by
  rcases model with
    ⟨_setup, _calculation, _correlation, _equation, _selected, formula⟩
  exact formula

/--
The two p. 170 systems are a second calculation: one uses 24 nebulae
individually and the other uses 9 directional-distance groups. Their reported
coefficients are retained before Hubble chooses a rounded value.
-/
def IndividualAndGroupedFitCalculation
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedProportionalModel →
    framework.sampleHasCountAt
        framework.groupedSample 9 framework.observationalRegime ∧
      framework.groupedDataConstructedAt
          framework.grouping framework.individualSample
            framework.groupedSample framework.observationalRegime ∧
        framework.individualSolutionCalculatedAt
            framework.individualCoefficient framework.individualSolarMotion
              framework.velocityDistanceRelation framework.individualSample
                framework.observationalRegime ∧
          framework.coefficientReportedAsAt
              framework.individualCoefficient 465 (some 50)
                framework.observationalRegime ∧
            framework.groupedSolutionCalculatedAt
                framework.groupedCoefficient framework.groupedSolarMotion
                  framework.velocityDistanceRelation framework.grouping
                    framework.groupedSample framework.observationalRegime ∧
              framework.coefficientReportedAsAt
                framework.groupedCoefficient 513 (some 60)
                  framework.observationalRegime ∧
                framework.IndividualAndGroupedSolarDataAt

def EstablishedIndividualAndGroupedFit
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedProportionalModel ∧
    framework.IndividualAndGroupedFitCalculation ∧
      framework.sampleHasCountAt
          framework.groupedSample 9 framework.observationalRegime ∧
        framework.groupedDataConstructedAt
            framework.grouping framework.individualSample
              framework.groupedSample framework.observationalRegime ∧
          framework.individualSolutionCalculatedAt
              framework.individualCoefficient framework.individualSolarMotion
                framework.velocityDistanceRelation framework.individualSample
                  framework.observationalRegime ∧
            framework.coefficientReportedAsAt
                framework.individualCoefficient 465 (some 50)
                  framework.observationalRegime ∧
              framework.groupedSolutionCalculatedAt
                  framework.groupedCoefficient framework.groupedSolarMotion
                    framework.velocityDistanceRelation framework.grouping
                      framework.groupedSample framework.observationalRegime ∧
                framework.coefficientReportedAsAt
                  framework.groupedCoefficient 513 (some 60)
                    framework.observationalRegime ∧
                  framework.IndividualAndGroupedSolarDataAt

theorem individual_and_grouped_solar_motion_solutions_establish_two_coefficients
    (framework : NebularRelationFramework T)
    (model : framework.EstablishedProportionalModel)
    (calculation : framework.IndividualAndGroupedFitCalculation) :
    framework.EstablishedIndividualAndGroupedFit :=
  ⟨model, calculation, calculation model⟩

theorem established_individual_and_grouped_fit_derives_reported_band_compatibility
    (framework : NebularRelationFramework T)
    (fits : framework.EstablishedIndividualAndGroupedFit) :
    framework.ReportedFitBandCompatibility := by
  rcases fits with
    ⟨_model, _calculation, _groupCount, _grouping, _individualSolution,
      individualValue, _groupedSolution, groupedValue, _solarData⟩
  exact framework
    |>.reported_fit_coefficients_derive_overlapping_probable_error_bands
      individualValue groupedValue

/--
After comparing the two solutions, Hubble adopts the round intermediate value
`500` and uses it as the calibrated coefficient of the selected proportional
relation. The nearby Virgo-sensitivity qualification remains explicit in the
separate validation route below.
-/
def AdoptedCoefficientCalculation
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedIndividualAndGroupedFit →
    framework.coefficientReportedAsAt
        framework.adoptedCoefficient 500 none framework.observationalRegime ∧
      framework.coefficientCalibratedAt
        framework.adoptedCoefficient framework.velocityDistanceRelation
          framework.distanceData framework.velocityData
            framework.individualSample framework.observationalRegime ∧
        framework.AdoptedSolarSolutionReportedAt

/-- Compatibility package retaining the three source-ordered fit contracts. -/
def ProportionalFitCalculation
    (framework : NebularRelationFramework T) : Prop :=
  framework.ProportionalModelSelectionCalculation ∧
    framework.IndividualAndGroupedFitCalculation ∧
      framework.AdoptedCoefficientCalculation

def EstablishedProportionalFit
    (framework : NebularRelationFramework T) : Prop :=
  framework.ObservationalDataSetup ∧
    framework.dataIndicateLinearCorrelationAt
        framework.velocityDistanceRelation framework.distanceData
          framework.velocityData framework.individualSample
            framework.observationalRegime ∧
      framework.solarMotionEquationIncludesDistanceTermAt
          framework.individualSolarMotion framework.velocityDistanceRelation
            framework.observationalRegime ∧
        framework.proportionalVelocityDistanceModelSelectedAt
            framework.velocityDistanceRelation framework.distanceData
              framework.velocityData framework.individualSample
                framework.observationalRegime ∧
          framework.IndividualEquationOfConditionFormulaAt ∧
            framework.sampleHasCountAt
                framework.groupedSample 9 framework.observationalRegime ∧
              framework.groupedDataConstructedAt
                  framework.grouping framework.individualSample
                    framework.groupedSample framework.observationalRegime ∧
                framework.individualSolutionCalculatedAt
                    framework.individualCoefficient framework.individualSolarMotion
                      framework.velocityDistanceRelation
                        framework.individualSample
                          framework.observationalRegime ∧
                  framework.coefficientReportedAsAt
                      framework.individualCoefficient 465 (some 50)
                        framework.observationalRegime ∧
                    framework.groupedSolutionCalculatedAt
                        framework.groupedCoefficient framework.groupedSolarMotion
                          framework.velocityDistanceRelation framework.grouping
                            framework.groupedSample
                              framework.observationalRegime ∧
                      framework.coefficientReportedAsAt
                          framework.groupedCoefficient 513 (some 60)
                            framework.observationalRegime ∧
                        framework.coefficientReportedAsAt
                            framework.adoptedCoefficient 500 none
                              framework.observationalRegime ∧
                          framework.adoptedCoefficientIntermediateBetweenSolutionsAt
                              framework.adoptedCoefficient
                                framework.individualCoefficient
                                  framework.groupedCoefficient
                                    framework.observationalRegime ∧
                            framework.AdoptedCoefficientPhysicalAgreement ∧
                              framework.coefficientCalibratedAt
                                framework.adoptedCoefficient
                                  framework.velocityDistanceRelation
                                    framework.distanceData framework.velocityData
                                      framework.individualSample
                                        framework.observationalRegime ∧
                                framework.IndividualAndGroupedSolarDataAt ∧
                                  framework.AdoptedSolarSolutionReportedAt ∧
                                    framework.SelectedRadialFitCalibrationDegeneracyAt

theorem established_individual_and_grouped_fit_and_adoption_calibrate_distance_coefficient
    (framework : NebularRelationFramework T)
    (fits : framework.EstablishedIndividualAndGroupedFit)
    (compatibility : framework.ReportedFitBandCompatibility)
    (adoptionCalculation : framework.AdoptedCoefficientCalculation) :
    framework.EstablishedProportionalFit := by
  have adopted := adoptionCalculation fits
  rcases fits with
    ⟨model, _fitCalculation, groupCount, grouping, individualSolution,
      individualValue, groupedSolution, groupedValue, solarData⟩
  rcases model with
    ⟨setup, _modelCalculation, correlation, equation, selected,
      equationFormula⟩
  rcases adopted with ⟨adoptedValue, calibrated, adoptedSolar⟩
  have physicalAgreement := framework
    |>.reported_fit_and_adopted_coefficients_derive_physical_agreement
      individualValue groupedValue adoptedValue
  have intermediate := physicalAgreement.1
  have _distinctCompatibleAlternatives := compatibility.2.2.2
  have adoptedPositive : 0 < framework.coefficientValueAt framework.adoptedCoefficient := by
    rw [adoptedValue.1]
    norm_num
  have individualPositive : 0 < framework.coefficientValueAt framework.individualCoefficient := by
    rw [individualValue.1]
    norm_num
  have groupedPositive : 0 < framework.coefficientValueAt framework.groupedCoefficient := by
    rw [groupedValue.1]
    norm_num
  exact
    ⟨setup, correlation, equation, selected, equationFormula, groupCount,
      grouping, individualSolution, individualValue, groupedSolution,
      groupedValue, adoptedValue, intermediate, physicalAgreement,
      calibrated, solarData, adoptedSolar,
      framework.positive_fitted_coefficient_retains_radial_fit_scale_degeneracy _ _ individualPositive,
      framework.positive_fitted_coefficient_retains_radial_fit_scale_degeneracy _ _ groupedPositive,
      framework.positive_fitted_coefficient_retains_radial_fit_scale_degeneracy _ _ adoptedPositive⟩

theorem the_calibrated_fit_retains_distance_scale_dependence
    (framework : NebularRelationFramework T) (fit : framework.EstablishedProportionalFit) :
    framework.SelectedRadialFitCalibrationDegeneracyAt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, calibration⟩ := fit
  exact calibration

/-- A sufficient calibration-error budget, conditional on an actual distance
anchor and a positive scale floor. It is not the quoted fit probable error. -/
theorem a_distance_anchor_bounds_the_calibrated_fit_coefficient
    (framework : NebularRelationFramework T) (fit : framework.EstablishedProportionalFit)
    (scale lower : Real) (object : T.DistantObject) (error : Real)
    (floorPositive : 0 < lower) (floor : lower ≤ scale)
    (distancePositive : 0 < framework.distanceMillionParsecValueAt framework.distanceData object)
    (anchor : |((framework.distanceCalibrationDataAt framework.adoptedCoefficient framework.solarMotion).rescaleDistance scale).distance object -
      framework.distanceMillionParsecValueAt framework.distanceData object| ≤ error) :
    |((framework.distanceCalibrationDataAt framework.adoptedCoefficient framework.solarMotion).rescaleDistance scale).coefficient -
      framework.coefficientValueAt framework.adoptedCoefficient| ≤
      framework.coefficientValueAt framework.adoptedCoefficient * error /
        (lower * framework.distanceMillionParsecValueAt framework.distanceData object) :=
  DistanceScaleCalibration.a_scale_floor_and_distance_anchor_bound_the_calibrated_coefficient
    (framework.distanceCalibrationDataAt framework.adoptedCoefficient framework.solarMotion)
    scale lower object error floorPositive floor
    (framework.the_calibrated_fit_retains_distance_scale_dependence fit).2.2.1.le distancePositive anchor

theorem the_established_fit_retains_distinct_solar_solutions_and_actual_residuals
    (framework : NebularRelationFramework T) (fit : framework.EstablishedProportionalFit) :
    framework.SelectedSolarSolutionReportsAt ∧
      framework.individualSolarMotion ≠ framework.groupedSolarMotion ∧
      framework.individualSolarMotion ≠ framework.solarMotion ∧
      framework.groupedSolarMotion ≠ framework.solarMotion ∧
      (∃ object, framework.objectBelongsToSampleAt
        object framework.individualSample framework.observationalRegime) ∧
      (∃ object, framework.objectBelongsToSampleAt
        object framework.groupedSample framework.observationalRegime) ∧
      (∀ object, framework.objectBelongsToSampleAt
        object framework.individualSample framework.observationalRegime →
          framework.fitResidualKilometersPerSecondValueAt framework.individualResidualProfile object =
            (framework.radialVelocityReadoutAt object framework.individualCoefficient
              framework.individualSolarMotion).peculiar) ∧
      ∀ object, framework.objectBelongsToSampleAt
        object framework.groupedSample framework.observationalRegime →
          framework.fitResidualKilometersPerSecondValueAt framework.groupedResidualProfile object =
            (framework.radialVelocityReadoutAt object framework.groupedCoefficient
              framework.groupedSolarMotion).peculiar := by
  obtain ⟨_, _, _, _, individualFormula, _, _, _, _, _, _, _, _, _, _,
    ⟨individualReport, groupedReport, groupedFormula, individualMember, groupedMember⟩, adopted, _calibration⟩ := fit
  have reports : framework.SelectedSolarSolutionReportsAt := ⟨individualReport, groupedReport, adopted⟩
  have distinct := framework.the_three_reported_solar_solutions_require_distinct_selections reports
  refine ⟨reports, distinct.1, distinct.2.1, distinct.2.2, individualMember, groupedMember, ?_, ?_⟩
  · intro object member
    exact (framework.the_source_equation_identifies_the_actual_corrected_residual _ _ _ _
      (individualFormula object member)).2.1
  · intro object member
    exact (framework.the_source_equation_identifies_the_actual_corrected_residual _ _ _ _
      (groupedFormula object member)).2.1

theorem source_ordered_model_fits_and_adoption_calibrate_distance_coefficient
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (modelCalculation : framework.ProportionalModelSelectionCalculation)
    (fitCalculation : framework.IndividualAndGroupedFitCalculation)
    (adoptionCalculation : framework.AdoptedCoefficientCalculation) :
    framework.EstablishedProportionalFit := by
  have model :=
    framework
      |>.indicated_correlation_selects_distance_weighted_solar_motion_model
        setup modelCalculation
  have fits :=
    framework
      |>.individual_and_grouped_solar_motion_solutions_establish_two_coefficients
        model fitCalculation
  have compatibility := framework
    |>.established_individual_and_grouped_fit_derives_reported_band_compatibility
      fits
  exact
    framework
      |>.established_individual_and_grouped_fit_and_adoption_calibrate_distance_coefficient
        fits compatibility adoptionCalculation

theorem individual_and_grouped_solutions_calibrate_distance_coefficient
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (calculation : framework.ProportionalFitCalculation) :
    framework.EstablishedProportionalFit :=
  framework.source_ordered_model_fits_and_adoption_calibrate_distance_coefficient
    setup calculation.1 calculation.2.1 calculation.2.2

/--
Hubble uses all 22 additional nebulae for the mean check, but excludes NGC 404
from the velocity-derived luminosity comparison. The chosen-distance and
relative-smallness inputs are explicit: the two tabulated velocities alone
do not determine a peculiar velocity. Exclusion does not assert an exception.
-/
def VelocityDerivedComparisonInputs
    (framework : NebularRelationFramework T) : Prop :=
  framework.objectBelongsToSampleAt
      framework.lowVelocityObject framework.additionalSample
        framework.observationalRegime ∧
    framework.sampleIsSubsetOfAt
        framework.velocityDerivedComparisonSample framework.additionalSample
          framework.observationalRegime ∧
      framework.objectExcludedFromVelocityDerivedComparisonAt
          framework.lowVelocityObject framework.velocityDerivedComparisonSample
            framework.observationalRegime ∧
        framework.correctedVelocitySmallComparedWithDistanceEffectAt
            framework.lowVelocityObject framework.velocityDistanceRelation
              framework.observationalRegime ∧
          framework.distanceAssignmentKeepsPeculiarMotionAndMagnitudeInRangeAt
                framework.lowVelocityObject framework.velocityDistanceRelation
                  framework.observationalRegime ∧
              framework.objectNeedNotBeRelationExceptionAt
                framework.lowVelocityObject framework.velocityDistanceRelation
                  framework.observationalRegime

def VelocityDerivedComparisonScope (framework : NebularRelationFramework T) : Prop :=
  framework.VelocityDerivedComparisonInputs ∧
    framework.peculiarMotionComparableWithDistanceEffectAt
      framework.lowVelocityObject framework.velocityDistanceRelation framework.observationalRegime

theorem corrected_velocity_inputs_derive_the_relative_peculiar_comparison
    (framework : NebularRelationFramework T) (inputs : framework.VelocityDerivedComparisonInputs) :
    framework.VelocityDerivedComparisonScope :=
  ⟨inputs, framework.corrected_ngc_404_velocity_bounds_the_relative_peculiar_motion inputs.2.2.2.1⟩

def IndependentValidationCalculation
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedProportionalFit →
    framework.individualResidualProfile ≠
        framework.groupedResidualProfile ∧
    framework.residualsCalculatedAt
        framework.individualResidualProfile framework.velocityDistanceRelation
          framework.individualSample framework.observationalRegime ∧
      framework.residualMeanReportedAsAt
          framework.individualResidualProfile 150
            framework.observationalRegime ∧
      framework.residualsRepresentPeculiarMotionsAt
          framework.individualResidualProfile framework.individualSample
            framework.observationalRegime ∧
        framework.residualsCalculatedAt
            framework.groupedResidualProfile framework.velocityDistanceRelation
              framework.groupedSample framework.observationalRegime ∧
          framework.residualMeanReportedAsAt
              framework.groupedResidualProfile 110
                framework.observationalRegime ∧
            framework.residualsRepresentPeculiarMotionsAt
              framework.groupedResidualProfile framework.groupedSample
                framework.observationalRegime ∧
          framework.virgoClusterObjectsAt
              framework.virgoSample framework.observationalRegime ∧
            framework.sampleHasCountAt
              framework.virgoSample 4 framework.observationalRegime ∧
              framework.sampleIsSubsetOfAt
                framework.virgoSample framework.individualSample
                  framework.observationalRegime ∧
                framework.sampleMostDistantWithinAt
                  framework.virgoSample framework.individualSample
                    framework.observationalRegime ∧
        framework.virgoSharedMotionInfluencesFitAt
            framework.individualResidualProfile framework.virgoSample
              framework.velocityDistanceRelation framework.observationalRegime ∧
          framework.moreDistantDataNeededToReducePeculiarMotionAt
              framework.individualSample framework.observationalRegime ∧
            framework.sampleHasCountAt
                framework.additionalSample 22 framework.observationalRegime ∧
              framework.additionalSampleMeanCheckAt
                  framework.additionalSample framework.adoptedCoefficient
                    framework.velocityDistanceRelation
                      framework.observationalRegime ∧
                framework.VelocityDerivedComparisonInputs ∧
                framework.independentMagnitudeDistributionAgreementAt
                  framework.individualSample
                    framework.velocityDerivedComparisonSample
                    framework.observationalRegime ∧
                  framework.independentChecksSupportRelationAt
                    framework.velocityDistanceRelation
                      framework.adoptedCoefficient
                        framework.observationalRegime

def EstablishedIndependentValidation
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedProportionalFit ∧
    framework.individualResidualProfile ≠
        framework.groupedResidualProfile ∧
    framework.residualsCalculatedAt
        framework.individualResidualProfile framework.velocityDistanceRelation
          framework.individualSample framework.observationalRegime ∧
      framework.residualMeanReportedAsAt
          framework.individualResidualProfile 150
            framework.observationalRegime ∧
      framework.residualsRepresentPeculiarMotionsAt
          framework.individualResidualProfile framework.individualSample
            framework.observationalRegime ∧
        framework.residualsCalculatedAt
            framework.groupedResidualProfile framework.velocityDistanceRelation
              framework.groupedSample framework.observationalRegime ∧
          framework.residualMeanReportedAsAt
              framework.groupedResidualProfile 110
                framework.observationalRegime ∧
            framework.residualsRepresentPeculiarMotionsAt
              framework.groupedResidualProfile framework.groupedSample
                framework.observationalRegime ∧
          framework.virgoClusterObjectsAt
              framework.virgoSample framework.observationalRegime ∧
            framework.sampleHasCountAt
              framework.virgoSample 4 framework.observationalRegime ∧
              framework.sampleIsSubsetOfAt
                framework.virgoSample framework.individualSample
                  framework.observationalRegime ∧
                framework.sampleMostDistantWithinAt
                  framework.virgoSample framework.individualSample
                    framework.observationalRegime ∧
        framework.virgoSharedMotionInfluencesFitAt
            framework.individualResidualProfile framework.virgoSample
              framework.velocityDistanceRelation framework.observationalRegime ∧
          framework.moreDistantDataNeededToReducePeculiarMotionAt
              framework.individualSample framework.observationalRegime ∧
            framework.sampleHasCountAt
                framework.additionalSample 22 framework.observationalRegime ∧
              framework.additionalSampleMeanCheckAt
                  framework.additionalSample framework.adoptedCoefficient
                    framework.velocityDistanceRelation
                      framework.observationalRegime ∧
                framework.VelocityDerivedComparisonScope ∧
                framework.independentMagnitudeDistributionAgreementAt
                  framework.individualSample
                    framework.velocityDerivedComparisonSample
                    framework.observationalRegime ∧
                  framework.independentChecksSupportRelationAt
                    framework.velocityDistanceRelation
                      framework.adoptedCoefficient
                        framework.observationalRegime

theorem residual_and_independent_checks_support_the_fitted_relation
    (framework : NebularRelationFramework T)
    (fit : framework.EstablishedProportionalFit)
    (calculation : framework.IndependentValidationCalculation) :
    framework.EstablishedIndependentValidation := by
  obtain ⟨distinct, individualResiduals, individualMean, individualPeculiar,
    groupedResiduals, groupedMean, groupedPeculiar, virgoObjects, virgoCount,
    virgoSubset, virgoDistant, virgoInfluence, moreDistant, additionalCount,
    meanCheck, comparisonInputs, magnitude, support⟩ := calculation fit
  exact ⟨fit, distinct, individualResiduals, individualMean, individualPeculiar,
    groupedResiduals, groupedMean, groupedPeculiar, virgoObjects, virgoCount,
    virgoSubset, virgoDistant, virgoInfluence, moreDistant, additionalCount,
    meanCheck, framework.corrected_velocity_inputs_derive_the_relative_peculiar_comparison
      comparisonInputs, magnitude, support⟩

/--
Hubble's journal p. 171 keeps the two residual scales distinct: 150 km/s for
individual nebulae and 110 km/s for the groups. The same passage singles out
four most-distant Virgo objects whose shared cluster motion influences the
fit, rather than treating “Virgo motion” as an unscoped label.
-/
theorem validation_retains_two_residual_scales_and_four_virgo_objects
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation) :
    framework.individualResidualProfile ≠
        framework.groupedResidualProfile ∧
      framework.residualsCalculatedAt
        framework.individualResidualProfile framework.velocityDistanceRelation
          framework.individualSample framework.observationalRegime ∧
      framework.residualMeanReportedAsAt
        framework.individualResidualProfile 150 framework.observationalRegime ∧
      framework.residualsRepresentPeculiarMotionsAt
        framework.individualResidualProfile framework.individualSample
          framework.observationalRegime ∧
      framework.residualsCalculatedAt
        framework.groupedResidualProfile framework.velocityDistanceRelation
          framework.groupedSample framework.observationalRegime ∧
      framework.residualMeanReportedAsAt
        framework.groupedResidualProfile 110 framework.observationalRegime ∧
      framework.residualsRepresentPeculiarMotionsAt
        framework.groupedResidualProfile framework.groupedSample
          framework.observationalRegime ∧
      framework.virgoClusterObjectsAt
        framework.virgoSample framework.observationalRegime ∧
      framework.sampleHasCountAt
        framework.virgoSample 4 framework.observationalRegime ∧
      framework.sampleIsSubsetOfAt
        framework.virgoSample framework.individualSample
          framework.observationalRegime ∧
      framework.sampleMostDistantWithinAt
        framework.virgoSample framework.individualSample
          framework.observationalRegime ∧
      framework.virgoSharedMotionInfluencesFitAt
        framework.individualResidualProfile framework.virgoSample
          framework.velocityDistanceRelation framework.observationalRegime := by
  rcases validation with
    ⟨_fit, distinct, individualResiduals, individualMean,
      individualPeculiar, groupedResiduals, groupedMean, groupedPeculiar,
      virgoObjects, virgoCount, virgoSubset, virgoDistant, virgoInfluence,
      _moreDistant, _additionalCount, _meanCheck, _velocityScope,
      _magnitude, _support⟩
  exact
    ⟨distinct, individualResiduals, individualMean, individualPeculiar,
      groupedResiduals, groupedMean, groupedPeculiar, virgoObjects,
      virgoCount, virgoSubset, virgoDistant, virgoInfluence⟩

theorem validation_retains_inhabited_two_megaparsec_farthest_virgo_sample
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation) :
    (∃ object,
      framework.objectBelongsToSampleAt
        object framework.virgoSample framework.observationalRegime) ∧
      ∀ object,
        framework.objectBelongsToSampleAt
            object framework.virgoSample framework.observationalRegime →
          framework.objectBelongsToSampleAt
              object framework.individualSample
                framework.observationalRegime ∧
            framework.distanceMillionParsecValueAt
                framework.distanceData object = 2 ∧
              ∀ comparison,
                framework.objectBelongsToSampleAt
                    comparison framework.individualSample
                      framework.observationalRegime →
                  framework.distanceMillionParsecValueAt
                      framework.distanceData comparison ≤
                    framework.distanceMillionParsecValueAt
                      framework.distanceData object := by
  have retained :=
    framework.validation_retains_two_residual_scales_and_four_virgo_objects
      validation
  have subset := retained.2.2.2.2.2.2.2.2.2.1
  have maximal := retained.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨maximal.2.2.2.1, ?_⟩
  intro object member
  exact ⟨subset object member, maximal.2.2.2.2 object member⟩

/--
The first 22-object mean check and the second velocity-derived luminosity
comparison are not the same sample use. The latter keeps Hubble's NGC 404
qualification: small solar-corrected velocity relative to an assigned distance
effect bounds the relative peculiar motion; an admissible assignment keeps magnitude in
range, so exclusion from that comparison does not make the object an exception.
-/
theorem validation_retains_low_velocity_exclusion_scope
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation) :
    framework.VelocityDerivedComparisonScope := by
  rcases validation with
    ⟨_fit, _distinct, _individualResiduals, _individualMean,
      _individualPeculiar, _groupedResiduals, _groupedMean,
      _groupedPeculiar, _virgoObjects, _virgoCount, _virgoSubset,
      _virgoDistant, _virgoInfluence, _moreDistant, _additionalCount,
      _meanCheck, velocityScope, _magnitude, _support⟩
  exact velocityScope

theorem validation_retains_corrected_ngc_404_velocity_and_peculiar_bound
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation) :
    framework.radialVelocityKilometersPerSecondValueAt
        framework.velocityData framework.lowVelocityObject = -25 ∧
      framework.solarReflexContributionAt framework.solarMotion framework.lowVelocityObject = -65 ∧
      (framework.adoptedVelocityReadoutAt framework.lowVelocityObject).corrected = 40 ∧
      (framework.adoptedVelocityReadoutAt framework.lowVelocityObject).RelativeSmallnessAt
        framework.lowVelocityRelativeTolerance ∧
      (framework.adoptedVelocityReadoutAt framework.lowVelocityObject).ComparablePeculiarMotionAt
        framework.lowVelocityRelativeTolerance ∧
      0 < |(framework.adoptedVelocityReadoutAt framework.lowVelocityObject).peculiar| ∧
      |(framework.adoptedVelocityReadoutAt framework.lowVelocityObject).peculiar| <
        framework.selectedDistanceEffectKilometersPerSecondValueAt framework.lowVelocityObject := by
  have scope := framework.validation_retains_low_velocity_exclusion_scope validation
  have observed := scope.1.2.2.2.1
  have velocity := observed.2.2.2.1
  have solar := observed.2.2.2.2.1
  have small := observed.2.2.2.2.2
  have corrected : (framework.adoptedVelocityReadoutAt framework.lowVelocityObject).corrected = 40 := by
    dsimp [RadialVelocityReadout.corrected, adoptedVelocityReadoutAt, radialVelocityReadoutAt]
    rw [velocity, solar]
    norm_num
  have bounds := (framework.adoptedVelocityReadoutAt framework.lowVelocityObject)
    |>.positive_small_corrected_velocity_gives_less_than_the_full_distance_effect
      framework.lowVelocityRelativeTolerance small (by rw [corrected]; norm_num)
  exact ⟨velocity, solar, corrected, small, scope.2.2.2.2, bounds⟩

/-- Only the explicitly quoted individual-fit error belongs to the assessment. -/
def selectedCoefficientUncertaintySource :
    HubbleCoefficientUncertaintySource → Prop
  | .quotedIndividualFit => True
  | .sharedVirgoPeculiarMotion => False
  | .distanceScaleCalibration => False

/--
Hubble's quoted fit error, comparison with the grouped fit, unresolved Virgo
motion, and uncertain distance scale have separate foundational meanings.
The two fits are not treated as statistically independent observations.
-/
def toCoefficientUncertaintyAssessmentContext
    (framework : NebularRelationFramework T) :
    UncertaintyAssessmentContext
      T.Coefficient T.Grouping Real HubbleCoefficientUncertaintySource
        T.Regime where
  resultEstablishedAt := fun coefficient regime =>
    coefficient = framework.individualCoefficient ∧
      regime = framework.observationalRegime ∧
        framework.coefficientReportedAsAt coefficient 465 (some 50) regime
  uncertaintyAssignedAt := fun width coefficient regime =>
    coefficient = framework.individualCoefficient ∧
      regime = framework.observationalRegime ∧
        width = (50 : Real) ∧
          framework.coefficientUncertaintyValueAt coefficient = some width
  sourceRelevantAt := fun source assessment coefficient regime =>
    assessment = framework.grouping ∧
      coefficient = framework.individualCoefficient ∧
        regime = framework.observationalRegime ∧
          match source with
          | .quotedIndividualFit =>
              framework.coefficientReportedAsAt coefficient 465 (some 50)
                regime
          | .sharedVirgoPeculiarMotion =>
              framework.virgoSharedMotionInfluencesFitAt
                  framework.individualResidualProfile framework.virgoSample
                    framework.velocityDistanceRelation regime ∧
                framework.moreDistantDataNeededToReducePeculiarMotionAt
                  framework.individualSample regime
          | .distanceScaleCalibration =>
              framework.distanceEstimatesHaveConsiderableProbableErrorsAt
                framework.distanceData framework.individualSample regime
  sourceAssessedAt := fun source assessment width coefficient regime =>
    match source with
    | .quotedIndividualFit =>
        assessment = framework.grouping ∧
          width = (50 : Real) ∧
            coefficient = framework.individualCoefficient ∧
              regime = framework.observationalRegime ∧
                framework.QuotedProbableErrorBandAt coefficient
                  (framework.coefficientValueAt framework.adoptedCoefficient)
    | .sharedVirgoPeculiarMotion => False
    | .distanceScaleCalibration => False
  resultStableUnderAssessmentAt :=
    fun assessment width coefficient regime =>
      assessment = framework.grouping ∧
        width = (50 : Real) ∧
          coefficient = framework.individualCoefficient ∧
            regime = framework.observationalRegime ∧
              framework.ReportedFitBandCompatibility ∧
                framework.AdoptedCoefficientPhysicalAgreement
  sourceUnquantifiedAt := fun source assessment coefficient regime =>
    match source with
    | .quotedIndividualFit => False
    | .sharedVirgoPeculiarMotion =>
        assessment = framework.grouping ∧
          coefficient = framework.individualCoefficient ∧
            regime = framework.observationalRegime ∧
              framework.virgoSharedMotionInfluencesFitAt
                  framework.individualResidualProfile framework.virgoSample
                    framework.velocityDistanceRelation regime ∧
                framework.moreDistantDataNeededToReducePeculiarMotionAt
                  framework.individualSample regime
    | .distanceScaleCalibration =>
        assessment = framework.grouping ∧
          coefficient = framework.individualCoefficient ∧
            regime = framework.observationalRegime ∧
              framework.distanceEstimatesHaveConsiderableProbableErrorsAt
                framework.distanceData framework.individualSample regime
  statisticalCoverageLicensedAt := fun _ _ _ => False

/-- Source-scoped probable errors retain two physically distinct open sources. -/
def OpenCoefficientUncertaintyScope
    (framework : NebularRelationFramework T) : Prop :=
  (framework.toCoefficientUncertaintyAssessmentContext
    |>.OpenScopedUncertaintyAssessmentAt
      selectedCoefficientUncertaintySource framework.grouping (50 : Real)
        framework.individualCoefficient framework.observationalRegime) ∧
    (framework.toCoefficientUncertaintyAssessmentContext
      |>.SourceRemainsUnquantifiedAt
        .distanceScaleCalibration framework.grouping
          framework.individualCoefficient framework.observationalRegime) ∧
      ¬(framework.toCoefficientUncertaintyAssessmentContext
        |>.ExhaustiveUncertaintyAssessmentAt
          selectedCoefficientUncertaintySource framework.grouping (50 : Real)
            framework.individualCoefficient framework.observationalRegime) ∧
        ¬(framework.toCoefficientUncertaintyAssessmentContext
          |>.StatisticallyLicensedUncertaintyAssessmentAt
            selectedCoefficientUncertaintySource framework.grouping
              (50 : Real) framework.individualCoefficient
                framework.observationalRegime)

theorem validation_realizes_open_scoped_coefficient_uncertainty_assessment
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation) :
    (framework.toCoefficientUncertaintyAssessmentContext
      |>.OpenScopedUncertaintyAssessmentAt
        selectedCoefficientUncertaintySource framework.grouping (50 : Real)
          framework.individualCoefficient framework.observationalRegime) ∧
      (framework.toCoefficientUncertaintyAssessmentContext
        |>.SourceRemainsUnquantifiedAt
          .distanceScaleCalibration framework.grouping
            framework.individualCoefficient framework.observationalRegime) ∧
        ¬(framework.toCoefficientUncertaintyAssessmentContext
          |>.ExhaustiveUncertaintyAssessmentAt
            selectedCoefficientUncertaintySource framework.grouping
              (50 : Real) framework.individualCoefficient
                framework.observationalRegime) ∧
          ¬(framework.toCoefficientUncertaintyAssessmentContext
            |>.StatisticallyLicensedUncertaintyAssessmentAt
              selectedCoefficientUncertaintySource framework.grouping
                (50 : Real) framework.individualCoefficient
                  framework.observationalRegime) := by
  rcases validation with
    ⟨fit, _distinct, _individualResiduals, _individualMean,
      _individualPeculiar, _groupedResiduals, _groupedMean,
      _groupedPeculiar, _virgoObjects, _virgoCount, _virgoSubset,
      _virgoDistant, virgoInfluence, moreDistant, _additionalCount,
      _meanCheck, _velocityScope, _magnitude, _support⟩
  rcases fit with
    ⟨setup, _correlation, _equation, _selected, _equationFormula,
      _groupCount, _grouping, _individualSolution, individualReport,
      _groupedSolution, groupedReport, _adoptedReport, _intermediate,
      physicalAgreement, _calibrated⟩
  have distanceUncertainty := setup.2.2.2.2.2.2.2.2.2.2
  have compatibility := framework
    |>.reported_fit_coefficients_derive_overlapping_probable_error_bands
      individualReport groupedReport
  have individualWidth :
      framework.coefficientUncertaintyValueAt
        framework.individualCoefficient = some (50 : Real) := by
    exact individualReport.2
  have selectedSources :
      framework.toCoefficientUncertaintyAssessmentContext
        |>.SelectedSourcesAssessedAt
          selectedCoefficientUncertaintySource framework.grouping
            (50 : Real) framework.individualCoefficient
              framework.observationalRegime := by
    constructor
    · constructor
      · exact ⟨.quotedIndividualFit, trivial⟩
      · intro source selected
        cases source with
        | quotedIndividualFit =>
            exact ⟨rfl, rfl, rfl, individualReport⟩
        | sharedVirgoPeculiarMotion => exact False.elim selected
        | distanceScaleCalibration => exact False.elim selected
    · intro source selected
      cases source with
      | quotedIndividualFit =>
          exact ⟨rfl, rfl, rfl, rfl, physicalAgreement.2.1⟩
      | sharedVirgoPeculiarMotion => exact False.elim selected
      | distanceScaleCalibration => exact False.elim selected
  have scopedAssessment :
      framework.toCoefficientUncertaintyAssessmentContext
        |>.ScopedUncertaintyAssessmentAt
          selectedCoefficientUncertaintySource framework.grouping
            (50 : Real) framework.individualCoefficient
              framework.observationalRegime :=
    ⟨⟨rfl, rfl, individualReport⟩,
      ⟨rfl, rfl, rfl, individualWidth⟩,
      selectedSources,
      ⟨rfl, rfl, rfl, rfl, compatibility, physicalAgreement⟩⟩
  have openAssessment :
      framework.toCoefficientUncertaintyAssessmentContext
        |>.OpenScopedUncertaintyAssessmentAt
          selectedCoefficientUncertaintySource framework.grouping
            (50 : Real) framework.individualCoefficient
              framework.observationalRegime := by
    refine ⟨scopedAssessment, .sharedVirgoPeculiarMotion, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, virgoInfluence, moreDistant⟩
    · exact ⟨rfl, rfl, rfl, virgoInfluence, moreDistant⟩
  refine ⟨openAssessment, ?_, ?_, ?_⟩
  · exact
      ⟨⟨rfl, rfl, rfl, distanceUncertainty⟩,
        ⟨rfl, rfl, rfl, distanceUncertainty⟩⟩
  · exact framework.toCoefficientUncertaintyAssessmentContext
      |>.open_scoped_assessment_is_not_exhaustive
        selectedCoefficientUncertaintySource framework.grouping (50 : Real)
          framework.individualCoefficient framework.observationalRegime
            openAssessment
  · intro licensed
    exact licensed.2

theorem validation_establishes_open_coefficient_uncertainty_scope
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation) :
    framework.OpenCoefficientUncertaintyScope :=
  framework.validation_realizes_open_scoped_coefficient_uncertainty_assessment
    validation

def QualifiedConclusionAssessment
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedIndependentValidation →
    framework.roughlyLinearRelationEstablishedAt
        framework.velocityDistanceRelation framework.adoptedCoefficient
          framework.individualSample framework.observationalRegime ∧
      framework.relationDominatesVelocityDistributionAt
          framework.velocityDistanceRelation framework.individualSample
            framework.observationalRegime ∧
        framework.observationalUncertaintyQualifiedAt
            framework.distanceData framework.velocityData
              framework.individualSample framework.observationalRegime ∧
          framework.restrictedDistanceRangeAt
              framework.velocityDistanceRelation framework.individualSample
                framework.observationalRegime ∧
            ¬framework.exactUniversalRelationEstablishedAt
                framework.velocityDistanceRelation
                  framework.individualSample
                  framework.observationalRegime ∧
              framework.futureDataMayModifySignificanceAt
                  framework.velocityDistanceRelation
                    framework.observationalRegime ∧
                framework.detailedConsequencesPrematureAt
                  framework.velocityDistanceRelation
                    framework.observationalRegime

def EstablishedQualifiedConclusion
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedIndependentValidation ∧
    framework.roughlyLinearRelationEstablishedAt
        framework.velocityDistanceRelation framework.adoptedCoefficient
          framework.individualSample framework.observationalRegime ∧
      framework.relationDominatesVelocityDistributionAt
          framework.velocityDistanceRelation framework.individualSample
            framework.observationalRegime ∧
        framework.observationalUncertaintyQualifiedAt
            framework.distanceData framework.velocityData
              framework.individualSample framework.observationalRegime ∧
          framework.restrictedDistanceRangeAt
              framework.velocityDistanceRelation framework.individualSample
                framework.observationalRegime ∧
            ¬framework.exactUniversalRelationEstablishedAt
                framework.velocityDistanceRelation
                  framework.individualSample
                  framework.observationalRegime ∧
              framework.futureDataMayModifySignificanceAt
                  framework.velocityDistanceRelation
                    framework.observationalRegime ∧
                framework.detailedConsequencesPrematureAt
                  framework.velocityDistanceRelation
                    framework.observationalRegime

/--
Raw source premises for Hubble's qualified calibration route. The token keeps
the selected observational setup, proportional model choice, two-solution
fit, adopted-coefficient step, independent validation, and qualified
assessment without storing a shared calibration or structural explanation.
-/
def HubbleQualifiedCalibrationDerivationObtains
    (framework : NebularRelationFramework T) :
    HubbleQualifiedCalibrationDerivation -> Prop
  | .selectedSampleFitValidationAndQualifiedAssessment =>
      framework.ObservationalDataSetup ∧
        framework.ProportionalModelSelectionCalculation ∧
          framework.IndividualAndGroupedFitCalculation ∧
            framework.AdoptedCoefficientCalculation ∧
              framework.IndependentValidationCalculation ∧
                framework.QualifiedConclusionAssessment

theorem checks_establish_only_a_qualified_rough_linear_relation
    (framework : NebularRelationFramework T)
    (validation : framework.EstablishedIndependentValidation)
    (assessment : framework.QualifiedConclusionAssessment) :
    framework.EstablishedQualifiedConclusion :=
  ⟨validation, assessment validation⟩

/--
The NGC 7619 observation appears after Hubble has stated the qualified
rough relation. It is a downstream consistency check, not one of the premises
used to establish that relation.
-/
def DistantObjectConsistencyCalculation
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedQualifiedConclusion →
    framework.distantObjectConsistentWithRelationAt
      framework.distantObject framework.velocityDistanceRelation
        framework.adoptedCoefficient framework.observationalRegime

def EstablishedDistantObjectConsistency
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedQualifiedConclusion ∧
    framework.DistantObjectConsistencyCalculation ∧
      framework.distantObjectConsistentWithRelationAt
        framework.distantObject framework.velocityDistanceRelation
          framework.adoptedCoefficient framework.observationalRegime

theorem ngc_7619_check_is_consistent_with_established_rough_relation
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion)
    (calculation : framework.DistantObjectConsistencyCalculation) :
    framework.EstablishedDistantObjectConsistency :=
  ⟨conclusion, calculation, calculation conclusion⟩

/-!
Hubble, p. 173, calls the de Sitter reading an outstanding possibility while
declining to establish its consequences.  The two relations below map those
source claims without turning tentative status into falsity.
-/

def toDeSitterPossibilityStatusContext
    (framework : NebularRelationFramework T) :
    PossibilityStatusContext T.Interpretation T.Regime where
  consideredPossibleAt := fun interpretation regime =>
    framework.deSitterEffectPossibleAt
      interpretation framework.velocityDistanceRelation regime

def toDeSitterEstablishmentStatusContext
    (framework : NebularRelationFramework T) :
    EstablishmentStatusContext T.Interpretation T.Regime where
  establishedAt := fun interpretation regime =>
    framework.deSitterEffectEstablishedAt
      interpretation framework.velocityDistanceRelation regime

def CosmologicalInterpretationScope
    (framework : NebularRelationFramework T) : Prop :=
  framework.deSitterEffectPossibleAt
      framework.deSitterInterpretation framework.velocityDistanceRelation
        framework.observationalRegime ∧
    ¬framework.deSitterEffectEstablishedAt
        framework.deSitterInterpretation framework.velocityDistanceRelation
          framework.observationalRegime ∧
      framework.deSitterInterpretationUsesTwoRedshiftSourcesAt
        framework.deSitterInterpretation framework.observationalRegime

def QualifiedCosmologicalInterpretationScope
    (framework : NebularRelationFramework T) : Prop :=
  framework.EstablishedQualifiedConclusion ∧
    framework.CosmologicalInterpretationScope

theorem de_sitter_effect_remains_a_possible_interpretation
    (framework : NebularRelationFramework T)
    (possible :
      framework.deSitterEffectPossibleAt
        framework.deSitterInterpretation framework.velocityDistanceRelation
          framework.observationalRegime)
    (notEstablished :
      ¬framework.deSitterEffectEstablishedAt
        framework.deSitterInterpretation framework.velocityDistanceRelation
          framework.observationalRegime)
    (twoSources :
      framework.deSitterInterpretationUsesTwoRedshiftSourcesAt
        framework.deSitterInterpretation framework.observationalRegime) :
    framework.CosmologicalInterpretationScope :=
  ⟨possible, notEstablished, twoSources⟩

theorem de_sitter_scope_realizes_tentative_epistemic_status
    (framework : NebularRelationFramework T)
    (scope : framework.CosmologicalInterpretationScope) :
    framework.toDeSitterPossibilityStatusContext.TentativeAt
      framework.toDeSitterEstablishmentStatusContext
      framework.deSitterInterpretation framework.observationalRegime :=
  ⟨scope.1, scope.2.1⟩

theorem qualified_conclusion_and_scope_establish_cosmological_interpretation
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion)
    (scope : framework.CosmologicalInterpretationScope) :
    framework.QualifiedCosmologicalInterpretationScope :=
  ⟨conclusion, scope⟩

def CompleteScopedResult
    (framework : NebularRelationFramework T) : Prop :=
  framework.ObservationalDataSetup ∧
    framework.EstablishedProportionalFit ∧
      framework.EstablishedIndependentValidation ∧
        framework.OpenCoefficientUncertaintyScope ∧
          framework.EstablishedQualifiedConclusion ∧
            framework.EstablishedDistantObjectConsistency ∧
              framework.CosmologicalInterpretationScope

theorem independent_routes_establish_complete_hubble_1929_result
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (fit : framework.EstablishedProportionalFit)
    (validation : framework.EstablishedIndependentValidation)
    (uncertainty : framework.OpenCoefficientUncertaintyScope)
    (conclusion : framework.EstablishedQualifiedConclusion)
    (distantCheck : framework.EstablishedDistantObjectConsistency)
    (interpretation : framework.QualifiedCosmologicalInterpretationScope) :
    framework.CompleteScopedResult :=
  ⟨setup, fit, validation, uncertainty, conclusion, distantCheck,
    interpretation.2⟩

def toNebularDistanceVelocityCalibrationContext
    (framework : NebularRelationFramework T) :
    NebularDistanceVelocityCalibrationContext
      T.Description T.NebulaSample T.DistanceData T.VelocityData
        T.Relation T.Coefficient T.Regime where
  selectedDescription := framework.description
  selectedSample := framework.individualSample
  selectedDistanceData := framework.distanceData
  selectedVelocityData := framework.velocityData
  selectedRelation := framework.velocityDistanceRelation
  selectedCoefficient := framework.adoptedCoefficient
  selectedRegime := framework.observationalRegime
  descriptionValidAt := framework.descriptionValidAt
  sampleSelectedAt := framework.sampleSelectedForReliableDistancesAt
  distanceDataAssignedAt := framework.individualDistancesAssignedAt
  velocityDataAssignedAt := framework.radialVelocitiesAssignedAt
  proportionalRelationSelectedAt :=
    framework.proportionalVelocityDistanceModelSelectedAt
  coefficientCalibratedAt := framework.coefficientCalibratedAt
  observationalUncertaintyQualifiedAt :=
    framework.observationalUncertaintyQualifiedAt
  restrictedDistanceRangeAt := framework.restrictedDistanceRangeAt
  exactUniversalRelationEstablishedAt :=
    framework.exactUniversalRelationEstablishedAt
  roughlyLinearDistanceVelocityRelationAt :=
    framework.roughlyLinearRelationEstablishedAt

def sharedCalibrationModel
    (framework : NebularRelationFramework T) :
    NebularDistanceVelocityCalibrationModel
      T.Description T.NebulaSample T.DistanceData T.VelocityData
        T.Relation T.Coefficient T.Regime :=
  framework.toNebularDistanceVelocityCalibrationContext.selectedModel

theorem calibration_model_retains_paper_semantics
    (framework : NebularRelationFramework T) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.SelectedCalibrationSemanticsAt
        framework.sharedCalibrationModel :=
  rfl

theorem hubble_calibration_setup_realizes_shared_selected_setup
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.SelectedCalibrationSetupAt framework.sharedCalibrationModel :=
  by
    rcases setup with
      ⟨valid, _velocityCount, _sampleCount, sampleSelected, _zeroPoint,
        _resolved, _brightest, _cluster, distances, velocities, _errors⟩
    exact
      ⟨framework.calibration_model_retains_paper_semantics, by
        simpa [sharedCalibrationModel,
          toNebularDistanceVelocityCalibrationContext] using
          ⟨valid, sampleSelected, distances, velocities⟩⟩

def toNebularDistanceVelocityCalibrationInterpretation
    (framework : NebularRelationFramework T) :
    NebularDistanceVelocityCalibrationInterpretation
      Hubble1929Theory Hubble1929World
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Coefficient T.Regime where
  theoryUsesCalibrationModel :=
    fun theory model =>
      (framework.toNebularDistanceVelocityCalibrationContext
          |>.SelectedCalibrationSemanticsAt model) ∧
        (framework.toNebularDistanceVelocityCalibrationContext
            |>.CalibrationSetupAt model) ∧
          framework.theoryUsesSelectedCalibrationModelAt theory model
  calibrationModelRepresentsWorld :=
    fun model world =>
      (framework.toNebularDistanceVelocityCalibrationContext
          |>.SelectedCalibrationSemanticsAt model) ∧
        (framework.toNebularDistanceVelocityCalibrationContext
            |>.CalibrationSetupAt model) ∧
          framework.selectedCalibrationModelRepresentsWorldAt model world
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

theorem qualified_conclusion_makes_shared_calibration_route_applicable
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.QualifiedCalibrationRouteApplicableAt
        framework.sharedCalibrationModel := by
  rcases conclusion with
    ⟨validation, rough, _dominates, uncertainty, restricted, notExact,
      _futureData, _premature⟩
  rcases validation with
    ⟨fit, _residuals, _peculiar, _virgo, _moreData, _additionalCount,
      _meanCheck, _velocityScope, _magnitudeCheck, _checksSupport⟩
  rcases fit with
    ⟨setup, _correlation, _equation, selected, _equationFormula,
      _groupCount, _grouping, _individualSolution, _individualValue,
      _groupedSolution, _groupedValue, _adoptedValue, _intermediate,
      _physicalAgreement, calibrated, _solarData, _adoptedSolar⟩
  have selectedSetup :=
    framework.hubble_calibration_setup_realizes_shared_selected_setup setup
  let shared := framework.toNebularDistanceVelocityCalibrationContext
  have sharedCalibration :
      shared.ProportionalCalibrationCalculationAt
        framework.sharedCalibrationModel := by
    intro _
    simpa [shared, sharedCalibrationModel,
      toNebularDistanceVelocityCalibrationContext] using
      ⟨selected, calibrated⟩
  have sharedScope :
      shared.ScopeAssessmentCalculationAt
        framework.sharedCalibrationModel := by
    intro _
    simpa [shared, sharedCalibrationModel,
      toNebularDistanceVelocityCalibrationContext] using
      ⟨uncertainty, restricted, notExact⟩
  have sharedInterpretation :
      shared.QualifiedRelationInterpretationAt
        framework.sharedCalibrationModel := by
    intro _ _ _ _ _ _
    simpa [shared, sharedCalibrationModel,
      toNebularDistanceVelocityCalibrationContext] using rough
  exact
    shared.setup_calculations_and_interpretation_make_route_applicable
      selectedSetup.1 selectedSetup.2 sharedCalibration sharedScope
        sharedInterpretation

/--
Hubble's raw setup, source-ordered model/fit/adoption calculations, validation,
and qualified assessment construct the shared calibration route before a shared
endpoint is packaged.
-/
theorem hubble_source_inputs_make_shared_calibration_route_applicable
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (modelCalculation : framework.ProportionalModelSelectionCalculation)
    (fitCalculation : framework.IndividualAndGroupedFitCalculation)
    (adoptionCalculation : framework.AdoptedCoefficientCalculation)
    (validationCalculation : framework.IndependentValidationCalculation)
    (assessment : framework.QualifiedConclusionAssessment) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.QualifiedCalibrationRouteApplicableAt
        framework.sharedCalibrationModel := by
  have fit :=
    framework
      |>.source_ordered_model_fits_and_adoption_calibrate_distance_coefficient
        setup modelCalculation fitCalculation adoptionCalculation
  have validation :=
    framework.residual_and_independent_checks_support_the_fitted_relation
      fit validationCalculation
  have conclusion :=
    framework.checks_establish_only_a_qualified_rough_linear_relation
      validation assessment
  exact
    framework.qualified_conclusion_makes_shared_calibration_route_applicable
      conclusion

/--
The raw Hubble calibration route structurally explains the selected qualified
rough relation without consuming an established shared calibration.
-/
theorem
    hubble_source_inputs_realize_structural_qualified_calibration_explanation
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (modelCalculation : framework.ProportionalModelSelectionCalculation)
    (fitCalculation : framework.IndividualAndGroupedFitCalculation)
    (adoptionCalculation : framework.AdoptedCoefficientCalculation)
    (validationCalculation : framework.IndependentValidationCalculation)
    (assessment : framework.QualifiedConclusionAssessment) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        framework.sharedCalibrationModel :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.applicable_route_realizes_structural_qualified_distance_velocity_calibration_explanation
      (framework
        |>.hubble_source_inputs_make_shared_calibration_route_applicable
          setup modelCalculation fitCalculation adoptionCalculation
            validationCalculation assessment)

/--
The typed Hubble source reconstructs the raw calibration route rather than
storing a completed shared calibration or ordinary explanation.
-/
theorem
    hubble_source_derivation_makes_shared_calibration_route_applicable
    (framework : NebularRelationFramework T)
    (source :
      framework.HubbleQualifiedCalibrationDerivationObtains
        .selectedSampleFitValidationAndQualifiedAssessment) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.QualifiedCalibrationRouteApplicableAt
        framework.sharedCalibrationModel := by
  rcases source with
    ⟨setup, modelCalculation, fitCalculation, adoptionCalculation,
      validationCalculation, assessment⟩
  exact
    framework
      |>.hubble_source_inputs_make_shared_calibration_route_applicable
        setup modelCalculation fitCalculation adoptionCalculation
          validationCalculation assessment

/--
The typed Hubble route realizes source-sensitive explanation of the qualified
rough relation without identifying its sample/fit logic with Lemaitre's
redshift calibration.
-/
theorem
    hubble_source_inputs_realize_source_structural_qualified_calibration_explanation
    (framework : NebularRelationFramework T)
    (source :
      framework.HubbleQualifiedCalibrationDerivationObtains
        .selectedSampleFitValidationAndQualifiedAssessment) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        framework.sharedCalibrationModel
        .selectedSampleFitValidationAndQualifiedAssessment
        framework.HubbleQualifiedCalibrationDerivationObtains := by
  apply
    framework.toNebularDistanceVelocityCalibrationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_qualified_distance_velocity_calibration_explanation
        framework.sharedCalibrationModel
        .selectedSampleFitValidationAndQualifiedAssessment
        framework.HubbleQualifiedCalibrationDerivationObtains
  · exact source
  · exact
      framework
        |>.hubble_source_derivation_makes_shared_calibration_route_applicable
          source

theorem qualified_conclusion_realizes_shared_calibration
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.EstablishedQualifiedDistanceVelocityCalibrationAt
        framework.sharedCalibrationModel :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.applicable_route_establishes_qualified_distance_velocity_calibration
      (framework
        |>.qualified_conclusion_makes_shared_calibration_route_applicable
          conclusion)

theorem qualified_conclusion_exhibits_nonvacuous_shared_calibration
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion) :
    framework.sharedCalibrationModel
      |>.NonvacuousQualifiedDistanceVelocityCalibrationAt :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.established_calibration_exhibits_nonvacuous_qualified_distance_velocity_calibration
      (framework
        |>.qualified_conclusion_realizes_shared_calibration conclusion)

/-
Source: journal pp. 168-171. The selected 24-nebula sample and its assigned
distances and radial velocities support Hubble's qualified proportional
relation only after the fit, uncertainty and distance-range assessment,
nonuniversality qualification, and rough-relation conclusion.
-/
theorem qualified_conclusion_supports_shared_relation_model
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion) :
    framework.sharedCalibrationModel.toModelEvidenceContext.SupportsModel
      framework.sharedCalibrationModel.selectedCalibrationEvidence
        framework.sharedCalibrationModel.selectedQualifiedRelationModel
          framework.sharedCalibrationModel.regime :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.established_calibration_supports_selected_relation_model
      (framework.qualified_conclusion_realizes_shared_calibration conclusion)

theorem qualified_conclusion_realizes_every_shared_claim
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion) :
    ∀ claim,
      framework.toNebularDistanceVelocityCalibrationContext
        |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.established_calibration_realizes_every_shared_claim
      framework.sharedCalibrationModel
        (framework
          |>.qualified_conclusion_realizes_shared_calibration conclusion)

/--
Hubble's calibration model is grounded by the selected 24-nebula sample and
its assigned distances and radial velocities on journal pp. 168-170, before
the proportional fit, validation, or qualified rough-relation conclusion.
-/
theorem hubble_calibration_model_inputs_establish_theory_model_grounding
    (framework : NebularRelationFramework T)
    (setup : framework.ObservationalDataSetup)
    (theoryUse :
      framework.theoryUsesSelectedCalibrationModelAt
        .empiricalNebularKinematics framework.sharedCalibrationModel)
    (worldRepresentation :
      framework.selectedCalibrationModelRepresentsWorldAt
        framework.sharedCalibrationModel .observedExtraGalacticNebulae)
    (theoryTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .empiricalNebularKinematics
              framework.sharedCalibrationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.worldRealizesSharedClaimAt
            .observedExtraGalacticNebulae
              framework.sharedCalibrationModel claim) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.TheoryModelGroundingAt
        framework.toNebularDistanceVelocityCalibrationInterpretation
          .empiricalNebularKinematics .observedExtraGalacticNebulae
            framework.sharedCalibrationModel := by
  have selectedSetup :=
    framework.hubble_calibration_setup_realizes_shared_selected_setup setup
  have interpretedTheoryUse :
      framework.toNebularDistanceVelocityCalibrationInterpretation
        |>.theoryUsesCalibrationModel
          .empiricalNebularKinematics framework.sharedCalibrationModel :=
    ⟨selectedSetup.1, selectedSetup.2, theoryUse⟩
  have interpretedWorldRepresentation :
      framework.toNebularDistanceVelocityCalibrationInterpretation
        |>.calibrationModelRepresentsWorld
          framework.sharedCalibrationModel .observedExtraGalacticNebulae :=
    ⟨selectedSetup.1, selectedSetup.2, worldRepresentation⟩
  exact
    framework.toNebularDistanceVelocityCalibrationContext
      |>.theory_model_inputs_establish_grounding
        framework.toNebularDistanceVelocityCalibrationInterpretation
          .empiricalNebularKinematics .observedExtraGalacticNebulae
            framework.sharedCalibrationModel selectedSetup interpretedTheoryUse
              interpretedWorldRepresentation theoryTransfer worldTransfer

theorem qualified_conclusion_establishes_grounded_shared_calibration
    (framework : NebularRelationFramework T)
    (conclusion : framework.EstablishedQualifiedConclusion)
    (theoryUse :
      framework.theoryUsesSelectedCalibrationModelAt
        .empiricalNebularKinematics framework.sharedCalibrationModel)
    (worldRepresentation :
      framework.selectedCalibrationModelRepresentsWorldAt
        framework.sharedCalibrationModel .observedExtraGalacticNebulae)
    (theoryTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .empiricalNebularKinematics
              framework.sharedCalibrationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.worldRealizesSharedClaimAt
            .observedExtraGalacticNebulae
              framework.sharedCalibrationModel claim) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.TheoryModelGroundedQualifiedCalibrationAt
        framework.toNebularDistanceVelocityCalibrationInterpretation
          .empiricalNebularKinematics .observedExtraGalacticNebulae
            framework.sharedCalibrationModel := by
  have established :=
    framework.qualified_conclusion_realizes_shared_calibration conclusion
  have setup : framework.ObservationalDataSetup := conclusion.1.1.1
  exact
    framework.toNebularDistanceVelocityCalibrationContext
      |>.established_calibration_and_grounding_establish_grounded_result
        framework.toNebularDistanceVelocityCalibrationInterpretation
          established
            (framework
              |>.hubble_calibration_model_inputs_establish_theory_model_grounding
                setup theoryUse worldRepresentation
                  theoryTransfer worldTransfer)

theorem grounded_hubble_calibration_transfers_every_shared_claim
    (framework : NebularRelationFramework T)
    (grounded :
      framework.toNebularDistanceVelocityCalibrationContext
        |>.TheoryModelGroundedQualifiedCalibrationAt
          framework.toNebularDistanceVelocityCalibrationInterpretation
            .empiricalNebularKinematics .observedExtraGalacticNebulae
              framework.sharedCalibrationModel) :
    ∀ claim,
      (framework.toNebularDistanceVelocityCalibrationContext
        |>.toTheoryModelContext
          framework.toNebularDistanceVelocityCalibrationInterpretation
        |>.theoryEntails
          (NebularDistanceVelocityCalibrationContext.calibrationTheoryAt
            Hubble1929Theory.empiricalNebularKinematics
              framework.sharedCalibrationModel)
          claim ()) ∧
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.toTheoryModelContext
            framework.toNebularDistanceVelocityCalibrationInterpretation
          |>.trueIn
            (NebularDistanceVelocityCalibrationContext.calibrationWorldAt
              Hubble1929World.observedExtraGalacticNebulae
                framework.sharedCalibrationModel)
            claim ()) :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.grounded_calibration_transfers_every_claim_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedLowVelocityDistanceEffectReadout where
  observedVelocityKilometersPerSecond : Real
  solarReflexKilometersPerSecond : Real
  distanceEffectKilometersPerSecond : Real

def ReducedLowVelocityDistanceEffectReadout.velocityReadout
    (readout : ReducedLowVelocityDistanceEffectReadout) : RadialVelocityReadout :=
  ⟨readout.observedVelocityKilometersPerSecond, readout.solarReflexKilometersPerSecond,
    readout.distanceEffectKilometersPerSecond⟩

def ReducedLowVelocityDistanceEffectReadout.HasSmallObservedVelocityAt
    (readout : ReducedLowVelocityDistanceEffectReadout) : Prop :=
  0 < readout.distanceEffectKilometersPerSecond ∧
    |readout.observedVelocityKilometersPerSecond| <
      readout.distanceEffectKilometersPerSecond

def ReducedLowVelocityDistanceEffectReadout.HasDominantPeculiarMotionAt
    (readout : ReducedLowVelocityDistanceEffectReadout) : Prop :=
  readout.distanceEffectKilometersPerSecond <
    |readout.velocityReadout.peculiar|

def positiveLowVelocityWithoutDominantPeculiarMotion :
    ReducedLowVelocityDistanceEffectReadout where
  observedVelocityKilometersPerSecond := 1
  solarReflexKilometersPerSecond := 0
  distanceEffectKilometersPerSecond := 2

theorem small_unsigned_velocity_does_not_supply_dominant_peculiar_motion :
    ReducedLowVelocityDistanceEffectReadout.HasSmallObservedVelocityAt
        positiveLowVelocityWithoutDominantPeculiarMotion ∧
      ¬ReducedLowVelocityDistanceEffectReadout.HasDominantPeculiarMotionAt
        positiveLowVelocityWithoutDominantPeculiarMotion := by
  norm_num [ReducedLowVelocityDistanceEffectReadout.HasSmallObservedVelocityAt,
    ReducedLowVelocityDistanceEffectReadout.HasDominantPeculiarMotionAt,
    ReducedLowVelocityDistanceEffectReadout.velocityReadout,
    RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected,
    positiveLowVelocityWithoutDominantPeculiarMotion]

/-- The original Table 2 velocities, with a constructed K*r=40 diagnostic.
This is not an astronomical distance determination of NGC 404. -/
def negativeVelocityWithZeroPeculiarMotion : ReducedLowVelocityDistanceEffectReadout where
  observedVelocityKilometersPerSecond := -25
  solarReflexKilometersPerSecond := -65
  distanceEffectKilometersPerSecond := 40

theorem negative_tabulated_velocity_does_not_force_a_nonzero_peculiar_motion :
    (negativeVelocityWithZeroPeculiarMotion.HasSmallObservedVelocityAt ∧
      negativeVelocityWithZeroPeculiarMotion.observedVelocityKilometersPerSecond = -25 ∧
      negativeVelocityWithZeroPeculiarMotion.solarReflexKilometersPerSecond = -65) ∧
      ¬(negativeVelocityWithZeroPeculiarMotion.velocityReadout.peculiar ≠ 0) := by
  dsimp [negativeVelocityWithZeroPeculiarMotion,
    ReducedLowVelocityDistanceEffectReadout.HasSmallObservedVelocityAt,
    ReducedLowVelocityDistanceEffectReadout.velocityReadout,
    RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  norm_num

def ngc404RelativeDistanceDiagnostic : RadialVelocityReadout := ⟨-25, -65, 400⟩

theorem corrected_relative_smallness_does_not_make_peculiar_motion_exceed_the_distance_effect :
    ngc404RelativeDistanceDiagnostic.RelativeSmallnessAt (1 / 10) ∧
      ¬(ngc404RelativeDistanceDiagnostic.distanceEffect < |ngc404RelativeDistanceDiagnostic.peculiar|) := by
  dsimp [ngc404RelativeDistanceDiagnostic, RadialVelocityReadout.RelativeSmallnessAt,
    RadialVelocityReadout.corrected, RadialVelocityReadout.peculiar]
  norm_num

theorem the_ngc_404_diagnostic_has_a_computed_comparable_negative_residual :
    ngc404RelativeDistanceDiagnostic.corrected = 40 ∧
      ngc404RelativeDistanceDiagnostic.peculiar = -360 ∧
      ngc404RelativeDistanceDiagnostic.ComparablePeculiarMotionAt (1 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ngc404RelativeDistanceDiagnostic, RadialVelocityReadout.corrected]
    norm_num
  · dsimp [ngc404RelativeDistanceDiagnostic, RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
    norm_num
  · exact ngc404RelativeDistanceDiagnostic
      |>.relative_smallness_of_corrected_velocity_bounds_the_peculiar_motion _
        corrected_relative_smallness_does_not_make_peculiar_motion_exceed_the_distance_effect.1

def ngc278TableTwoReadout : RadialVelocityReadout := ⟨650, -110, 760⟩

theorem table_two_velocity_distance_uses_subtraction_of_the_solar_reflex :
    (ngc278TableTwoReadout.corrected / 500 = 38 / 25 ∧
      ngc278TableTwoReadout.EquationOfConditionAt 0) ∧
      ¬((ngc278TableTwoReadout.observed + ngc278TableTwoReadout.solarReflex) / 500 = 38 / 25) := by
  dsimp [ngc278TableTwoReadout, RadialVelocityReadout.corrected,
    RadialVelocityReadout.EquationOfConditionAt]
  norm_num

noncomputable def individualReflexDiagnostic : RadialVelocityReadout :=
  ⟨450, individualSolarReflexReport.atDirection 0 0, 500⟩

noncomputable def groupedReflexDiagnostic : RadialVelocityReadout :=
  ⟨450, groupedSolarReflexReport.atDirection 0 0, 500⟩

theorem one_distance_coefficient_does_not_identify_two_solar_corrected_residuals :
    (individualReflexDiagnostic.observed = groupedReflexDiagnostic.observed ∧
      individualReflexDiagnostic.distanceEffect = groupedReflexDiagnostic.distanceEffect) ∧
      ¬(individualReflexDiagnostic.peculiar = groupedReflexDiagnostic.peculiar) := by
  dsimp [individualReflexDiagnostic, groupedReflexDiagnostic,
    SolarReflexReadout.atDirection, individualSolarReflexReport, groupedSolarReflexReport,
    RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  norm_num

theorem the_two_cartesian_solar_reports_give_different_equatorial_corrections :
    individualReflexDiagnostic.solarReflex = -65 ∧ groupedReflexDiagnostic.solarReflex = 3 ∧
      individualReflexDiagnostic.peculiar = 15 ∧ groupedReflexDiagnostic.peculiar = -53 := by
  dsimp [individualReflexDiagnostic, groupedReflexDiagnostic,
    SolarReflexReadout.atDirection, individualSolarReflexReport, groupedSolarReflexReport,
    RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  norm_num

def ExactCartesianPolarSpeedAgreementAt (solar : SolarReflexReadout) (apex : SolarApexReport) : Prop :=
  solar.x ^ 2 + solar.y ^ 2 + solar.z ^ 2 = apex.speedKilometersPerSecond ^ 2

/-- Preserve the printed p. 170 central values without silently repairing
them or treating all reported coordinate systems as jointly exact. -/
theorem the_grouped_cartesian_and_polar_reports_are_not_jointly_exact :
    (groupedSolarReflexReport.x = 3 ∧ groupedSolarReflexReport.y = 230 ∧
      groupedSolarReflexReport.z = -133 ∧ groupedSolarApexReport.speedKilometersPerSecond = 247) ∧
      ¬ExactCartesianPolarSpeedAgreementAt groupedSolarReflexReport groupedSolarApexReport := by
  norm_num [groupedSolarReflexReport, groupedSolarApexReport, ExactCartesianPolarSpeedAgreementAt]

theorem the_individual_cartesian_and_polar_reports_are_not_jointly_exact :
    (individualSolarReflexReport.x = -65 ∧ individualSolarReflexReport.y = 226 ∧
      individualSolarReflexReport.z = -195 ∧ individualSolarApexReport.speedKilometersPerSecond = 306) ∧
      ¬ExactCartesianPolarSpeedAgreementAt individualSolarReflexReport individualSolarApexReport := by
  norm_num [individualSolarReflexReport, individualSolarApexReport, ExactCartesianPolarSpeedAgreementAt]

def shiftedObservedVelocityOnly : RadialVelocityReadout :=
  { ngc404RelativeDistanceDiagnostic with observed := ngc404RelativeDistanceDiagnostic.observed - 10 }

theorem changing_only_observed_velocity_does_not_preserve_the_peculiar_motion :
    (shiftedObservedVelocityOnly.observed = (ngc404RelativeDistanceDiagnostic.changeObserver 10).observed ∧
      shiftedObservedVelocityOnly.distanceEffect = ngc404RelativeDistanceDiagnostic.distanceEffect) ∧
      ¬(shiftedObservedVelocityOnly.peculiar = (ngc404RelativeDistanceDiagnostic.changeObserver 10).peculiar) := by
  dsimp [shiftedObservedVelocityOnly, ngc404RelativeDistanceDiagnostic,
    RadialVelocityReadout.changeObserver, RadialVelocityReadout.peculiar, RadialVelocityReadout.corrected]
  norm_num

structure ReducedVirgoClusterDistanceReadout where
  selectedObjectIndex : Nat
  comparisonObjectIndex : Nat
  virgoMemberIndices : Finset Nat
  parentMemberIndices : Finset Nat
  selectedDistanceMillionParsec : Real
  comparisonDistanceMillionParsec : Real

def ReducedVirgoClusterDistanceReadout.HasInhabitedVirgoSubsetAt
    (readout : ReducedVirgoClusterDistanceReadout) : Prop :=
  readout.selectedObjectIndex ∈ readout.virgoMemberIndices ∧
    readout.selectedObjectIndex ∈ readout.parentMemberIndices ∧
      readout.selectedDistanceMillionParsec = 2

def ReducedVirgoClusterDistanceReadout.HasFarthestVirgoAssignmentAt
    (readout : ReducedVirgoClusterDistanceReadout) : Prop :=
  readout.comparisonObjectIndex ∈ readout.parentMemberIndices →
    readout.comparisonDistanceMillionParsec ≤
      readout.selectedDistanceMillionParsec

def correctlyAssignedVirgoSubsetWithMoreDistantParent :
    ReducedVirgoClusterDistanceReadout where
  selectedObjectIndex := 0
  comparisonObjectIndex := 1
  virgoMemberIndices := {0}
  parentMemberIndices := {0, 1}
  selectedDistanceMillionParsec := 2
  comparisonDistanceMillionParsec := 3

theorem two_megaparsec_virgo_subset_does_not_imply_farthest_parent_members :
    ReducedVirgoClusterDistanceReadout.HasInhabitedVirgoSubsetAt
        correctlyAssignedVirgoSubsetWithMoreDistantParent ∧
      ¬ReducedVirgoClusterDistanceReadout.HasFarthestVirgoAssignmentAt
        correctlyAssignedVirgoSubsetWithMoreDistantParent := by
  norm_num [ReducedVirgoClusterDistanceReadout.HasInhabitedVirgoSubsetAt,
    ReducedVirgoClusterDistanceReadout.HasFarthestVirgoAssignmentAt,
    correctlyAssignedVirgoSubsetWithMoreDistantParent]

/--
A finite readout of Hubble's residual-aware p. 170 equation of condition.
The name-only countermodel below keeps the physical slots visible instead of
replacing the equation by a truth-status field.
-/
structure ReducedEquationOfConditionReadout where
  distanceMillionParsec : Real
  coefficient : Real
  solarMotionXKilometersPerSecond : Real
  solarMotionYKilometersPerSecond : Real
  solarMotionZKilometersPerSecond : Real
  rightAscensionRadian : Real
  declinationRadian : Real
  residualKilometersPerSecond : Real
  radialVelocityKilometersPerSecond : Real

def hasNamedDistanceWeightedSolarMotionModel
    (readout : ReducedEquationOfConditionReadout) : Prop :=
  0 < readout.distanceMillionParsec

def retainsResidualAwareEquationOfCondition
    (readout : ReducedEquationOfConditionReadout) : Prop :=
  readout.distanceMillionParsec * readout.coefficient +
        readout.solarMotionXKilometersPerSecond *
          Real.cos readout.rightAscensionRadian *
            Real.cos readout.declinationRadian +
      readout.solarMotionYKilometersPerSecond *
        Real.sin readout.rightAscensionRadian *
          Real.cos readout.declinationRadian +
    readout.solarMotionZKilometersPerSecond *
      Real.sin readout.declinationRadian +
    readout.residualKilometersPerSecond =
    readout.radialVelocityKilometersPerSecond

def wrongNamedDistanceWeightedSolarMotionModel :
    ReducedEquationOfConditionReadout where
  distanceMillionParsec := 1
  coefficient := 0
  solarMotionXKilometersPerSecond := 0
  solarMotionYKilometersPerSecond := 0
  solarMotionZKilometersPerSecond := 0
  rightAscensionRadian := 0
  declinationRadian := 0
  residualKilometersPerSecond := 0
  radialVelocityKilometersPerSecond := 1

/--
Naming a distance-weighted solar-motion model does not retain Hubble's
residual-aware equation of condition. The fit relation must carry the
displayed value-level equality separately.
-/
theorem named_distance_weighted_model_does_not_supply_residual_aware_equation_of_condition :
    hasNamedDistanceWeightedSolarMotionModel
        wrongNamedDistanceWeightedSolarMotionModel ∧
      ¬retainsResidualAwareEquationOfCondition
        wrongNamedDistanceWeightedSolarMotionModel := by
  constructor
  · norm_num [hasNamedDistanceWeightedSolarMotionModel,
      wrongNamedDistanceWeightedSolarMotionModel]
  · intro equation
    norm_num [retainsResidualAwareEquationOfCondition,
      wrongNamedDistanceWeightedSolarMotionModel] at equation

theorem central_coefficient_value_does_not_supply_reported_uncertainty :
    ∃ (centralValue : Real) (uncertainty : Option Real),
      centralValue = 465 ∧
        uncertainty ≠ some 50 := by
  exact ⟨465, none, rfl, by simp⟩

/-- Numerical evidence and scope, without stored proofs or truth-status flags. -/
structure ReducedObservationalEvidenceReadout where
  selectedNebulaCount : Nat
  selectedGroupCount : Nat
  assignedDistanceMillionParsec : Real
  assignedRadialVelocityKilometersPerSecond : Real
  distanceWeightedModelResidual : Real
  individualCoefficient : Real
  individualUncertainty : Real
  groupedCoefficient : Real
  groupedUncertainty : Real
  adoptedCoefficient : Real
  individualResidualMean : Real
  groupedResidualMean : Real
  selectedDistanceLimitMillionParsec : Real
  relationResidualAt : Real → Real
  atomicSpectralDisplacement : Real
  materialScatteringDisplacement : Real
  deSitterPredictionResidual : Real
  distantInferredMillionParsec : Real
  distantIndependentMillionParsec : Real
  virgoFitPerturbation : Real
  virgoObjectCount : Nat
  additionalSampleCount : Nat
  additionalMeanDistanceMillionParsec : Real
  additionalMeanVelocityKilometersPerSecond : Real
  lowVelocityExclusionCount : Nat
  lowVelocityReadout : RadialVelocityReadout
  lowVelocityRelativeTolerance : Real

def HasAssignedDistancesAndVelocities
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.selectedNebulaCount = 24 ∧
    0 < readout.assignedDistanceMillionParsec ∧
    0 < readout.assignedRadialVelocityKilometersPerSecond

def HasDistanceWeightedModel
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  0 < readout.assignedDistanceMillionParsec ∧
    readout.distanceWeightedModelResidual = 0

def HasTwoReportedSolutions
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.selectedNebulaCount = 24 ∧
    readout.selectedGroupCount = 9 ∧
    readout.individualCoefficient = 465 ∧
    readout.individualUncertainty = 50 ∧
    readout.groupedCoefficient = 513 ∧
    readout.groupedUncertainty = 60

def QuotedReadoutProbableErrorBandAt
    (centralValue width candidate : Real) : Prop :=
  0 < width ∧
    centralValue - width ≤ candidate ∧
      candidate ≤ centralValue + width

def HasOverlappingQuotedProbableErrorBands
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  HasTwoReportedSolutions readout ∧
    ∃ first second : Real,
      first ≠ second ∧
        QuotedReadoutProbableErrorBandAt
            readout.individualCoefficient readout.individualUncertainty first ∧
          QuotedReadoutProbableErrorBandAt
              readout.groupedCoefficient readout.groupedUncertainty first ∧
            QuotedReadoutProbableErrorBandAt
                readout.individualCoefficient readout.individualUncertainty
                  second ∧
              QuotedReadoutProbableErrorBandAt
                readout.groupedCoefficient readout.groupedUncertainty second

def HasUniquelySelectedCompatibleCoefficient
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  ∃ candidate : Real,
    QuotedReadoutProbableErrorBandAt
        readout.individualCoefficient readout.individualUncertainty candidate ∧
      QuotedReadoutProbableErrorBandAt
          readout.groupedCoefficient readout.groupedUncertainty candidate ∧
        ∀ other : Real,
          QuotedReadoutProbableErrorBandAt
              readout.individualCoefficient readout.individualUncertainty
                other →
            QuotedReadoutProbableErrorBandAt
                readout.groupedCoefficient readout.groupedUncertainty other →
              other = candidate

def HasAdoptedRoundCalibration
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.adoptedCoefficient = 500

def HasReportedProportionalFit
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  HasTwoReportedSolutions readout ∧
    HasAdoptedRoundCalibration readout

def HasRoughRestrictedRelation
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  0 < readout.selectedDistanceLimitMillionParsec ∧
    readout.individualCoefficient = 465 ∧
    readout.groupedCoefficient = 513 ∧
    readout.individualResidualMean = 150 ∧
    readout.groupedResidualMean = 110

def HasExactUniversalLaw
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  ∀ distance : Real, 0 < distance → readout.relationResidualAt distance = 0

def HasPossibleDeSitterEffect
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.atomicSpectralDisplacement ≠ 0 ∧
    readout.materialScatteringDisplacement ≠ 0

def HasEstablishedDeSitterExplanation
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.deSitterPredictionResidual = 0

def HasIndependentConsistencyChecks
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.additionalSampleCount = 22 ∧
    readout.additionalMeanDistanceMillionParsec = 7 / 5 ∧
    readout.additionalMeanVelocityKilometersPerSecond = 745 ∧
    readout.individualResidualMean = 150 ∧
    readout.groupedResidualMean = 110

def HasEliminatedFitUncertainty
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.individualUncertainty = 0 ∧
    readout.groupedUncertainty = 0

def HasDistantObjectConsistency
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  0 < readout.distantInferredMillionParsec ∧
    0 < readout.distantIndependentMillionParsec ∧
    |readout.distantInferredMillionParsec -
      readout.distantIndependentMillionParsec| < 1

def HasIndividualPeculiarMotion
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.individualResidualMean = 150

def HasGroupedPeculiarMotion
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.groupedResidualMean = 110

def HasVirgoInfluence
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  0 < readout.virgoFitPerturbation

def HasFourObjectMostDistantScope
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.virgoObjectCount = 4

def HasTwentyTwoObjectMeanCheck
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.additionalSampleCount = 22 ∧
    readout.additionalMeanDistanceMillionParsec = 7 / 5 ∧
    readout.additionalMeanVelocityKilometersPerSecond = 745

def HasLowVelocityExclusionScope
    (readout : ReducedObservationalEvidenceReadout) : Prop :=
  readout.lowVelocityExclusionCount = 1 ∧
    readout.lowVelocityReadout.RelativeSmallnessAt readout.lowVelocityRelativeTolerance ∧
      readout.lowVelocityReadout.ComparablePeculiarMotionAt readout.lowVelocityRelativeTolerance

/-- Assigned observations can retain independent checks without fitting them. -/
noncomputable def assignedButUnfittedEvidenceReadout :
    ReducedObservationalEvidenceReadout where
  selectedNebulaCount := 24
  selectedGroupCount := 9
  assignedDistanceMillionParsec := 1
  assignedRadialVelocityKilometersPerSecond := 465
  distanceWeightedModelResidual := 0
  individualCoefficient := 0
  individualUncertainty := 50
  groupedCoefficient := 513
  groupedUncertainty := 60
  adoptedCoefficient := 0
  individualResidualMean := 150
  groupedResidualMean := 0
  selectedDistanceLimitMillionParsec := 2
  relationResidualAt := fun _distance => 1
  atomicSpectralDisplacement := 1
  materialScatteringDisplacement := 1
  deSitterPredictionResidual := 1
  distantInferredMillionParsec := 39 / 5
  distantIndependentMillionParsec := 7
  virgoFitPerturbation := 1
  virgoObjectCount := 0
  additionalSampleCount := 22
  additionalMeanDistanceMillionParsec := 7 / 5
  additionalMeanVelocityKilometersPerSecond := 745
  lowVelocityExclusionCount := 0
  lowVelocityReadout := ⟨-25, -65, 400⟩
  lowVelocityRelativeTolerance := 1 / 10

/-- The two printed fits and residual scales still do not choose 500. -/
noncomputable def reportedButUnadoptedEvidenceReadout :
    ReducedObservationalEvidenceReadout :=
  { assignedButUnfittedEvidenceReadout with
    individualCoefficient := 465
    groupedResidualMean := 110 }

theorem assigning_distances_and_velocities_does_not_fit_a_relation :
    HasAssignedDistancesAndVelocities assignedButUnfittedEvidenceReadout ∧
      ¬HasReportedProportionalFit assignedButUnfittedEvidenceReadout := by
  constructor
  · norm_num [HasAssignedDistancesAndVelocities,
      assignedButUnfittedEvidenceReadout]
  · intro fit
    norm_num [HasReportedProportionalFit, HasTwoReportedSolutions,
      assignedButUnfittedEvidenceReadout] at fit

theorem distance_weighted_model_does_not_supply_two_reported_solutions :
    HasDistanceWeightedModel assignedButUnfittedEvidenceReadout ∧
      ¬HasTwoReportedSolutions assignedButUnfittedEvidenceReadout := by
  constructor
  · norm_num [HasDistanceWeightedModel, assignedButUnfittedEvidenceReadout]
  · intro fits
    norm_num [HasTwoReportedSolutions, assignedButUnfittedEvidenceReadout] at fits

theorem two_reported_solutions_do_not_supply_adopted_round_calibration :
    HasTwoReportedSolutions reportedButUnadoptedEvidenceReadout ∧
      ¬HasAdoptedRoundCalibration reportedButUnadoptedEvidenceReadout := by
  constructor
  · norm_num [HasTwoReportedSolutions, reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout]
  · intro adoption
    norm_num [HasAdoptedRoundCalibration, reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout] at adoption

theorem overlapping_reported_probable_error_bands_do_not_select_a_unique_coefficient :
    HasOverlappingQuotedProbableErrorBands
        reportedButUnadoptedEvidenceReadout ∧
      ¬HasUniquelySelectedCompatibleCoefficient
        reportedButUnadoptedEvidenceReadout := by
  have individual475 :
      QuotedReadoutProbableErrorBandAt
        reportedButUnadoptedEvidenceReadout.individualCoefficient
          reportedButUnadoptedEvidenceReadout.individualUncertainty 475 := by
    change
      (0 : Real) < 50 ∧
        (465 : Real) - 50 ≤ 475 ∧ (475 : Real) ≤ 465 + 50
    norm_num
  have grouped475 :
      QuotedReadoutProbableErrorBandAt
        reportedButUnadoptedEvidenceReadout.groupedCoefficient
          reportedButUnadoptedEvidenceReadout.groupedUncertainty 475 := by
    change
      (0 : Real) < 60 ∧
        (513 : Real) - 60 ≤ 475 ∧ (475 : Real) ≤ 513 + 60
    norm_num
  have individual500 :
      QuotedReadoutProbableErrorBandAt
        reportedButUnadoptedEvidenceReadout.individualCoefficient
          reportedButUnadoptedEvidenceReadout.individualUncertainty 500 := by
    change
      (0 : Real) < 50 ∧
        (465 : Real) - 50 ≤ 500 ∧ (500 : Real) ≤ 465 + 50
    norm_num
  have grouped500 :
      QuotedReadoutProbableErrorBandAt
        reportedButUnadoptedEvidenceReadout.groupedCoefficient
          reportedButUnadoptedEvidenceReadout.groupedUncertainty 500 := by
    change
      (0 : Real) < 60 ∧
        (513 : Real) - 60 ≤ 500 ∧ (500 : Real) ≤ 513 + 60
    norm_num
  constructor
  · exact
      ⟨two_reported_solutions_do_not_supply_adopted_round_calibration.1,
        475, 500, by norm_num, individual475, grouped475,
        individual500, grouped500⟩
  · rintro ⟨candidate, _individual, _grouped, unique⟩
    have first : (475 : Real) = candidate :=
      unique 475 individual475 grouped475
    have second : (500 : Real) = candidate :=
      unique 500 individual500 grouped500
    have impossible : (475 : Real) = 500 := first.trans second.symm
    norm_num at impossible

theorem a_rough_restricted_relation_is_not_an_exact_universal_law :
    HasRoughRestrictedRelation reportedButUnadoptedEvidenceReadout ∧
      ¬HasExactUniversalLaw reportedButUnadoptedEvidenceReadout := by
  constructor
  · norm_num [HasRoughRestrictedRelation, reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout]
  · intro exactLaw
    have residual := exactLaw 1 (by norm_num)
    norm_num [reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout] at residual

theorem a_possible_de_sitter_effect_is_not_an_established_explanation :
    HasPossibleDeSitterEffect reportedButUnadoptedEvidenceReadout ∧
      ¬HasEstablishedDeSitterExplanation
        reportedButUnadoptedEvidenceReadout := by
  constructor
  · norm_num [HasPossibleDeSitterEffect, reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout]
  · intro explanation
    norm_num [HasEstablishedDeSitterExplanation,
      reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout] at explanation

theorem independent_consistency_checks_do_not_eliminate_uncertainty :
    HasIndependentConsistencyChecks reportedButUnadoptedEvidenceReadout ∧
      ¬HasEliminatedFitUncertainty reportedButUnadoptedEvidenceReadout := by
  constructor
  · norm_num [HasIndependentConsistencyChecks,
      reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout]
  · intro exactUncertainty
    norm_num [HasEliminatedFitUncertainty,
      reportedButUnadoptedEvidenceReadout,
      assignedButUnfittedEvidenceReadout] at exactUncertainty

theorem distant_object_consistency_does_not_establish_rough_relation :
    HasDistantObjectConsistency assignedButUnfittedEvidenceReadout ∧
      ¬HasRoughRestrictedRelation assignedButUnfittedEvidenceReadout := by
  constructor
  · norm_num [HasDistantObjectConsistency,
      assignedButUnfittedEvidenceReadout, abs_of_nonneg]
  · intro relation
    norm_num [HasRoughRestrictedRelation,
      assignedButUnfittedEvidenceReadout] at relation

theorem individual_residuals_do_not_supply_grouped_peculiar_motion :
    HasIndividualPeculiarMotion assignedButUnfittedEvidenceReadout ∧
      ¬HasGroupedPeculiarMotion assignedButUnfittedEvidenceReadout := by
  constructor
  · norm_num [HasIndividualPeculiarMotion, assignedButUnfittedEvidenceReadout]
  · intro grouped
    norm_num [HasGroupedPeculiarMotion,
      assignedButUnfittedEvidenceReadout] at grouped

theorem uncounted_virgo_influence_does_not_supply_four_object_scope :
    HasVirgoInfluence assignedButUnfittedEvidenceReadout ∧
      ¬HasFourObjectMostDistantScope assignedButUnfittedEvidenceReadout := by
  constructor
  · norm_num [HasVirgoInfluence, assignedButUnfittedEvidenceReadout]
  · intro scope
    norm_num [HasFourObjectMostDistantScope,
      assignedButUnfittedEvidenceReadout] at scope

theorem
    twenty_two_object_mean_check_does_not_supply_low_velocity_exclusion_scope :
    HasTwentyTwoObjectMeanCheck assignedButUnfittedEvidenceReadout ∧
      ¬HasLowVelocityExclusionScope assignedButUnfittedEvidenceReadout := by
  constructor
  · norm_num [HasTwentyTwoObjectMeanCheck,
      assignedButUnfittedEvidenceReadout]
  · intro exclusion
    norm_num [HasLowVelocityExclusionScope,
      assignedButUnfittedEvidenceReadout] at exclusion

end Countermodels

end NebularRelationFramework

end PhysicsLogic.Papers.Hubble1929
