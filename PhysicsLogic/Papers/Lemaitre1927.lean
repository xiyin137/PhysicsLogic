import PhysicsLogic.Framework.HomogeneousCosmicExpansion
import PhysicsLogic.Framework.NebularDistanceVelocityCalibration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Formal Logic of Lemaitre 1927

This module parses Georges Lemaitre's original paper
*Un Univers homogene de masse constante et de rayon croissant, rendant compte
de la vitesse radiale des nebuleuses extra-galactiques*, Annales de la
Societe Scientifique de Bruxelles A47, 49-59 (1927).

The exact equation-(22) period/radius redshift chain and the separate
equation-(23) nearby-source relation are retained as typed real-valued
formulas. Journal pages 55-56 supply a separate value-bearing observational
readout with the original magnitude-distance law, distance weighting, solar
correction, distinct weighted/unweighted fits, rounding residuals, and three
cosmic-radius scales. Derivations and calculations remain explicit
proposition-valued inputs. Lean checks their logical composition while
preserving the paper's qualifications:

* homogeneity requires no physically distinguished center;
* a homogeneity-preserving slicing makes the spatial radius time dependent;
* the selected constant-mass solution expands from an asymptotic radius;
* redshift and the near-source velocity-distance relation are separate
  calculations downstream of the expansion solution;
* the 42-nebula calibration is selected from 43 catalog entries and is
  explicitly limited by large distance and velocity errors;
* independently rounded reported means, fitted rates, and radius estimates
  are not mistaken for exact numerical identities;
* radiation pressure is suggested as a possible origin of expansion, not
  established as its cause.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lemaitre1927

open PhysicsLogic.Framework

universe u

structure LemaitreTypes where
  Description : Type u
  Cosmos : Type u
  Geometry : Type u
  Matter : Type u
  Radiation : Type u
  Time : Type u
  Radius : Type u
  Period : Type u
  Velocity : Type u
  Distance : Type u
  LightSignal : Type u
  NebulaSample : Type u
  DistanceData : Type u
  VelocityData : Type u
  Relation : Type u
  Parameter : Type u
  Regime : Type u

inductive LemaitreTheory where
  | homogeneousConstantMassExpansion
deriving DecidableEq, Repr

inductive LemaitreWorld where
  | extragalacticNebularUniverse
deriving DecidableEq, Repr

/--
Lemaitre's constant-mass increasing-radius solution together with his explicit
interpretation of the radius increase as homogeneous expansion.
-/
inductive LemaitreHomogeneousExpansionDerivation where
  | constantMassIncreasingRadiusWithExplicitExpansion
deriving DecidableEq, Repr

/-- Typed source token for Lemaitre's qualified nebular calibration route. -/
inductive LemaitreQualifiedCalibrationDerivation where
  | redshiftRelationAndObservationalCalibration
deriving DecidableEq, Repr

namespace NebularMeanCalibration

open scoped BigOperators

-- Original French pp. 55-56: distance-dependent weights and corrected means.
-- This diagnostic does not reconstruct the historical forty-two-object data.
structure Data (Object : Type u) where
  sample : Finset Object
  distance : Object -> Real
  observedVelocity : Object -> Real
  solarReflex : Object -> Real

noncomputable section

variable {Object : Type u}

def sourceWeight (distance : Real) : Real := 1 / Real.sqrt (1 + distance ^ 2)

def Data.correctedVelocity (data : Data Object) (object : Object) : Real :=
  data.observedVelocity object - data.solarReflex object

def Data.weight (data : Data Object) (object : Object) : Real :=
  sourceWeight (data.distance object)

def Data.PhysicalSample (data : Data Object) : Prop :=
  data.sample.Nonempty ∧ ∀ object ∈ data.sample, 0 < data.distance object

def Data.totalWeight (data : Data Object) : Real := ∑ object ∈ data.sample, data.weight object

def Data.distanceSum (data : Data Object) : Real :=
  ∑ object ∈ data.sample, data.weight object * data.distance object

def Data.velocitySum (data : Data Object) : Real :=
  ∑ object ∈ data.sample, data.weight object * data.correctedVelocity object

def Data.meanDistance (data : Data Object) : Real := data.distanceSum / data.totalWeight

def Data.meanVelocity (data : Data Object) : Real := data.velocitySum / data.totalWeight

def Data.meanCoefficient (data : Data Object) : Real := data.velocitySum / data.distanceSum

def Data.residual (data : Data Object) (coefficient : Real) (object : Object) : Real :=
  data.correctedVelocity object - coefficient * data.distance object

-- The caller prescribes the coefficient. Recomputing a mean after changing
-- the distance weights is a separate paper-local operation.
def Data.sharedRadialData (data : Data Object) (coefficient : Real) : NebularRadialData Object where
  distance := data.distance
  observedVelocity := data.observedVelocity
  solarReflex := data.solarReflex
  coefficient := coefficient

theorem the_shared_radial_adapter_retains_the_actual_corrected_data
    (data : Data Object) (coefficient : Real) (object : Object) :
    (data.sharedRadialData coefficient).correctedVelocity object = data.correctedVelocity object ∧
      (data.sharedRadialData coefficient).residual object = data.residual coefficient object := ⟨rfl, rfl⟩

def Data.weightedResidual (data : Data Object) (coefficient : Real) : Real :=
  ∑ object ∈ data.sample, data.weight object * data.residual coefficient object

-- This comparison estimator is not attributed to Lemaitre's printed route.
def Data.leastSquaresCoefficient (data : Data Object) : Real :=
  (∑ object ∈ data.sample, data.weight object * data.distance object * data.correctedVelocity object) /
    (∑ object ∈ data.sample, data.weight object * data.distance object ^ 2)

def Data.leastSquaresNormalResidual (data : Data Object) (coefficient : Real) : Real :=
  ∑ object ∈ data.sample, data.weight object * data.distance object * data.residual coefficient object

def Data.quadraticResidualLoss (data : Data Object) (coefficient : Real) : Real :=
  ∑ object ∈ data.sample, data.weight object * data.residual coefficient object ^ 2

theorem the_shared_radial_loss_retains_the_selected_source_weights
    (data : Data Object) (coefficient : Real) :
    (data.sharedRadialData coefficient).fixedWeightLoss data.sample data.weight =
      data.quadraticResidualLoss coefficient := rfl

theorem the_source_distance_weight_is_strictly_positive (distance : Real) :
    0 < sourceWeight distance := by
  apply div_pos (by norm_num)
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg distance]

theorem actual_positive_distances_give_nonzero_weight_and_distance_sums
    (data : Data Object) (physical : data.PhysicalSample) :
    0 < data.totalWeight ∧ 0 < data.distanceSum := by
  constructor
  · exact Finset.sum_pos (fun object _member => the_source_distance_weight_is_strictly_positive _) physical.1
  · exact Finset.sum_pos (fun object member => mul_pos
      (the_source_distance_weight_is_strictly_positive _) (physical.2 object member)) physical.1

theorem the_ratio_of_actual_weighted_means_is_the_coefficient
    (data : Data Object) (physical : data.PhysicalSample) :
    data.meanVelocity / data.meanDistance = data.meanCoefficient := by
  have positive := actual_positive_distances_give_nonzero_weight_and_distance_sums data physical
  dsimp [Data.meanVelocity, Data.meanDistance, Data.meanCoefficient]
  field_simp [positive.1.ne', positive.2.ne']

theorem the_actual_weighted_residual_is_the_difference_of_sums
    (data : Data Object) (coefficient : Real) :
    data.weightedResidual coefficient = data.velocitySum - coefficient * data.distanceSum := by
  simp only [Data.weightedResidual, Data.residual, mul_sub, Finset.sum_sub_distrib,
    Data.velocitySum, Data.distanceSum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro object _member
  ring

theorem the_mean_coefficient_has_zero_weighted_mean_residual
    (data : Data Object) (physical : data.PhysicalSample) :
    data.weightedResidual data.meanCoefficient = 0 := by
  have positive := (actual_positive_distances_give_nonzero_weight_and_distance_sums data physical).2
  rw [the_actual_weighted_residual_is_the_difference_of_sums, Data.meanCoefficient,
    div_mul_cancel₀ _ positive.ne', sub_self]

def Data.unweightedDistanceSum (data : Data Object) : Real :=
  ∑ object ∈ data.sample, data.distance object

def Data.unweightedVelocitySum (data : Data Object) : Real :=
  ∑ object ∈ data.sample, data.correctedVelocity object

def Data.unweightedMeanDistance (data : Data Object) : Real :=
  data.unweightedDistanceSum / data.sample.card

def Data.unweightedMeanVelocity (data : Data Object) : Real :=
  data.unweightedVelocitySum / data.sample.card

def Data.unweightedCoefficient (data : Data Object) : Real :=
  data.unweightedVelocitySum / data.unweightedDistanceSum

theorem the_actual_weighted_and_unweighted_mean_distances_are_positive
    (data : Data Object) (physical : data.PhysicalSample) :
    0 < data.meanDistance ∧ 0 < data.unweightedMeanDistance := by
  have weighted := actual_positive_distances_give_nonzero_weight_and_distance_sums data physical
  have unweighted : 0 < data.unweightedDistanceSum := Finset.sum_pos physical.2 physical.1
  have countPositive : (0 : Real) < data.sample.card := by
    exact_mod_cast (Finset.card_pos.mpr physical.1)
  exact ⟨div_pos weighted.2 weighted.1, div_pos unweighted countPositive⟩

theorem the_unweighted_mean_ratio_uses_the_same_corrected_velocity_data
    (data : Data Object) (physical : data.PhysicalSample) :
    data.unweightedMeanVelocity / data.unweightedMeanDistance = data.unweightedCoefficient := by
  have unweighted : 0 < data.unweightedDistanceSum := Finset.sum_pos physical.2 physical.1
  have countPositive : (0 : Real) < data.sample.card := by
    exact_mod_cast (Finset.card_pos.mpr physical.1)
  dsimp [Data.unweightedMeanVelocity, Data.unweightedMeanDistance, Data.unweightedCoefficient]
  field_simp [unweighted.ne', countPositive.ne']

theorem a_positive_common_weight_normalization_preserves_the_actual_mean
    (data : Data Object) (physical : data.PhysicalSample) (gain : Real) (gainPositive : 0 < gain)
    (value : Object -> Real) :
    (∑ object ∈ data.sample, gain * data.weight object * value object) /
        (∑ object ∈ data.sample, gain * data.weight object) =
      (∑ object ∈ data.sample, data.weight object * value object) / data.totalWeight := by
  have positive := (actual_positive_distances_give_nonzero_weight_and_distance_sums data physical).1
  have numerator : (∑ object ∈ data.sample, gain * data.weight object * value object) =
      gain * (∑ object ∈ data.sample, data.weight object * value object) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro object _member
    ring
  have denominator : (∑ object ∈ data.sample, gain * data.weight object) = gain * data.totalWeight := by
    rw [Data.totalWeight, Finset.mul_sum]
  rw [numerator, denominator]
  field_simp [positive.ne', gainPositive.ne']

-- A calibration change with the numerical distance unit held fixed.
-- Recomputed source weights need not be one common multiple of the old weights.
def Data.rescaleDistance {Object : Type u} (data : Data Object) (scale : Real) : Data Object :=
  { data with distance := fun object => scale * data.distance object }

theorem the_shared_radial_adapter_commutes_with_prescribed_coefficient_calibration
    (data : Data Object) (coefficient scale : Real) :
    (data.rescaleDistance scale).sharedRadialData (coefficient / scale) =
      (data.sharedRadialData coefficient).rescaleDistance scale := rfl

theorem the_actual_finite_sample_realizes_shared_radial_scale_comparison
    (data : Data Object) (coefficient scale : Real) (physical : data.PhysicalSample)
    (positive : 0 < scale) :
    (data.sharedRadialData coefficient).NonvacuousScaleComparisonAt data.sample scale :=
  NebularRadialData.positive_calibration_realizes_nonvacuous_scale_comparison
    (data.sharedRadialData coefficient) data.sample scale physical positive

theorem a_positive_scale_preserves_the_actual_finite_sample
    {Object : Type u} (data : Data Object) (scale : Real)
    (positive : 0 < scale) (physical : data.PhysicalSample) :
    (Data.rescaleDistance data scale).PhysicalSample := by
  refine ⟨physical.1, ?_⟩
  intro object member
  exact mul_pos positive (physical.2 object member)

theorem the_unweighted_coefficient_has_inverse_calibration_dependence
    {Object : Type u} (data : Data Object) (scale : Real)
    (positive : 0 < scale) (physical : data.PhysicalSample) :
    (Data.rescaleDistance data scale).unweightedCoefficient = data.unweightedCoefficient / scale := by
  have distancePositive : 0 < data.unweightedDistanceSum := Finset.sum_pos physical.2 physical.1
  have distanceSum : (Data.rescaleDistance data scale).unweightedDistanceSum = scale * data.unweightedDistanceSum := by
    simp [Data.unweightedDistanceSum, Data.rescaleDistance, Finset.mul_sum]
  have velocitySum : (Data.rescaleDistance data scale).unweightedVelocitySum = data.unweightedVelocitySum := rfl
  simp only [Data.unweightedCoefficient, distanceSum, velocitySum]
  field_simp [positive.ne', distancePositive.ne']

theorem common_weight_transport_suffices_for_inverse_weighted_calibration
    {Object : Type u} (data : Data Object) (scale gain : Real)
    (positive : 0 < scale) (gainPositive : 0 < gain) (physical : data.PhysicalSample)
    (common : ∀ object ∈ data.sample, (Data.rescaleDistance data scale).weight object = gain * data.weight object) :
    (Data.rescaleDistance data scale).meanCoefficient = data.meanCoefficient / scale := by
  have distancePositive := (actual_positive_distances_give_nonzero_weight_and_distance_sums data physical).2
  have velocitySum : (Data.rescaleDistance data scale).velocitySum = gain * data.velocitySum := by
    simp only [Data.velocitySum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro object member
    change (Data.rescaleDistance data scale).weight object * data.correctedVelocity object =
      gain * (data.weight object * data.correctedVelocity object)
    rw [common object member]
    ring
  have distanceSum : (Data.rescaleDistance data scale).distanceSum = gain * scale * data.distanceSum := by
    simp only [Data.distanceSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro object member
    change (Data.rescaleDistance data scale).weight object * (scale * data.distance object) =
      (gain * scale) * (data.weight object * data.distance object)
    rw [common object member]
    ring
  simp only [Data.meanCoefficient, velocitySum, distanceSum]
  field_simp [positive.ne', gainPositive.ne', distancePositive.ne']

theorem inverse_coefficient_scaling_preserves_each_radial_residual
    (data : Data Object) (scale coefficient : Real) (nonzero : scale ≠ 0) (object : Object) :
    (data.rescaleDistance scale).residual (coefficient / scale) object = data.residual coefficient object := by
  exact NebularRadialData.reciprocal_distance_calibration_preserves_every_residual
    (data.sharedRadialData coefficient) scale nonzero object

theorem inverse_coefficient_scaling_preserves_the_fixed_weight_residual_loss
    (data : Data Object) (scale coefficient : Real) (nonzero : scale ≠ 0) :
    (∑ object ∈ data.sample, data.weight object *
      (data.rescaleDistance scale).residual (coefficient / scale) object ^ 2) =
        data.quadraticResidualLoss coefficient := by
  exact NebularRadialData.reciprocal_distance_calibration_preserves_fixed_weight_loss
    (data.sharedRadialData coefficient) scale nonzero data.sample data.weight

namespace ScaleControls

-- Positive finite diagnostic data, not either paper's historical catalog.
def control : Data (Fin 2) where
  sample := Finset.univ
  distance object := if object = 0 then 3 / 4 else 12 / 5
  observedVelocity object := if object = 0 then 600 else 1100
  solarReflex _ := 100

def scaled := Data.rescaleDistance control (5 / 9)

theorem both_selected_data_are_physical : control.PhysicalSample ∧ scaled.PhysicalSample := by
  have physical : control.PhysicalSample := by
    refine ⟨⟨0, Finset.mem_univ 0⟩, ?_⟩
    intro object _member
    fin_cases object <;> norm_num [control]
  exact ⟨physical, a_positive_scale_preserves_the_actual_finite_sample control (5 / 9) (by norm_num) physical⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_distance_weights_change_nonuniformly :
    control.weight 0 = 4 / 5 ∧ control.weight 1 = 5 / 13 ∧
      scaled.weight 0 = 12 / 13 ∧ scaled.weight 1 = 3 / 5 := by
  norm_num [Data.weight, sourceWeight, control, scaled, Data.rescaleDistance, Real.sqrt_div]

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_mean_coefficients_are_distinct_from_inverse_rescaling :
    control.meanCoefficient = 17000 / 33 ∧
      scaled.meanCoefficient = 69000 / 77 ∧
        scaled.meanCoefficient ≠ control.meanCoefficient / (5 / 9) := by
  norm_num [Data.meanCoefficient, Data.velocitySum, Data.distanceSum, Data.weight,
    Data.correctedVelocity, sourceWeight, control, scaled, Data.rescaleDistance,
    Real.sqrt_div, Fin.sum_univ_two]

theorem recomputing_the_mean_is_not_the_prescribed_shared_coefficient_transport :
    scaled.sharedRadialData scaled.meanCoefficient ≠
      (control.sharedRadialData control.meanCoefficient).rescaleDistance (5 / 9) := by
  intro equality
  have coefficient := congrArg NebularRadialData.coefficient equality
  exact the_actual_mean_coefficients_are_distinct_from_inverse_rescaling.2.2 coefficient

theorem the_recomputed_weights_are_not_a_common_normalization :
    ¬∃ gain : Real, ∀ object ∈ control.sample,
      scaled.weight object = gain * control.weight object := by
  rintro ⟨gain, common⟩
  have first := common 0 (Finset.mem_univ 0)
  have second := common 1 (Finset.mem_univ 1)
  rcases the_actual_distance_weights_change_nonuniformly with ⟨w0, w1, s0, s1⟩
  rw [w0, s0] at first
  rw [w1, s1] at second
  linarith

set_option backward.isDefEq.respectTransparency false in
theorem reciprocal_scaling_fails_the_reweighted_zero_mean_residual_equation :
    scaled.weightedResidual (control.meanCoefficient / (5 / 9)) = -480 / 13 ∧
      scaled.weightedResidual scaled.meanCoefficient = 0 := by
  constructor
  · norm_num [Data.weightedResidual, Data.residual, Data.meanCoefficient,
      Data.velocitySum, Data.distanceSum, Data.weight, Data.correctedVelocity,
      sourceWeight, control, scaled, Data.rescaleDistance, Real.sqrt_div, Fin.sum_univ_two]
  · exact the_mean_coefficient_has_zero_weighted_mean_residual
      scaled both_selected_data_are_physical.2

set_option backward.isDefEq.respectTransparency false in
theorem recomputing_the_source_weights_changes_the_actual_residual_loss :
    scaled.quadraticResidualLoss (control.meanCoefficient / (5 / 9)) ≠
      control.quadraticResidualLoss control.meanCoefficient := by
  norm_num [Data.quadraticResidualLoss, Data.residual, Data.meanCoefficient,
    Data.velocitySum, Data.distanceSum, Data.weight, Data.correctedVelocity,
    sourceWeight, control, scaled, Data.rescaleDistance, Real.sqrt_div, Fin.sum_univ_two]

theorem same_radial_residuals_do_not_fix_the_reweighted_mean_coefficient :
    control.PhysicalSample ∧ scaled.PhysicalSample ∧
      (∀ object ∈ control.sample,
        scaled.correctedVelocity object = control.correctedVelocity object ∧
          scaled.residual (control.meanCoefficient / (5 / 9)) object =
            control.residual control.meanCoefficient object) ∧
        (∑ object ∈ control.sample, control.weight object *
          scaled.residual (control.meanCoefficient / (5 / 9)) object ^ 2) =
            control.quadraticResidualLoss control.meanCoefficient ∧
          scaled.meanCoefficient ≠ control.meanCoefficient / (5 / 9) := by
  refine ⟨both_selected_data_are_physical.1, both_selected_data_are_physical.2,
    ?_, inverse_coefficient_scaling_preserves_the_fixed_weight_residual_loss
      control (5 / 9) control.meanCoefficient (by norm_num),
    the_actual_mean_coefficients_are_distinct_from_inverse_rescaling.2.2⟩
  intro object _member
  exact ⟨rfl, inverse_coefficient_scaling_preserves_each_radial_residual
    control (5 / 9) control.meanCoefficient (by norm_num) object⟩

def proportionalControl : Data (Fin 2) :=
  { control with observedVelocity := fun object => 100 + 500 * control.distance object }

set_option backward.isDefEq.respectTransparency false in
theorem inverse_calibration_can_hold_without_common_weight_transport :
    proportionalControl.PhysicalSample ∧
      proportionalControl.meanCoefficient = 500 ∧
        (proportionalControl.rescaleDistance (5 / 9)).meanCoefficient = 900 ∧
          (proportionalControl.rescaleDistance (5 / 9)).meanCoefficient =
            proportionalControl.meanCoefficient / (5 / 9) ∧
            ¬∃ gain : Real, ∀ object ∈ proportionalControl.sample,
              (proportionalControl.rescaleDistance (5 / 9)).weight object =
                gain * proportionalControl.weight object := by
  have values : proportionalControl.meanCoefficient = 500 ∧
      (proportionalControl.rescaleDistance (5 / 9)).meanCoefficient = 900 := by
    norm_num [Data.meanCoefficient, Data.velocitySum, Data.distanceSum, Data.weight,
      Data.correctedVelocity, sourceWeight, proportionalControl, control,
      Data.rescaleDistance, Real.sqrt_div, Fin.sum_univ_two]
  refine ⟨both_selected_data_are_physical.1, values.1, values.2, ?_,
    the_recomputed_weights_are_not_a_common_normalization⟩
  rw [values.1, values.2]
  norm_num

end ScaleControls

namespace Countermodels

def control : Data (Fin 2) where
  sample := Finset.univ
  distance object := if object = 0 then 3 / 4 else 4 / 3
  observedVelocity object := if object = 0 then 600 else 1100
  solarReflex _ := 100

theorem the_control_has_actual_positive_distances_and_source_weights :
    control.PhysicalSample ∧ control.weight 0 = 4 / 5 ∧ control.weight 1 = 3 / 5 ∧
      control.correctedVelocity 0 = 500 ∧ control.correctedVelocity 1 = 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact ⟨0, Finset.mem_univ _⟩
    · intro object _member
      fin_cases object <;> norm_num [control]
  · norm_num [Data.weight, sourceWeight, control]
  · norm_num [Data.weight, sourceWeight, control]
  · norm_num [Data.correctedVelocity, control]
    rfl
  · norm_num [Data.correctedVelocity, control]
    rfl

theorem the_actual_mean_coefficient_is_not_the_least_squares_coefficient :
    control.meanDistance = 1 ∧ control.meanVelocity = 5000 / 7 ∧
      control.meanCoefficient = 5000 / 7 ∧ control.leastSquaresCoefficient = 66000 / 91 ∧
      control.meanCoefficient ≠ control.leastSquaresCoefficient := by
  have weight0 := the_control_has_actual_positive_distances_and_source_weights.2.1
  have weight1 := the_control_has_actual_positive_distances_and_source_weights.2.2.1
  have velocity0 := the_control_has_actual_positive_distances_and_source_weights.2.2.2.1
  have velocity1 := the_control_has_actual_positive_distances_and_source_weights.2.2.2.2
  have distance0 : control.distance 0 = (3 / 4 : Real) := by norm_num [control]
  have distance1 : control.distance 1 = (4 / 3 : Real) := by norm_num [control]
  norm_num [Data.meanDistance, Data.meanVelocity, Data.meanCoefficient, Data.leastSquaresCoefficient,
    Data.distanceSum, Data.velocitySum, Data.totalWeight, Fin.sum_univ_two,
    show control.sample = Finset.univ from rfl, weight0, weight1, velocity0, velocity1, distance0, distance1]
  exact (by norm_num : ((400 : Real) + 600) / (7 / 5) = 5000 / 7 ∧
    ((300 : Real) + 800) / (91 / 60) = 66000 / 91 ∧
    ((400 : Real) + 600) / (7 / 5) ≠ ((300 : Real) + 800) / (91 / 60))

theorem zero_weighted_mean_residual_does_not_give_the_least_squares_normal_equation :
    control.PhysicalSample ∧ control.weightedResidual control.meanCoefficient = 0 ∧
      control.leastSquaresNormalResidual control.meanCoefficient ≠ 0 := by
  have physical := the_control_has_actual_positive_distances_and_source_weights.1
  refine ⟨physical, the_mean_coefficient_has_zero_weighted_mean_residual control physical, ?_⟩
  have weight0 := the_control_has_actual_positive_distances_and_source_weights.2.1
  have weight1 := the_control_has_actual_positive_distances_and_source_weights.2.2.1
  have velocity0 := the_control_has_actual_positive_distances_and_source_weights.2.2.2.1
  have velocity1 := the_control_has_actual_positive_distances_and_source_weights.2.2.2.2
  have coefficient := the_actual_mean_coefficient_is_not_the_least_squares_coefficient.2.2.1
  have distance0 : control.distance 0 = (3 / 4 : Real) := by norm_num [control]
  have distance1 : control.distance 1 = (4 / 3 : Real) := by norm_num [control]
  norm_num [Data.leastSquaresNormalResidual, Data.residual, Fin.sum_univ_two,
    show control.sample = Finset.univ from rfl, weight0, weight1, velocity0, velocity1, coefficient, distance0, distance1]

theorem the_mean_ratio_can_have_larger_actual_squared_residual_loss :
    control.quadraticResidualLoss control.meanCoefficient = 50000 / 21 ∧
      control.quadraticResidualLoss control.leastSquaresCoefficient = 200000 / 91 ∧
        control.quadraticResidualLoss control.leastSquaresCoefficient <
          control.quadraticResidualLoss control.meanCoefficient := by
  have weight0 := the_control_has_actual_positive_distances_and_source_weights.2.1
  have weight1 := the_control_has_actual_positive_distances_and_source_weights.2.2.1
  have velocity0 := the_control_has_actual_positive_distances_and_source_weights.2.2.2.1
  have velocity1 := the_control_has_actual_positive_distances_and_source_weights.2.2.2.2
  have coefficient := the_actual_mean_coefficient_is_not_the_least_squares_coefficient.2.2.1
  have leastCoefficient := the_actual_mean_coefficient_is_not_the_least_squares_coefficient.2.2.2.1
  have distance0 : control.distance 0 = (3 / 4 : Real) := by norm_num [control]
  have distance1 : control.distance 1 = (4 / 3 : Real) := by norm_num [control]
  norm_num [Data.quadraticResidualLoss, Data.residual, Fin.sum_univ_two,
    show control.sample = Finset.univ from rfl, weight0, weight1, velocity0, velocity1,
    coefficient, leastCoefficient, distance0, distance1]

end Countermodels

end

end NebularMeanCalibration

/-- The numerical observational calibration on journal pages 55-56. Distances
in weighting and fitted means are measured in millions of parsecs. -/
structure OriginalNebularCalibrationReadout where
  radialVelocityCatalogCount : Nat
  selectedCommonNebulaCount : Nat
  excludedAssociatedNebulaCount : Nat
  excludedNGCIdentifier : Nat
  associatedNGCIdentifier : Nat
  standardAbsoluteMagnitudeValue : ℝ
  selectedApparentMagnitudeValue : ℝ
  selectedDistanceParsecValue : ℝ
  selectedLogarithmicDistanceValue : ℝ
  maximumCatalogDistanceMegaparsecValue : ℝ
  absoluteMagnitudeScatterValue : ℝ
  lowerRelativeDistanceFactorValue : ℝ
  upperRelativeDistanceFactorValue : ℝ
  peculiarVelocityKilometersPerSecondValue : ℝ
  solarVelocityKilometersPerSecondValue : ℝ
  solarRightAscensionDegreesValue : ℝ
  solarDeclinationDegreesValue : ℝ
  distanceWeightAt : ℝ → ℝ
  weightedMeanDistanceMegaparsecValue : ℝ
  weightedMeanVelocityKilometersPerSecondValue : ℝ
  weightedExpansionRateKilometersPerSecondPerMegaparsecValue : ℝ
  weightedRoundedMeanVelocityResidualValue : ℝ
  unweightedMeanDistanceMegaparsecValue : ℝ
  unweightedMeanVelocityKilometersPerSecondValue : ℝ
  unweightedExpansionRateKilometersPerSecondPerMegaparsecValue : ℝ
  unweightedRoundedMeanVelocityResidualValue : ℝ
  inverseLengthCoefficientTimesTenPowMinusTwentySevenValue : ℝ
  einsteinStaticRadiusParsecValue : ℝ
  currentExpandingRadiusParsecValue : ℝ
  asymptoticInitialRadiusParsecValue : ℝ
  asymptoticInitialRadiusLightYearValue : ℝ
  reportedDimensionlessRadiusRatioValue : ℝ

namespace OriginalNebularCalibrationReadout

def FormulaDomainAt (readout : OriginalNebularCalibrationReadout) : Prop :=
  0 < readout.selectedDistanceParsecValue ∧
    0 < readout.weightedMeanDistanceMegaparsecValue ∧
      0 < readout.unweightedMeanDistanceMegaparsecValue ∧
        0 < readout.lowerRelativeDistanceFactorValue ∧
          0 < readout.upperRelativeDistanceFactorValue ∧
            0 < readout.einsteinStaticRadiusParsecValue ∧
              0 < readout.currentExpandingRadiusParsecValue ∧
                0 < readout.asymptoticInitialRadiusParsecValue

/-- Stromberg's catalog has 43 entries; NGC 5194 is excluded because it is
associated with NGC 5195, leaving the 42 common Hubble-Stromberg objects. -/
def OriginalCatalogSelectionAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.radialVelocityCatalogCount = 43 ∧
    readout.selectedCommonNebulaCount = 42 ∧
      readout.excludedAssociatedNebulaCount = 1 ∧
        readout.selectedCommonNebulaCount +
            readout.excludedAssociatedNebulaCount =
          readout.radialVelocityCatalogCount ∧
          readout.excludedNGCIdentifier = 5194 ∧
            readout.associatedNGCIdentifier = 5195

/-- The original assumed absolute magnitude -15.2 gives
`log_10(r / parsec) = 0.2 m + 4.04`. -/
def OriginalMagnitudeDistanceFormulaAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.standardAbsoluteMagnitudeValue = -(76 / 5 : ℝ) ∧
    readout.selectedLogarithmicDistanceValue =
        readout.selectedApparentMagnitudeValue / 5 + (101 / 25 : ℝ) ∧
      readout.selectedLogarithmicDistanceValue =
          Real.logb 10 readout.selectedDistanceParsecValue ∧
        readout.selectedLogarithmicDistanceValue =
          1 + (readout.selectedApparentMagnitudeValue -
            readout.standardAbsoluteMagnitudeValue) / 5

/-- Lemaître suppresses more distant observations with `1 / sqrt(1 + r^2)`.
Here `r` is expressed in millions of parsecs. -/
def OriginalDistanceWeightFormulaAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  ∀ distance : ℝ, 0 ≤ distance →
    readout.distanceWeightAt distance = 1 / Real.sqrt (1 + distance ^ 2)

def OriginalDistanceAndVelocityUncertaintyAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.absoluteMagnitudeScatterValue = 2 ∧
    readout.lowerRelativeDistanceFactorValue = (2 / 5 : ℝ) ∧
      readout.upperRelativeDistanceFactorValue = (5 / 2 : ℝ) ∧
        readout.maximumCatalogDistanceMegaparsecValue = (33 / 10 : ℝ) ∧
          readout.peculiarVelocityKilometersPerSecondValue = 300

def OriginalSolarMotionCorrectionAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.solarVelocityKilometersPerSecondValue = 300 ∧
    readout.solarRightAscensionDegreesValue = 315 ∧
      readout.solarDeclinationDegreesValue = 62

/-- The published weighted means and published fit were rounded separately:
`600 - 625 * 0.95 = 6.25`, rather than zero. -/
def OriginalWeightedCalibrationAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.weightedMeanDistanceMegaparsecValue = (19 / 20 : ℝ) ∧
    readout.weightedMeanVelocityKilometersPerSecondValue = 600 ∧
      readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue =
          625 ∧
        readout.weightedRoundedMeanVelocityResidualValue = (25 / 4 : ℝ) ∧
          readout.weightedMeanVelocityKilometersPerSecondValue =
            readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue *
              readout.weightedMeanDistanceMegaparsecValue +
                readout.weightedRoundedMeanVelocityResidualValue

/-- The footnote's unweighted means and fit also retain their independent
rounding: `670 - 575 * 1.16 = 3`. -/
def OriginalUnweightedCalibrationAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.unweightedMeanDistanceMegaparsecValue = (29 / 25 : ℝ) ∧
    readout.unweightedMeanVelocityKilometersPerSecondValue = 670 ∧
      readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue =
          575 ∧
        readout.unweightedRoundedMeanVelocityResidualValue = 3 ∧
          readout.unweightedMeanVelocityKilometersPerSecondValue =
            readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue *
              readout.unweightedMeanDistanceMegaparsecValue +
                readout.unweightedRoundedMeanVelocityResidualValue

/-- The static Einstein radius, current expanding radius, and asymptotic
initial radius are separate rounded estimates in equations (19), (27), (28). -/
def OriginalRadiusEstimatesAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.inverseLengthCoefficientTimesTenPowMinusTwentySevenValue =
      (17 / 25 : ℝ) ∧
    readout.einsteinStaticRadiusParsecValue = 27000000000 ∧
      readout.currentExpandingRadiusParsecValue = 6000000000 ∧
        readout.asymptoticInitialRadiusParsecValue = 270000000 ∧
          readout.asymptoticInitialRadiusLightYearValue = 900000000 ∧
            readout.reportedDimensionlessRadiusRatioValue = (93 / 2000 : ℝ)

def SourceFormulaAt (readout : OriginalNebularCalibrationReadout) : Prop :=
  FormulaDomainAt readout ∧
    OriginalCatalogSelectionAt readout ∧
      OriginalMagnitudeDistanceFormulaAt readout ∧
        OriginalDistanceWeightFormulaAt readout ∧
          OriginalDistanceAndVelocityUncertaintyAt readout ∧
            OriginalSolarMotionCorrectionAt readout ∧
              OriginalWeightedCalibrationAt readout ∧
                OriginalUnweightedCalibrationAt readout ∧
                  OriginalRadiusEstimatesAt readout

theorem source_catalog_retains_forty_three_objects_and_associated_exclusion
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    readout.radialVelocityCatalogCount = 43 ∧
      readout.selectedCommonNebulaCount = 42 ∧
        readout.excludedAssociatedNebulaCount = 1 ∧
          readout.excludedNGCIdentifier = 5194 ∧
            readout.associatedNGCIdentifier = 5195 := by
  obtain ⟨catalog, sample, excluded, _, excludedObject, associatedObject⟩ :=
    source.2.1
  exact ⟨catalog, sample, excluded, excludedObject, associatedObject⟩

theorem source_distance_uncertainty_straddles_nominal_distance
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    readout.lowerRelativeDistanceFactorValue < 1 ∧
      1 < readout.upperRelativeDistanceFactorValue ∧
        readout.peculiarVelocityKilometersPerSecondValue = 300 := by
  obtain ⟨_, lower, upper, _, peculiar⟩ := source.2.2.2.2.1
  constructor
  · norm_num [lower]
  constructor
  · norm_num [upper]
  · exact peculiar

theorem source_distance_weight_is_positive_and_at_most_one
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt)
    (distance : ℝ) (nonnegative : 0 ≤ distance) :
    0 < readout.distanceWeightAt distance ∧
      readout.distanceWeightAt distance ≤ 1 := by
  have radicandPositive : 0 < (1 : ℝ) + distance ^ 2 := by
    nlinarith [sq_nonneg distance]
  have rootPositive : 0 < Real.sqrt (1 + distance ^ 2) :=
    Real.sqrt_pos.2 radicandPositive
  have rootAtLeastOne : (1 : ℝ) ≤ Real.sqrt (1 + distance ^ 2) := by
    apply (Real.le_sqrt (by norm_num) (le_of_lt radicandPositive)).2
    nlinarith [sq_nonneg distance]
  rw [source.2.2.2.1 distance nonnegative]
  constructor
  · exact one_div_pos.mpr rootPositive
  · simpa using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        rootAtLeastOne)

theorem source_distance_weight_strictly_decreases_with_distance
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt)
    (near far : ℝ) (nearNonnegative : 0 ≤ near) (ordered : near < far) :
    readout.distanceWeightAt far < readout.distanceWeightAt near := by
  have farPositive : 0 < far := lt_of_le_of_lt nearNonnegative ordered
  have squareOrdered : near ^ 2 < far ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ordered)
      (by linarith : 0 < far + near)]
  have nearRootPositive : 0 < Real.sqrt (1 + near ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg near])
  have rootsOrdered :
      Real.sqrt (1 + near ^ 2) < Real.sqrt (1 + far ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg near])
      (by linarith)
  rw [source.2.2.2.1 far (le_of_lt farPositive),
    source.2.2.2.1 near nearNonnegative]
  exact one_div_lt_one_div_of_lt nearRootPositive rootsOrdered

theorem source_weighted_and_unweighted_expansion_estimates_are_distinct
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue =
        625 ∧
      readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue =
          575 ∧
        readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue ≠
          readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue := by
  obtain ⟨_, _, weighted, _, _⟩ := source.2.2.2.2.2.2.1
  obtain ⟨_, _, unweighted, _, _⟩ := source.2.2.2.2.2.2.2.1
  exact ⟨weighted, unweighted, by norm_num [weighted, unweighted]⟩

theorem source_weighted_rounded_means_do_not_exactly_realize_reported_fit
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    readout.weightedMeanVelocityKilometersPerSecondValue ≠
        readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue *
          readout.weightedMeanDistanceMegaparsecValue ∧
      readout.weightedRoundedMeanVelocityResidualValue = (25 / 4 : ℝ) := by
  obtain ⟨distance, velocity, rate, residual, _⟩ :=
    source.2.2.2.2.2.2.1
  exact ⟨by norm_num [distance, velocity, rate], residual⟩

theorem source_unweighted_rounded_means_do_not_exactly_realize_reported_fit
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    readout.unweightedMeanVelocityKilometersPerSecondValue ≠
        readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue *
          readout.unweightedMeanDistanceMegaparsecValue ∧
      readout.unweightedRoundedMeanVelocityResidualValue = 3 := by
  obtain ⟨distance, velocity, rate, residual, _⟩ :=
    source.2.2.2.2.2.2.2.1
  constructor
  · rw [distance, velocity, rate]
    intro equality
    field_simp at equality
    norm_num at equality
  · exact residual

theorem source_radius_estimates_distinguish_initial_current_and_static_scales
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    0 < readout.asymptoticInitialRadiusParsecValue ∧
      readout.asymptoticInitialRadiusParsecValue <
          readout.currentExpandingRadiusParsecValue ∧
        readout.currentExpandingRadiusParsecValue <
          readout.einsteinStaticRadiusParsecValue := by
  obtain ⟨_, einstein, current, initial, _, _⟩ :=
    source.2.2.2.2.2.2.2.2
  norm_num [einstein, current, initial]

/-- The printed `y = 0.0465` and independently rounded radii cannot be
identified exactly: `270000000 / 6000000000 = 0.045`. -/
theorem source_reported_radius_ratio_differs_from_ratio_of_rounded_radii
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.SourceFormulaAt) :
    readout.reportedDimensionlessRadiusRatioValue ≠
      readout.asymptoticInitialRadiusParsecValue /
        readout.currentExpandingRadiusParsecValue := by
  obtain ⟨_, _, current, initial, _, ratio⟩ :=
    source.2.2.2.2.2.2.2.2
  rw [ratio, initial, current]
  intro equality
  field_simp at equality
  norm_num at equality

namespace Countermodels

noncomputable def originalFortyThreeObjectCalibration :
    OriginalNebularCalibrationReadout where
  radialVelocityCatalogCount := 43
  selectedCommonNebulaCount := 42
  excludedAssociatedNebulaCount := 1
  excludedNGCIdentifier := 5194
  associatedNGCIdentifier := 5195
  standardAbsoluteMagnitudeValue := -(76 / 5 : ℝ)
  selectedApparentMagnitudeValue := 49 / 5
  selectedDistanceParsecValue := 1000000
  selectedLogarithmicDistanceValue := 6
  maximumCatalogDistanceMegaparsecValue := 33 / 10
  absoluteMagnitudeScatterValue := 2
  lowerRelativeDistanceFactorValue := 2 / 5
  upperRelativeDistanceFactorValue := 5 / 2
  peculiarVelocityKilometersPerSecondValue := 300
  solarVelocityKilometersPerSecondValue := 300
  solarRightAscensionDegreesValue := 315
  solarDeclinationDegreesValue := 62
  distanceWeightAt := fun distance => 1 / Real.sqrt (1 + distance ^ 2)
  weightedMeanDistanceMegaparsecValue := 19 / 20
  weightedMeanVelocityKilometersPerSecondValue := 600
  weightedExpansionRateKilometersPerSecondPerMegaparsecValue := 625
  weightedRoundedMeanVelocityResidualValue := 25 / 4
  unweightedMeanDistanceMegaparsecValue := 29 / 25
  unweightedMeanVelocityKilometersPerSecondValue := 670
  unweightedExpansionRateKilometersPerSecondPerMegaparsecValue := 575
  unweightedRoundedMeanVelocityResidualValue := 3
  inverseLengthCoefficientTimesTenPowMinusTwentySevenValue := 17 / 25
  einsteinStaticRadiusParsecValue := 27000000000
  currentExpandingRadiusParsecValue := 6000000000
  asymptoticInitialRadiusParsecValue := 270000000
  asymptoticInitialRadiusLightYearValue := 900000000
  reportedDimensionlessRadiusRatioValue := 93 / 2000

theorem original_source_calibration_is_nonvacuously_realized :
    originalFortyThreeObjectCalibration.SourceFormulaAt := by
  have originalLogarithm : Real.logb 10 (1000000 : ℝ) = 6 := by
    calc
      Real.logb 10 (1000000 : ℝ) = Real.logb 10 ((10 : ℝ) ^ (6 : Nat)) := by
        norm_num
      _ = (6 : ℝ) * Real.logb 10 10 := by
        simpa only [Nat.cast_ofNat] using
          (Real.logb_pow (10 : ℝ) 10 6)
      _ = 6 := by
        rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
        norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, originalFortyThreeObjectCalibration]
  · norm_num [OriginalCatalogSelectionAt, originalFortyThreeObjectCalibration]
  · dsimp [OriginalMagnitudeDistanceFormulaAt,
      originalFortyThreeObjectCalibration]
    refine ⟨rfl, ?_, originalLogarithm.symm, ?_⟩
    · norm_num
    · have distanceModulus :
      ((49 / 5 : ℝ) - -(76 / 5 : ℝ)) / 5 = 5 := by
        field_simp
        norm_num
      rw [distanceModulus]
      norm_num
  · intro distance _
    rfl
  · norm_num [OriginalDistanceAndVelocityUncertaintyAt,
      originalFortyThreeObjectCalibration]
  · norm_num [OriginalSolarMotionCorrectionAt,
      originalFortyThreeObjectCalibration]
  · dsimp [OriginalWeightedCalibrationAt,
      originalFortyThreeObjectCalibration]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    field_simp
    norm_num
  · dsimp [OriginalUnweightedCalibrationAt,
      originalFortyThreeObjectCalibration]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    field_simp
    norm_num
  · norm_num [OriginalRadiusEstimatesAt,
      originalFortyThreeObjectCalibration]

def FortyTwoCommonNebulaeRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.selectedCommonNebulaCount = 42

def OriginalCatalogAndSampleCountsRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.radialVelocityCatalogCount = 43 ∧
    readout.selectedCommonNebulaCount = 42

def RecordedMagnitudeAndDistanceRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.selectedApparentMagnitudeValue = (49 / 5 : ℝ) ∧
    readout.selectedDistanceParsecValue = 1000000

def UnitDistanceWeightAtZero
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.distanceWeightAt 0 = 1

def SolarMotionSpeedRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.solarVelocityKilometersPerSecondValue = 300

def ReportedWeightedExpansionRateRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue = 625

def ReportedWeightedMeansRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.weightedMeanDistanceMegaparsecValue = (19 / 20 : ℝ) ∧
    readout.weightedMeanVelocityKilometersPerSecondValue = 600

def ReportedAbsoluteMagnitudeScatterRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.absoluteMagnitudeScatterValue = 2

def PositiveRadiusEstimatesRetainedAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  0 < readout.einsteinStaticRadiusParsecValue ∧
    0 < readout.currentExpandingRadiusParsecValue ∧
      0 < readout.asymptoticInitialRadiusParsecValue

def ReportedRadiusRatioExactlyEqualsRoundedRadiiAt
    (readout : OriginalNebularCalibrationReadout) : Prop :=
  readout.reportedDimensionlessRadiusRatioValue =
    readout.asymptoticInitialRadiusParsecValue /
      readout.currentExpandingRadiusParsecValue

noncomputable def erroneousFortyEightObjectCatalogReadout :=
  { originalFortyThreeObjectCalibration with radialVelocityCatalogCount := 48 }

noncomputable def wrongAssociatedNebulaExclusionReadout :=
  { originalFortyThreeObjectCalibration with excludedNGCIdentifier := 5195 }

noncomputable def wrongAbsoluteMagnitudeReadout :=
  { originalFortyThreeObjectCalibration with
    standardAbsoluteMagnitudeValue := -(159 / 10 : ℝ) }

noncomputable def uniformDistanceWeightReadout :=
  { originalFortyThreeObjectCalibration with
    distanceWeightAt := fun _ => 1 }

noncomputable def wrongSolarMotionDirectionReadout :=
  { originalFortyThreeObjectCalibration with
    solarRightAscensionDegreesValue := 0 }

noncomputable def erasedUnweightedFootnoteEstimateReadout :=
  { originalFortyThreeObjectCalibration with
    unweightedExpansionRateKilometersPerSecondPerMegaparsecValue := 625 }

noncomputable def erasedWeightedRoundingResidualReadout :=
  { originalFortyThreeObjectCalibration with
    weightedRoundedMeanVelocityResidualValue := 0 }

noncomputable def roundedMeansSubstitutedForWeightedFitReadout :=
  { originalFortyThreeObjectCalibration with
    weightedExpansionRateKilometersPerSecondPerMegaparsecValue :=
      12000 / 19 }

noncomputable def erasedAsymmetricDistanceUncertaintyReadout :=
  { originalFortyThreeObjectCalibration with
    lowerRelativeDistanceFactorValue := 1
    upperRelativeDistanceFactorValue := 1 }

noncomputable def currentRadiusMistakenForInitialRadiusReadout :=
  { originalFortyThreeObjectCalibration with
    asymptoticInitialRadiusParsecValue := 6000000000 }

noncomputable def staticEinsteinRadiusMistakenForCurrentRadiusReadout :=
  { originalFortyThreeObjectCalibration with
    currentExpandingRadiusParsecValue := 27000000000 }

theorem forty_two_selected_nebulae_do_not_identify_original_catalog_count :
    FortyTwoCommonNebulaeRetainedAt
        erroneousFortyEightObjectCatalogReadout ∧
      ¬OriginalCatalogSelectionAt erroneousFortyEightObjectCatalogReadout := by
  norm_num [FortyTwoCommonNebulaeRetainedAt, OriginalCatalogSelectionAt,
    erroneousFortyEightObjectCatalogReadout,
    originalFortyThreeObjectCalibration]

theorem catalog_and_sample_counts_do_not_identify_associated_exclusion :
    OriginalCatalogAndSampleCountsRetainedAt
        wrongAssociatedNebulaExclusionReadout ∧
      ¬OriginalCatalogSelectionAt wrongAssociatedNebulaExclusionReadout := by
  norm_num [OriginalCatalogAndSampleCountsRetainedAt,
    OriginalCatalogSelectionAt, wrongAssociatedNebulaExclusionReadout,
    originalFortyThreeObjectCalibration]

theorem recorded_magnitude_and_distance_do_not_identify_absolute_magnitude :
    RecordedMagnitudeAndDistanceRetainedAt wrongAbsoluteMagnitudeReadout ∧
      ¬OriginalMagnitudeDistanceFormulaAt wrongAbsoluteMagnitudeReadout := by
  norm_num [RecordedMagnitudeAndDistanceRetainedAt,
    OriginalMagnitudeDistanceFormulaAt, wrongAbsoluteMagnitudeReadout,
    originalFortyThreeObjectCalibration]

theorem unit_weight_at_zero_does_not_supply_original_distance_weighting :
    UnitDistanceWeightAtZero uniformDistanceWeightReadout ∧
      ¬OriginalDistanceWeightFormulaAt uniformDistanceWeightReadout := by
  constructor
  · norm_num [UnitDistanceWeightAtZero, uniformDistanceWeightReadout]
  · intro sourceWeight
    have atOne := sourceWeight (1 : ℝ) (by norm_num)
    change (1 : ℝ) = 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) at atOne
    have rootGreater : (1 : ℝ) < Real.sqrt (1 + (1 : ℝ) ^ 2) := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) < 1 + (1 : ℝ) ^ 2)
    have weightLess : 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) < (1 : ℝ) := by
      simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1)
        rootGreater
    linarith

theorem solar_motion_speed_does_not_identify_original_direction :
    SolarMotionSpeedRetainedAt wrongSolarMotionDirectionReadout ∧
      ¬OriginalSolarMotionCorrectionAt wrongSolarMotionDirectionReadout := by
  norm_num [SolarMotionSpeedRetainedAt, OriginalSolarMotionCorrectionAt,
    wrongSolarMotionDirectionReadout, originalFortyThreeObjectCalibration]

theorem weighted_estimate_does_not_supply_unweighted_footnote_estimate :
    ReportedWeightedExpansionRateRetainedAt
        erasedUnweightedFootnoteEstimateReadout ∧
      ¬OriginalUnweightedCalibrationAt
        erasedUnweightedFootnoteEstimateReadout := by
  norm_num [ReportedWeightedExpansionRateRetainedAt,
    OriginalUnweightedCalibrationAt, erasedUnweightedFootnoteEstimateReadout,
    originalFortyThreeObjectCalibration]

theorem weighted_estimate_does_not_erase_rounded_mean_residual :
    ReportedWeightedExpansionRateRetainedAt
        erasedWeightedRoundingResidualReadout ∧
      ¬OriginalWeightedCalibrationAt erasedWeightedRoundingResidualReadout := by
  norm_num [ReportedWeightedExpansionRateRetainedAt,
    OriginalWeightedCalibrationAt, erasedWeightedRoundingResidualReadout,
    originalFortyThreeObjectCalibration]

theorem published_weighted_means_do_not_determine_published_fit_by_division :
    ReportedWeightedMeansRetainedAt
        roundedMeansSubstitutedForWeightedFitReadout ∧
      ¬OriginalWeightedCalibrationAt
        roundedMeansSubstitutedForWeightedFitReadout := by
  norm_num [ReportedWeightedMeansRetainedAt, OriginalWeightedCalibrationAt,
    roundedMeansSubstitutedForWeightedFitReadout,
    originalFortyThreeObjectCalibration]

theorem magnitude_scatter_does_not_supply_asymmetric_distance_uncertainty :
    ReportedAbsoluteMagnitudeScatterRetainedAt
        erasedAsymmetricDistanceUncertaintyReadout ∧
      ¬OriginalDistanceAndVelocityUncertaintyAt
        erasedAsymmetricDistanceUncertaintyReadout := by
  norm_num [ReportedAbsoluteMagnitudeScatterRetainedAt,
    OriginalDistanceAndVelocityUncertaintyAt,
    erasedAsymmetricDistanceUncertaintyReadout,
    originalFortyThreeObjectCalibration]

theorem positive_radius_estimates_do_not_identify_initial_with_current_radius :
    PositiveRadiusEstimatesRetainedAt
        currentRadiusMistakenForInitialRadiusReadout ∧
      ¬OriginalRadiusEstimatesAt
        currentRadiusMistakenForInitialRadiusReadout := by
  norm_num [PositiveRadiusEstimatesRetainedAt, OriginalRadiusEstimatesAt,
    currentRadiusMistakenForInitialRadiusReadout,
    originalFortyThreeObjectCalibration]

theorem positive_radius_estimates_do_not_identify_current_with_static_radius :
    PositiveRadiusEstimatesRetainedAt
        staticEinsteinRadiusMistakenForCurrentRadiusReadout ∧
      ¬OriginalRadiusEstimatesAt
        staticEinsteinRadiusMistakenForCurrentRadiusReadout := by
  norm_num [PositiveRadiusEstimatesRetainedAt, OriginalRadiusEstimatesAt,
    staticEinsteinRadiusMistakenForCurrentRadiusReadout,
    originalFortyThreeObjectCalibration]

theorem printed_radius_estimates_do_not_exactly_realize_printed_radius_ratio :
    OriginalRadiusEstimatesAt originalFortyThreeObjectCalibration ∧
      ¬ReportedRadiusRatioExactlyEqualsRoundedRadiiAt
        originalFortyThreeObjectCalibration := by
  have source := original_source_calibration_is_nonvacuously_realized
  exact ⟨source.2.2.2.2.2.2.2.2,
    originalFortyThreeObjectCalibration
      |>.source_reported_radius_ratio_differs_from_ratio_of_rounded_radii
        source⟩

end Countermodels

end OriginalNebularCalibrationReadout

namespace NebularMeanCalibration

-- The exact means will be computed from the selected data in the paper adapter.
-- The input error bounds are not reported statistical coverage guarantees.
theorem actual_mean_errors_and_positive_distance_control_the_ratio
    (distance velocity reportedDistance reportedVelocity reportedCoefficient lower distanceError velocityError : Real)
    (floorPositive : 0 < lower) (floor : lower ≤ distance)
    (distanceControl : |distance - reportedDistance| ≤ distanceError)
    (velocityControl : |velocity - reportedVelocity| ≤ velocityError) :
    |velocity / distance - reportedCoefficient| ≤
      (velocityError + |reportedCoefficient| * distanceError +
        |reportedVelocity - reportedCoefficient * reportedDistance|) / lower := by
  have positive : 0 < distance := lt_of_lt_of_le floorPositive floor
  have residualControl : |velocity - reportedCoefficient * distance| ≤
      velocityError + |reportedCoefficient| * distanceError +
        |reportedVelocity - reportedCoefficient * reportedDistance| := by
    calc
      _ = |(velocity - reportedVelocity) + (reportedVelocity - reportedCoefficient * reportedDistance) +
          (-(reportedCoefficient * (distance - reportedDistance)))| := by congr 1; ring
      _ ≤ |velocity - reportedVelocity| + |reportedVelocity - reportedCoefficient * reportedDistance| +
          |-(reportedCoefficient * (distance - reportedDistance))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ = |velocity - reportedVelocity| + |reportedVelocity - reportedCoefficient * reportedDistance| +
          |reportedCoefficient| * |distance - reportedDistance| := by rw [abs_neg, abs_mul]
      _ ≤ velocityError + |reportedVelocity - reportedCoefficient * reportedDistance| +
          |reportedCoefficient| * distanceError :=
        add_le_add (add_le_add velocityControl (le_refl _)) (mul_le_mul_of_nonneg_left distanceControl (abs_nonneg _))
      _ = _ := by ring
  have ratioIdentity : velocity / distance - reportedCoefficient =
      (velocity - reportedCoefficient * distance) / distance := by field_simp
  rw [ratioIdentity, abs_div, abs_of_pos positive]
  exact (div_le_div_of_nonneg_right residualControl positive.le).trans
    (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) residualControl) floorPositive floor)

theorem original_weighted_reports_retain_the_nonzero_rounding_term
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.OriginalWeightedCalibrationAt)
    (distance velocity lower distanceError velocityError : Real)
    (floorPositive : 0 < lower) (floor : lower ≤ distance)
    (distanceControl : |distance - readout.weightedMeanDistanceMegaparsecValue| ≤ distanceError)
    (velocityControl : |velocity - readout.weightedMeanVelocityKilometersPerSecondValue| ≤ velocityError) :
    |velocity / distance - readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue| ≤
      (velocityError + 625 * distanceError + 25 / 4) / lower := by
  have bound := actual_mean_errors_and_positive_distance_control_the_ratio distance velocity
    readout.weightedMeanDistanceMegaparsecValue readout.weightedMeanVelocityKilometersPerSecondValue
    readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue lower distanceError velocityError
    floorPositive floor distanceControl velocityControl
  rcases source with ⟨reportedDistance, reportedVelocity, reportedCoefficient, _residual, _equation⟩
  norm_num [reportedDistance, reportedVelocity, reportedCoefficient] at bound ⊢
  exact bound

theorem original_unweighted_reports_retain_the_nonzero_rounding_term
    (readout : OriginalNebularCalibrationReadout)
    (source : readout.OriginalUnweightedCalibrationAt)
    (distance velocity lower distanceError velocityError : Real)
    (floorPositive : 0 < lower) (floor : lower ≤ distance)
    (distanceControl : |distance - readout.unweightedMeanDistanceMegaparsecValue| ≤ distanceError)
    (velocityControl : |velocity - readout.unweightedMeanVelocityKilometersPerSecondValue| ≤ velocityError) :
    |velocity / distance - readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue| ≤
      (velocityError + 575 * distanceError + 3) / lower := by
  have bound := actual_mean_errors_and_positive_distance_control_the_ratio distance velocity
    readout.unweightedMeanDistanceMegaparsecValue readout.unweightedMeanVelocityKilometersPerSecondValue
    readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue lower distanceError velocityError
    floorPositive floor distanceControl velocityControl
  rcases source with ⟨reportedDistance, reportedVelocity, reportedCoefficient, _residual, _equation⟩
  have difference : readout.unweightedMeanVelocityKilometersPerSecondValue -
      readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue *
        readout.unweightedMeanDistanceMegaparsecValue = 3 := by linarith
  rw [difference] at bound
  norm_num [reportedDistance, reportedVelocity, reportedCoefficient] at bound ⊢
  exact bound

noncomputable section

-- Source pp. 55-56. The common standard magnitude is a model input, not an
-- independent determination of each nebula's true absolute luminosity.
structure SourceData where
  catalog : Finset Nat
  sample : Finset Nat
  apparentMagnitude : Nat -> Real
  observedVelocity : Nat -> Real
  rightAscension : Nat -> Real
  declination : Nat -> Real
  standardAbsoluteMagnitude : Real
  solarSpeed : Real
  solarRightAscension : Real
  solarDeclination : Real

def SourceData.distanceParsec (source : SourceData) (object : Nat) : Real :=
  (10 : Real) ^ (1 + (source.apparentMagnitude object - source.standardAbsoluteMagnitude) / 5)

def SourceData.solarMotionProjection (source : SourceData) (object : Nat) : Real :=
  source.solarSpeed *
    (Real.cos source.solarDeclination * Real.cos (source.declination object) *
        Real.cos (source.rightAscension object - source.solarRightAscension) +
      Real.sin source.solarDeclination * Real.sin (source.declination object))

-- This is the first-order radial observer correction. Solar motion towards
-- a source contributes negatively to its heliocentric recession velocity.
def SourceData.toData (source : SourceData) : Data Nat where
  sample := source.sample
  distance object := source.distanceParsec object / 1000000
  observedVelocity := source.observedVelocity
  solarReflex object := -source.solarMotionProjection object

def SourceData.SourceSelectionAt (source : SourceData) : Prop :=
  source.catalog.card = 43 ∧ 5194 ∈ source.catalog ∧
    source.sample = source.catalog.erase 5194 ∧ 5195 ∈ source.sample

theorem the_actual_distance_is_positive (source : SourceData) (object : Nat) :
    0 < source.distanceParsec object ∧ 0 < source.toData.distance object := by
  have positive : 0 < source.distanceParsec object := Real.rpow_pos_of_pos (by norm_num) _
  exact ⟨positive, div_pos positive (by norm_num)⟩

theorem the_actual_distance_obeys_the_magnitude_formula (source : SourceData) (object : Nat) :
    Real.logb 10 (source.distanceParsec object) =
      1 + (source.apparentMagnitude object - source.standardAbsoluteMagnitude) / 5 :=
  Real.logb_rpow (by norm_num) (by norm_num)

theorem the_original_standard_magnitude_gives_the_printed_distance_formula
    (source : SourceData) (object : Nat) (standard : source.standardAbsoluteMagnitude = -(76 / 5 : Real)) :
    Real.logb 10 (source.distanceParsec object) = source.apparentMagnitude object / 5 + 101 / 25 := by
  rw [the_actual_distance_obeys_the_magnitude_formula, standard]
  ring

theorem the_corrected_velocity_adds_the_selected_solar_motion_projection
    (source : SourceData) (object : Nat) :
    source.toData.correctedVelocity object = source.observedVelocity object + source.solarMotionProjection object := by
  dsimp [Data.correctedVelocity, SourceData.toData]
  ring

theorem the_catalog_exclusion_derives_the_actual_forty_two_object_sample
    (source : SourceData) (selection : source.SourceSelectionAt) : source.sample.card = 42 := by
  rw [selection.2.2.1, Finset.card_erase_of_mem selection.2.1, selection.1]

theorem the_source_selected_photometric_data_are_a_physical_finite_sample
    (source : SourceData) (selection : source.SourceSelectionAt) : source.toData.PhysicalSample := by
  refine ⟨?_, fun object _member => (the_actual_distance_is_positive source object).2⟩
  apply Finset.card_pos.mp
  change 0 < source.sample.card
  rw [the_catalog_exclusion_derives_the_actual_forty_two_object_sample source selection]
  norm_num

-- Sensitivity of the original magnitude-distance prescription. Shifting
-- the assumed magnitude does not certify new data-to-report error bounds or
-- replace the historical M=-15.2 calibration by another source claim.
def SourceData.shiftStandardMagnitude (source : SourceData) (shift : Real) : SourceData :=
  { source with standardAbsoluteMagnitude := source.standardAbsoluteMagnitude + shift }

def magnitudeDistanceScale (shift : Real) : Real := (10 : Real) ^ (-shift / 5)

theorem the_photometric_calibration_factor_is_positive (shift : Real) :
    0 < magnitudeDistanceScale shift := Real.rpow_pos_of_pos (by norm_num) _

theorem every_positive_distance_scale_has_a_standard_magnitude_shift
    (scale : Real) (positive : 0 < scale) :
    magnitudeDistanceScale (-5 * Real.logb 10 scale) = scale := by
  have exponent : -(-5 * Real.logb 10 scale) / 5 = Real.logb 10 scale := by ring
  rw [magnitudeDistanceScale, exponent]
  exact Real.rpow_logb (by norm_num) (by norm_num) positive

theorem shifting_the_assumed_magnitude_rescales_every_assigned_distance
    (source : SourceData) (shift : Real) (object : Nat) :
    (SourceData.shiftStandardMagnitude source shift).distanceParsec object =
      magnitudeDistanceScale shift * source.distanceParsec object := by
  have exponent :
      1 + (source.apparentMagnitude object - (source.standardAbsoluteMagnitude + shift)) / 5 =
        -shift / 5 + (1 + (source.apparentMagnitude object - source.standardAbsoluteMagnitude) / 5) := by ring
  simp only [SourceData.distanceParsec, SourceData.shiftStandardMagnitude, exponent, magnitudeDistanceScale,
    Real.rpow_add (by norm_num : (0 : Real) < 10)]

theorem the_whole_photometric_data_change_only_by_distance_rescaling
    (source : SourceData) (shift : Real) :
    (SourceData.shiftStandardMagnitude source shift).toData = Data.rescaleDistance source.toData (magnitudeDistanceScale shift) := by
  have distances :
      (fun object => (SourceData.shiftStandardMagnitude source shift).distanceParsec object / 1000000) =
        (fun object => magnitudeDistanceScale shift * (source.distanceParsec object / 1000000)) := by
    funext object
    rw [shifting_the_assumed_magnitude_rescales_every_assigned_distance]
    ring
  change Data.mk source.sample _ source.observedVelocity _ =
    Data.mk source.sample _ source.observedVelocity _
  rw [distances]
  rfl

theorem the_catalog_selection_is_unchanged_by_magnitude_calibration
    (source : SourceData) (shift : Real) :
    (SourceData.shiftStandardMagnitude source shift).SourceSelectionAt ↔ source.SourceSelectionAt := Iff.rfl

theorem the_source_selected_unweighted_estimator_tracks_the_assumed_magnitude
    (source : SourceData) (selection : source.SourceSelectionAt) (shift : Real) :
    (SourceData.shiftStandardMagnitude source shift).toData.unweightedCoefficient =
      source.toData.unweightedCoefficient / magnitudeDistanceScale shift := by
  rw [the_whole_photometric_data_change_only_by_distance_rescaling]
  exact the_unweighted_coefficient_has_inverse_calibration_dependence source.toData
    (magnitudeDistanceScale shift) (the_photometric_calibration_factor_is_positive shift)
    (the_source_selected_photometric_data_are_a_physical_finite_sample source selection)

structure ReportErrors where
  weightedDistance : Real
  weightedVelocity : Real
  unweightedDistance : Real
  unweightedVelocity : Real

-- These are explicit data-to-report controls, not statistical independence
-- assumptions or certified errors on the underlying cosmic expansion rate.
def SourceData.ReportsControlledAt (source : SourceData)
    (readout : OriginalNebularCalibrationReadout) (errors : ReportErrors) : Prop :=
  |source.toData.meanDistance - readout.weightedMeanDistanceMegaparsecValue| ≤ errors.weightedDistance ∧
    |source.toData.meanVelocity - readout.weightedMeanVelocityKilometersPerSecondValue| ≤ errors.weightedVelocity ∧
      |source.toData.unweightedMeanDistance - readout.unweightedMeanDistanceMegaparsecValue| ≤ errors.unweightedDistance ∧
        |source.toData.unweightedMeanVelocity - readout.unweightedMeanVelocityKilometersPerSecondValue| ≤ errors.unweightedVelocity

def SourceData.ActualMeanCalibrationAt (source : SourceData)
    (readout : OriginalNebularCalibrationReadout) (errors : ReportErrors) : Prop :=
  source.toData.PhysicalSample ∧ source.sample.card = 42 ∧
    source.toData.meanVelocity / source.toData.meanDistance = source.toData.meanCoefficient ∧
      source.toData.unweightedMeanVelocity / source.toData.unweightedMeanDistance = source.toData.unweightedCoefficient ∧
        source.toData.weightedResidual source.toData.meanCoefficient = 0 ∧
          |source.toData.meanCoefficient - readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue| ≤
            (errors.weightedVelocity + 625 * errors.weightedDistance + 25 / 4) / source.toData.meanDistance ∧
              |source.toData.unweightedCoefficient - readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue| ≤
                (errors.unweightedVelocity + 575 * errors.unweightedDistance + 3) / source.toData.unweightedMeanDistance

theorem actual_photometric_data_and_report_controls_derive_the_rounded_calibration
    (source : SourceData) (selection : source.SourceSelectionAt)
    (readout : OriginalNebularCalibrationReadout) (reports : readout.SourceFormulaAt)
    (errors : ReportErrors) (controlled : source.ReportsControlledAt readout errors) :
    source.ActualMeanCalibrationAt readout errors := by
  have physical := the_source_selected_photometric_data_are_a_physical_finite_sample source selection
  have positive := the_actual_weighted_and_unweighted_mean_distances_are_positive source.toData physical
  have weightedRatio := the_ratio_of_actual_weighted_means_is_the_coefficient source.toData physical
  have unweightedRatio := the_unweighted_mean_ratio_uses_the_same_corrected_velocity_data source.toData physical
  have weighted := original_weighted_reports_retain_the_nonzero_rounding_term
    readout reports.2.2.2.2.2.2.1 source.toData.meanDistance source.toData.meanVelocity
    source.toData.meanDistance errors.weightedDistance errors.weightedVelocity
    positive.1 (le_refl _) controlled.1 controlled.2.1
  have unweighted := original_unweighted_reports_retain_the_nonzero_rounding_term
    readout reports.2.2.2.2.2.2.2.1 source.toData.unweightedMeanDistance source.toData.unweightedMeanVelocity
    source.toData.unweightedMeanDistance errors.unweightedDistance errors.unweightedVelocity
    positive.2 (le_refl _) controlled.2.2.1 controlled.2.2.2
  rw [weightedRatio] at weighted
  rw [unweightedRatio] at unweighted
  exact ⟨physical, the_catalog_exclusion_derives_the_actual_forty_two_object_sample source selection,
    weightedRatio, unweightedRatio, the_mean_coefficient_has_zero_weighted_mean_residual source.toData physical,
    weighted, unweighted⟩

end
end NebularMeanCalibration

/--
Paper-local physical data and proposition-valued relations. No calculation,
observation, or causal conclusion is stored as a proof field.
-/
structure ExpandingUniverseFramework (T : LemaitreTypes) where
  description : T.Description
  cosmos : T.Cosmos
  geometry : T.Geometry
  matter : T.Matter
  radiation : T.Radiation
  earlierTime : T.Time
  laterTime : T.Time
  earlierRadius : T.Radius
  laterRadius : T.Radius
  asymptoticRadius : T.Radius
  emittedProperPeriod : T.Period
  observedProperPeriod : T.Period
  equivalentDopplerVelocity : T.Velocity
  nearbySourceDistance : T.Distance
  lightSignal : T.LightSignal
  nebulaSample : T.NebulaSample
  nebularDistanceData : T.DistanceData
  nebularVelocityData : T.VelocityData
  redshiftRelation : T.Relation
  velocityDistanceRelation : T.Relation
  cosmologicalParameter : T.Parameter
  totalMassParameter : T.Parameter
  expansionRateParameter : T.Parameter
  radiusEstimateParameter : T.Parameter
  expansionRegime : T.Regime
  astronomicalRegime : T.Regime

  /-- Length-valued proper time in interval (1), with `c = 1` in the
  field equations. The observational velocity conversion keeps `c` explicit. -/
  properTimeValue : T.Time -> ℝ
  radiusValue : T.Radius -> ℝ
  periodValue : T.Period -> ℝ
  velocityValue : T.Velocity -> ℝ
  distanceValue : T.Distance -> ℝ
  parameterValue : T.Parameter -> ℝ
  speedOfLightValue : ℝ
  radiusHistoryValue : ℝ -> ℝ
  densityHistoryValue : ℝ -> ℝ
  radiationPressureHistoryValue : ℝ -> ℝ
  gravitationalCouplingValue : ℝ
  matterIntegrationValue : ℝ
  radiationIntegrationValue : ℝ
  evolutionTimeDomain : Set ℝ
  originalNebularCalibrationReadout : OriginalNebularCalibrationReadout
  radialVelocityCatalogCountAt : T.VelocityData → Nat
  selectedCommonNebulaCountAt : T.NebulaSample → Nat
  nebulaMembersAt : T.NebulaSample -> Finset Nat
  velocityCatalogMembersAt : T.VelocityData -> Finset Nat
  nebularApparentMagnitudeAt : T.DistanceData -> Nat -> Real
  nebularObservedVelocityAt : T.VelocityData -> Nat -> Real
  nebularRightAscensionRadianAt : Nat -> Real
  nebularDeclinationRadianAt : Nat -> Real
  nebularMeanReportErrors : NebularMeanCalibration.ReportErrors
  /-- Printed mean reports; the actual means are computed from the selected
  photometric and velocity functions and related by explicit error bounds. -/
  weightedMeanDistanceMegaparsecAt : T.DistanceData → ℝ
  weightedMeanVelocityKilometersPerSecondAt : T.VelocityData → ℝ
  unweightedMeanDistanceMegaparsecAt : T.DistanceData → ℝ
  unweightedMeanVelocityKilometersPerSecondAt : T.VelocityData → ℝ
  reportedWeightedExpansionRateKilometersPerSecondPerMegaparsecAt :
    T.Parameter → ℝ
  reportedUnweightedExpansionRateKilometersPerSecondPerMegaparsecAt :
    T.Parameter → ℝ
  reportedInitialRadiusEstimateParsecAt : T.Parameter → ℝ

  descriptionValidAt : T.Description → T.Regime → Prop
  allSpatialPositionsEquivalentAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  noDistinguishedSpatialCenterAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  homogeneousPositiveCurvatureAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  deSitterCoordinatesIntroduceSpuriousCenterAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  homogeneityPreservingSlicingMakesRadiusVariableAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  uniformNebularMatterAt : T.Matter → T.Cosmos → T.Regime → Prop
  localCondensationsNeglectedAt :
    T.Matter → T.Cosmos → T.Regime → Prop
  densityUniformInSpaceAt :
    T.Matter → T.Cosmos → T.Regime → Prop
  pressureUniformInSpaceAt :
    T.Matter → T.Cosmos → T.Regime → Prop
  relativisticFieldEquationsApplicableAt :
    T.Geometry → T.Matter → T.Cosmos → T.Regime → Prop
  radiusRepresentsSpatialScaleAt :
    T.Radius → T.Geometry → T.Cosmos → T.Time → T.Regime → Prop
  timeEarlierThan : T.Time → T.Time → Prop
  radiusHistoryValueRepresentsSelectedSolutionAt :
    (ℝ -> ℝ) -> T.Geometry -> T.Matter -> T.Cosmos -> T.Regime -> Prop
  properPeriodsOfLightSignalAt :
    T.Period -> T.Period -> T.LightSignal -> T.Regime -> Prop
  equivalentDopplerVelocityForSignalAt :
    T.Velocity -> T.LightSignal -> T.Cosmos -> T.Regime -> Prop
  nearbySourceDistanceForSignalAt :
    T.Distance -> T.LightSignal -> T.Cosmos -> T.Regime -> Prop

  variableRadiusLineElementObtainedAt :
    T.Geometry → T.Cosmos → T.Regime → Prop
  fieldEquationsReducedAt :
    T.Geometry → T.Matter → T.Cosmos → T.Parameter →
      T.Regime → Prop
  energyConservationEquationObtainedAt :
    T.Geometry → T.Matter → T.Cosmos → T.Regime → Prop
  radiationPressureRetainedInGeneralEquationsAt :
    T.Radiation → T.Cosmos → T.Regime → Prop
  matterPressureNeglectedForAstronomyAt :
    T.Matter → T.Cosmos → T.Regime → Prop

  totalMassConstantAt :
    T.Parameter → T.Matter → T.Cosmos → T.Regime → Prop
  constantMassDensityScalingObtainedAt :
    T.Parameter → T.Matter → T.Radius → T.Regime → Prop
  radiusEvolutionIntegralObtainedAt :
    T.Geometry → T.Matter → T.Cosmos → T.Regime → Prop
  asymptoticInitialRadiusAtPastInfinityAt :
    T.Radius → T.Cosmos → T.Regime → Prop
  selectedRadiusHistoryRealizesNonstationarySolutionAt :
    T.Geometry → T.Matter → T.Cosmos →
      T.Radius → T.Time → T.Radius → T.Time → T.Regime → Prop
  radiusIncreasesBetweenAt :
    T.Cosmos → T.Radius → T.Time → T.Radius → T.Time →
      T.Regime → Prop
  radiusIncreasesWithoutLimitAt :
    T.Cosmos → T.Radius → T.Regime → Prop
  homogeneousCosmicExpansionAt :
    T.Cosmos → T.Radius → T.Time → T.Radius → T.Time →
      T.Regime → Prop

  lightRayEquationObtainedAt :
    T.LightSignal → T.Geometry → T.Cosmos → T.Regime → Prop
  observedToEmittedPeriodRatioEqualsRadiusRatioAt :
    T.LightSignal → T.Radius → T.Radius → T.Regime → Prop
  apparentRedshiftDueToExpansionAt :
    T.Relation → T.LightSignal → T.Cosmos → T.Regime → Prop
  nearSourceVelocityDistanceRelationObtainedAt :
    T.Relation → T.Cosmos → T.Regime → Prop
  nebularRecessionIsCosmicExpansionEffectAt :
    T.Relation → T.Cosmos → T.Regime → Prop

  sampleContainsFortyTwoNebulaeAt :
    T.NebulaSample → T.Regime → Prop
  nebularDistanceDataAssignedAt :
    T.DistanceData → T.NebulaSample → T.Regime → Prop
  nebularRadialVelocityDataAssignedAt :
    T.VelocityData → T.NebulaSample → T.Regime → Prop
  distanceAndVelocityErrorsConsiderableAt :
    T.NebulaSample → T.Regime → Prop
  proportionalVelocityDistanceRelationAssumedAt :
    T.Relation → T.NebulaSample → T.Regime → Prop
  exactVelocityDistanceLawEmpiricallyEstablishedAt :
    T.Relation → T.NebulaSample → T.Regime → Prop
  expansionRateCalibratedAt :
    T.Parameter → T.Relation → T.NebulaSample → T.Regime → Prop
  calibrationRestrictedToSelectedSampleAt :
    T.Relation → T.NebulaSample → T.Regime → Prop
  roughlyLinearVelocityDistanceRelationAt :
    T.Relation → T.Parameter → T.NebulaSample → T.Regime → Prop
  cosmicRadiusEstimatedAt :
    T.Parameter → T.Parameter → T.Cosmos → T.Regime → Prop

  radiationPressureDoesWorkDuringExpansionAt :
    T.Radiation → T.Cosmos → T.Regime → Prop
  causeOfExpansionEstablishedAt : T.Cosmos → T.Regime → Prop
  radiationOriginOfExpansionSuggestedAt :
    T.Radiation → T.Cosmos → T.Regime → Prop
  radiationOriginOfExpansionDerivedAt :
    T.Radiation → T.Cosmos → T.Regime → Prop

  theoryUsesSelectedExpansionModelAt :
    LemaitreTheory →
      HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      Prop
  selectedExpansionModelRepresentsWorldAt :
    HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      LemaitreWorld → Prop
  theoryAcceptsSharedClaimAt :
    LemaitreTheory →
      HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      HomogeneousCosmicExpansionClaim → Prop
  worldRealizesSharedClaimAt :
    LemaitreWorld →
      HomogeneousCosmicExpansionModel
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime →
      HomogeneousCosmicExpansionClaim → Prop

  theoryUsesSelectedCalibrationModelAt :
    LemaitreTheory →
      NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Parameter (T.Regime × T.Regime) →
      Prop
  selectedCalibrationModelRepresentsWorldAt :
    NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Parameter (T.Regime × T.Regime) →
      LemaitreWorld → Prop
  theoryAcceptsCalibrationClaimAt :
    LemaitreTheory →
      NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Parameter (T.Regime × T.Regime) →
      NebularDistanceVelocityCalibrationClaim → Prop
  worldRealizesCalibrationClaimAt :
    LemaitreWorld →
      NebularDistanceVelocityCalibrationModel
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Parameter (T.Regime × T.Regime) →
      NebularDistanceVelocityCalibrationClaim → Prop

namespace ExpandingUniverseFramework

variable {T : LemaitreTypes}

/-! ## Journal pages 55-56: selected observational calibration -/

noncomputable def nebularMeanSourceData (framework : ExpandingUniverseFramework T) :
    NebularMeanCalibration.SourceData where
  catalog := framework.velocityCatalogMembersAt framework.nebularVelocityData
  sample := framework.nebulaMembersAt framework.nebulaSample
  apparentMagnitude := framework.nebularApparentMagnitudeAt framework.nebularDistanceData
  observedVelocity := framework.nebularObservedVelocityAt framework.nebularVelocityData
  rightAscension := framework.nebularRightAscensionRadianAt
  declination := framework.nebularDeclinationRadianAt
  standardAbsoluteMagnitude := framework.originalNebularCalibrationReadout.standardAbsoluteMagnitudeValue
  solarSpeed := framework.originalNebularCalibrationReadout.solarVelocityKilometersPerSecondValue
  solarRightAscension := framework.originalNebularCalibrationReadout.solarRightAscensionDegreesValue * Real.pi / 180
  solarDeclination := framework.originalNebularCalibrationReadout.solarDeclinationDegreesValue * Real.pi / 180

noncomputable def ActualNebularMeanInputs (framework : ExpandingUniverseFramework T) : Prop :=
  framework.nebularMeanSourceData.SourceSelectionAt ∧
    framework.nebularMeanSourceData.ReportsControlledAt
      framework.originalNebularCalibrationReadout framework.nebularMeanReportErrors

noncomputable def EstablishedActualNebularMeanCalibration
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.nebularMeanSourceData.ActualMeanCalibrationAt
    framework.originalNebularCalibrationReadout framework.nebularMeanReportErrors

/-- The original numerical readout is attached to the paper's selected
velocity catalog, common sample, assigned datasets, fitted coefficient, and
asymptotic-radius estimate. -/
def SelectedOriginalNebularCalibrationFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  let readout := framework.originalNebularCalibrationReadout
  readout.SourceFormulaAt ∧
    readout.radialVelocityCatalogCount =
        framework.radialVelocityCatalogCountAt
          framework.nebularVelocityData ∧
      readout.selectedCommonNebulaCount =
          framework.selectedCommonNebulaCountAt framework.nebulaSample ∧
        readout.weightedMeanDistanceMegaparsecValue =
            framework.weightedMeanDistanceMegaparsecAt
              framework.nebularDistanceData ∧
          readout.weightedMeanVelocityKilometersPerSecondValue =
              framework.weightedMeanVelocityKilometersPerSecondAt
                framework.nebularVelocityData ∧
            readout.unweightedMeanDistanceMegaparsecValue =
                framework.unweightedMeanDistanceMegaparsecAt
                  framework.nebularDistanceData ∧
              readout.unweightedMeanVelocityKilometersPerSecondValue =
                  framework.unweightedMeanVelocityKilometersPerSecondAt
                    framework.nebularVelocityData ∧
                readout.weightedExpansionRateKilometersPerSecondPerMegaparsecValue =
                    framework.reportedWeightedExpansionRateKilometersPerSecondPerMegaparsecAt
                        framework.expansionRateParameter ∧
                  readout.unweightedExpansionRateKilometersPerSecondPerMegaparsecValue =
                      framework.reportedUnweightedExpansionRateKilometersPerSecondPerMegaparsecAt
                          framework.expansionRateParameter ∧
                    readout.asymptoticInitialRadiusParsecValue =
                        framework.reportedInitialRadiusEstimateParsecAt
                          framework.radiusEstimateParameter

theorem actual_selected_data_and_original_reports_derive_mean_calibration
    (framework : ExpandingUniverseFramework T)
    (original : framework.SelectedOriginalNebularCalibrationFormulaAt)
    (inputs : framework.ActualNebularMeanInputs) : framework.EstablishedActualNebularMeanCalibration :=
  NebularMeanCalibration.actual_photometric_data_and_report_controls_derive_the_rounded_calibration
    framework.nebularMeanSourceData inputs.1 framework.originalNebularCalibrationReadout original.1
    framework.nebularMeanReportErrors inputs.2

/-! ## Equations (21)-(23): exact redshift and nearby-source approximation -/

/-- The selected cosmic-radius rate `R'` at one proper time. The nearby-source
formula separately requires differentiability so `deriv` is not used through
its totalized fallback. -/
noncomputable def radiusRateValueAt
    (framework : ExpandingUniverseFramework T) (time : T.Time) : ℝ :=
  deriv framework.radiusHistoryValue (framework.properTimeValue time)

/-- The numerical radius history is tied to Lemaître's selected expanding
solution and to the two source-selected radius-time points. -/
def SelectedRadiusHistoryValueFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.radiusHistoryValueRepresentsSelectedSolutionAt
      framework.radiusHistoryValue framework.geometry framework.matter
        framework.cosmos framework.expansionRegime ∧
    framework.radiusValue framework.earlierRadius =
      framework.radiusHistoryValue
        (framework.properTimeValue framework.earlierTime) ∧
      framework.radiusValue framework.laterRadius =
        framework.radiusHistoryValue
          (framework.properTimeValue framework.laterTime)

/-- The selected constant-mass branch has a positive radius at emission and
an actually larger radius at observation, rather than merely carrying a
predicate named for radius increase. -/
def SelectedIncreasingRadiusValueAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  0 < framework.radiusValue framework.earlierRadius ∧
    framework.radiusValue framework.earlierRadius <
      framework.radiusValue framework.laterRadius

/-! ## Journal pages 52-54: field equations and matter/radiation scaling -/

/-- The same history used by the light-period calculation, in the length
time coordinate of interval (1). Density is total energy density; pressure
is retained as radiation pressure before the astronomical approximation. -/
def toHomogeneousFluidHistory
    (framework : ExpandingUniverseFramework T) : HomogeneousFluidHistory where
  radius := framework.radiusHistoryValue
  density := framework.densityHistoryValue
  pressure := framework.radiationPressureHistoryValue
  curvatureSpeed := 1
  coupling := framework.gravitationalCouplingValue
  cosmologicalTerm := framework.parameterValue framework.cosmologicalParameter

def EquationTwoConstraintAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : Prop :=
  3 * framework.toHomogeneousFluidHistory.rate time ^ 2 /
      framework.radiusHistoryValue time ^ 2 +
    3 / framework.radiusHistoryValue time ^ 2 =
      framework.parameterValue framework.cosmologicalParameter +
        framework.gravitationalCouplingValue * framework.densityHistoryValue time

def EquationThreePressureAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : Prop :=
  2 * framework.toHomogeneousFluidHistory.acceleration time /
      framework.radiusHistoryValue time +
    framework.toHomogeneousFluidHistory.rate time ^ 2 /
      framework.radiusHistoryValue time ^ 2 +
    1 / framework.radiusHistoryValue time ^ 2 =
      framework.parameterValue framework.cosmologicalParameter -
        framework.gravitationalCouplingValue * framework.radiationPressureHistoryValue time

def EquationFourEnergyConservationAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : Prop :=
  deriv framework.densityHistoryValue time +
    3 * framework.toHomogeneousFluidHistory.rate time /
      framework.radiusHistoryValue time *
        (framework.densityHistoryValue time +
          framework.radiationPressureHistoryValue time) = 0

/-- The literal general equations hold on an open regular time domain.
The two finite-time radius readouts belong to this very history; the
asymptotic past radius is a distinct datum, not an emission event. -/
def GeneralFieldEquationFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  0 < framework.gravitationalCouplingValue ∧
    IsOpen framework.evolutionTimeDomain ∧
      (∀ time ∈ framework.evolutionTimeDomain,
        framework.toHomogeneousFluidHistory.RegularAt time ∧
          framework.EquationTwoConstraintAt time ∧
            framework.EquationThreePressureAt time) ∧
        framework.properTimeValue framework.earlierTime ∈ framework.evolutionTimeDomain ∧
          framework.properTimeValue framework.laterTime ∈ framework.evolutionTimeDomain ∧
            framework.properTimeValue framework.earlierTime <
              framework.properTimeValue framework.laterTime ∧
                framework.SelectedRadiusHistoryValueFormulaAt

def FieldEquationsAndConservationFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.GeneralFieldEquationFormulaAt ∧
    ∀ time ∈ framework.evolutionTimeDomain,
      framework.EquationFourEnergyConservationAt time

theorem equation_two_realizes_actual_shared_constraint
    (framework : ExpandingUniverseFramework T) (time : ℝ)
    (positiveRadius : 0 < framework.radiusHistoryValue time)
    (equation : framework.EquationTwoConstraintAt time) :
    framework.toHomogeneousFluidHistory.ConstraintAt time := by
  have nonzero := ne_of_gt positiveRadius
  dsimp [EquationTwoConstraintAt] at equation
  field_simp at equation
  dsimp [HomogeneousFluidHistory.ConstraintAt, HomogeneousFluidHistory.constraintResidual,
    toHomogeneousFluidHistory]
  dsimp [toHomogeneousFluidHistory, HomogeneousFluidHistory.rate] at equation ⊢
  nlinarith [equation]

theorem equation_three_realizes_actual_shared_pressure_equation
    (framework : ExpandingUniverseFramework T) (time : ℝ)
    (positiveRadius : 0 < framework.radiusHistoryValue time)
    (equation : framework.EquationThreePressureAt time) :
    framework.toHomogeneousFluidHistory.PressureEquationAt time := by
  have nonzero := ne_of_gt positiveRadius
  dsimp [EquationThreePressureAt] at equation
  field_simp at equation
  dsimp [HomogeneousFluidHistory.PressureEquationAt, HomogeneousFluidHistory.pressureResidual,
    toHomogeneousFluidHistory]
  dsimp [toHomogeneousFluidHistory, HomogeneousFluidHistory.rate,
    HomogeneousFluidHistory.acceleration] at equation ⊢
  nlinarith [equation]

theorem general_field_equations_exhibit_actual_fluid_evolution
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.toHomogeneousFluidHistory.NonvacuousHomogeneousFluidEvolutionAt time := by
  rcases equations with ⟨couplingPositive, domainOpen, evolution, _points⟩
  have regular := (evolution time inDomain).1
  have constraintNear :=
    framework.toHomogeneousFluidHistory.constraint_on_open_domain_holds_near
      framework.evolutionTimeDomain domainOpen
      (fun nearby nearbyInDomain => framework.equation_two_realizes_actual_shared_constraint
        nearby (evolution nearby nearbyInDomain).1.1 (evolution nearby nearbyInDomain).2.1)
      time inDomain
  exact framework.toHomogeneousFluidHistory.field_equations_realize_nonvacuous_fluid_evolution
    time ⟨by norm_num [toHomogeneousFluidHistory], couplingPositive⟩ regular constraintNear
    (framework.equation_three_realizes_actual_shared_pressure_equation
      time regular.1 (evolution time inDomain).2.2)

/-- Equation (4) follows from the actual field equations on the regular
domain, including at a turning point. Cancelling the rate in the converse
argument requires a nonzero rate at that point. -/
theorem general_field_equations_imply_equation_four
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.EquationFourEnergyConservationAt time := by
  have actual := framework.general_field_equations_exhibit_actual_fluid_evolution
    equations time inDomain
  have nonzero : framework.radiusHistoryValue time ≠ 0 := ne_of_gt actual.2.1.1
  have conservation := actual.2.2.2.2
  dsimp [HomogeneousFluidHistory.EnergyConservationAt,
    HomogeneousFluidHistory.energyResidual, HomogeneousFluidHistory.rate,
    toHomogeneousFluidHistory] at conservation
  dsimp [EquationFourEnergyConservationAt, HomogeneousFluidHistory.rate,
    toHomogeneousFluidHistory]
  field_simp
  nlinarith [conservation]

/-- Equations (6), (8), and the simply elliptic volume `pi^2 R^3`.
`alpha` fixes matter mass, while `beta` separately fixes radiation pressure.
The original integration is an explicit input; the density and expansion
consequences are derived below. -/
def ConstantMassMatterRadiationScalingAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  0 < framework.matterIntegrationValue ∧
    0 ≤ framework.radiationIntegrationValue ∧
      framework.parameterValue framework.totalMassParameter =
        Real.pi ^ 2 * framework.matterIntegrationValue /
          framework.gravitationalCouplingValue ∧
        ∀ time ∈ framework.evolutionTimeDomain,
          framework.gravitationalCouplingValue *
              (framework.densityHistoryValue time -
                3 * framework.radiationPressureHistoryValue time) =
            framework.matterIntegrationValue / framework.radiusHistoryValue time ^ 3 ∧
              framework.gravitationalCouplingValue *
                  framework.radiationPressureHistoryValue time =
                framework.radiationIntegrationValue / framework.radiusHistoryValue time ^ 4

noncomputable def totalMatterMassValueAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : ℝ :=
  Real.pi ^ 2 * framework.radiusHistoryValue time ^ 3 *
    (framework.densityHistoryValue time - 3 * framework.radiationPressureHistoryValue time)

noncomputable def totalRadiationEnergyValueAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : ℝ :=
  Real.pi ^ 2 * framework.radiusHistoryValue time ^ 3 *
    (3 * framework.radiationPressureHistoryValue time)

/-- Equations (14)-(16), the p. 57 integral, and the conclusion on p. 58.
These are the actual selected dust-branch obligations, not a proof of the
implicit solution. `R0` is approached only at past infinity, while every
finite-time radius is strictly larger. -/
def SelectedAsymptoticDustBranchFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  0 < framework.radiusValue framework.asymptoticRadius ∧
    framework.radiationIntegrationValue = 0 ∧
      framework.matterIntegrationValue =
        2 * framework.radiusValue framework.asymptoticRadius ∧
        framework.parameterValue framework.cosmologicalParameter =
          1 / framework.radiusValue framework.asymptoticRadius ^ 2 ∧
          framework.evolutionTimeDomain = Set.univ ∧
            (∀ time,
              framework.radiusValue framework.asymptoticRadius <
                  framework.radiusHistoryValue time ∧
                0 < framework.toHomogeneousFluidHistory.rate time) ∧
              Filter.Tendsto framework.radiusHistoryValue Filter.atBot
                (nhds (framework.radiusValue framework.asymptoticRadius)) ∧
                Filter.Tendsto framework.radiusHistoryValue Filter.atTop Filter.atTop

theorem selected_asymptotic_branch_separates_finite_and_past_radii
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (branch : framework.SelectedAsymptoticDustBranchFormulaAt) :
    framework.radiusValue framework.asymptoticRadius <
        framework.radiusValue framework.earlierRadius ∧
      framework.radiusValue framework.asymptoticRadius <
        framework.radiusValue framework.laterRadius := by
  rcases equations with ⟨_coupling, _open, _field, _earlier, _later, _ordered, calibrated⟩
  rcases branch with ⟨_positive, _dust, _alpha, _lambda, _domain, finite, _limits⟩
  rw [calibrated.2.1, calibrated.2.2]
  exact ⟨(finite _).1, (finite _).1⟩

/-- Positive derivative on the selected full history, not the name of a
branch, gives increasing emission/observation radius values. -/
theorem selected_asymptotic_branch_has_increasing_finite_radius_values
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (branch : framework.SelectedAsymptoticDustBranchFormulaAt) :
    framework.SelectedIncreasingRadiusValueAt := by
  rcases equations with ⟨_coupling, _open, _field, _earlier, _later, ordered, calibrated⟩
  rcases branch with ⟨positive, _dust, _alpha, _lambda, _domain, finite, _limits⟩
  have increasing : StrictMono framework.radiusHistoryValue :=
    strictMono_of_deriv_pos (fun time => (finite time).2)
  dsimp [SelectedIncreasingRadiusValueAt]
  rw [calibrated.2.1, calibrated.2.2]
  exact ⟨lt_trans positive (finite _).1, increasing ordered⟩

def EquationNineTotalEnergyDensityAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : Prop :=
  framework.gravitationalCouplingValue * framework.densityHistoryValue time =
    framework.matterIntegrationValue / framework.radiusHistoryValue time ^ 3 +
      3 * framework.radiationIntegrationValue / framework.radiusHistoryValue time ^ 4

def EquationTenExpansionAt
    (framework : ExpandingUniverseFramework T) (time : ℝ) : Prop :=
  framework.toHomogeneousFluidHistory.rate time ^ 2 /
      framework.radiusHistoryValue time ^ 2 =
    framework.parameterValue framework.cosmologicalParameter / 3 -
      1 / framework.radiusHistoryValue time ^ 2 +
        framework.matterIntegrationValue / (3 * framework.radiusHistoryValue time ^ 3) +
          framework.radiationIntegrationValue / framework.radiusHistoryValue time ^ 4

theorem matter_and_radiation_scaling_give_equation_nine
    (framework : ExpandingUniverseFramework T)
    (scaling : framework.ConstantMassMatterRadiationScalingAt)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.EquationNineTotalEnergyDensityAt time := by
  rcases scaling.2.2.2 time inDomain with ⟨matter, radiation⟩
  dsimp [EquationNineTotalEnergyDensityAt]
  linear_combination matter + 3 * radiation

theorem matter_scaling_and_constraint_give_equation_ten
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (scaling : framework.ConstantMassMatterRadiationScalingAt)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.EquationTenExpansionAt time := by
  have constraint := (equations.2.2.1 time inDomain).2.1
  have density := framework.matter_and_radiation_scaling_give_equation_nine
    scaling time inDomain
  have nonzero : framework.radiusHistoryValue time ≠ 0 :=
    ne_of_gt (equations.2.2.1 time inDomain).1.1
  dsimp [EquationTwoConstraintAt] at constraint
  dsimp [EquationTenExpansionAt]
  calc
    _ = framework.parameterValue framework.cosmologicalParameter / 3 -
        1 / framework.radiusHistoryValue time ^ 2 +
          (framework.gravitationalCouplingValue * framework.densityHistoryValue time) / 3 := by
            linear_combination (1 / 3 : ℝ) * constraint
    _ = _ := by
      rw [show framework.gravitationalCouplingValue * framework.densityHistoryValue time = _
        from density]
      field_simp
      ring

theorem matter_scaling_fixes_actual_total_mass
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (scaling : framework.ConstantMassMatterRadiationScalingAt)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.totalMatterMassValueAt time =
      framework.parameterValue framework.totalMassParameter := by
  have nonzero : framework.radiusHistoryValue time ≠ 0 :=
    ne_of_gt (equations.2.2.1 time inDomain).1.1
  have mass := (scaling.2.2.2 time inDomain).1
  have multiplied := (eq_div_iff (pow_ne_zero 3 nonzero)).mp mass
  rw [scaling.2.2.1]
  apply (eq_div_iff (ne_of_gt equations.1)).2
  dsimp [totalMatterMassValueAt]
  linear_combination Real.pi ^ 2 * multiplied

theorem constant_matter_scaling_conserves_mass_between_times
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (scaling : framework.ConstantMassMatterRadiationScalingAt)
    (earlier later : ℝ)
    (earlierInDomain : earlier ∈ framework.evolutionTimeDomain)
    (laterInDomain : later ∈ framework.evolutionTimeDomain) :
    framework.totalMatterMassValueAt earlier = framework.totalMatterMassValueAt later :=
  (framework.matter_scaling_fixes_actual_total_mass equations scaling earlier earlierInDomain).trans
    (framework.matter_scaling_fixes_actual_total_mass equations scaling later laterInDomain).symm

theorem radiation_scaling_fixes_inverse_radius_total_energy
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (scaling : framework.ConstantMassMatterRadiationScalingAt)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.totalRadiationEnergyValueAt time =
      3 * Real.pi ^ 2 * framework.radiationIntegrationValue /
        (framework.gravitationalCouplingValue * framework.radiusHistoryValue time) := by
  have nonzero : framework.radiusHistoryValue time ≠ 0 :=
    ne_of_gt (equations.2.2.1 time inDomain).1.1
  have radiation := (scaling.2.2.2 time inDomain).2
  have multiplied := (eq_div_iff (pow_ne_zero 4 nonzero)).mp radiation
  apply (eq_div_iff (mul_ne_zero (ne_of_gt equations.1) nonzero)).2
  dsimp [totalRadiationEnergyValueAt]
  linear_combination 3 * Real.pi ^ 2 * multiplied

set_option backward.isDefEq.respectTransparency false in
theorem positive_radiation_energy_decreases_when_the_radius_grows
    (framework : ExpandingUniverseFramework T)
    (equations : framework.GeneralFieldEquationFormulaAt)
    (scaling : framework.ConstantMassMatterRadiationScalingAt)
    (earlier later : ℝ)
    (earlierInDomain : earlier ∈ framework.evolutionTimeDomain)
    (laterInDomain : later ∈ framework.evolutionTimeDomain)
    (radiationPositive : 0 < framework.radiationIntegrationValue)
    (growth : framework.radiusHistoryValue earlier < framework.radiusHistoryValue later) :
    framework.totalRadiationEnergyValueAt later < framework.totalRadiationEnergyValueAt earlier := by
  rw [framework.radiation_scaling_fixes_inverse_radius_total_energy equations scaling later laterInDomain,
    framework.radiation_scaling_fixes_inverse_radius_total_energy equations scaling earlier earlierInDomain]
  have numeratorPositive : 0 < 3 * Real.pi ^ 2 * framework.radiationIntegrationValue :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) radiationPositive
  exact div_lt_div_of_pos_left numeratorPositive
    (mul_pos equations.1 (equations.2.2.1 earlier earlierInDomain).1.1)
    (mul_lt_mul_of_pos_left growth equations.1)

/-- Original journal pp. 54-55, equations (21)-(22): the observed-to-emitted
proper-period ratio equals the later-to-earlier radius ratio, and the
equivalent Doppler velocity has the same excess-over-one ratio. This is the
exact redshift stage, before Lemaître's nearby-source approximation. -/
def EquationTwentyTwoRedshiftFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.properPeriodsOfLightSignalAt
      framework.emittedProperPeriod framework.observedProperPeriod
        framework.lightSignal framework.astronomicalRegime ∧
    framework.equivalentDopplerVelocityForSignalAt
      framework.equivalentDopplerVelocity framework.lightSignal
        framework.cosmos framework.astronomicalRegime ∧
      0 < framework.speedOfLightValue ∧
        0 < framework.periodValue framework.emittedProperPeriod ∧
          0 < framework.periodValue framework.observedProperPeriod ∧
            0 < framework.radiusValue framework.earlierRadius ∧
              0 < framework.radiusValue framework.laterRadius ∧
                framework.SelectedRadiusHistoryValueFormulaAt ∧
                  framework.periodValue framework.observedProperPeriod /
                      framework.periodValue framework.emittedProperPeriod =
                    framework.radiusValue framework.laterRadius /
                      framework.radiusValue framework.earlierRadius ∧
                    framework.velocityValue
                          framework.equivalentDopplerVelocity /
                        framework.speedOfLightValue =
                      framework.periodValue framework.observedProperPeriod /
                          framework.periodValue framework.emittedProperPeriod - 1 ∧
                      framework.velocityValue
                            framework.equivalentDopplerVelocity /
                          framework.speedOfLightValue =
                        framework.radiusValue framework.laterRadius /
                            framework.radiusValue framework.earlierRadius - 1

/-- Original journal p. 55, equation (23): only for a sufficiently nearby
source, `R'/R = v/(c r)`. The selected expansion-rate parameter is tied to
that same local ratio rather than silently identifying the approximation with
the exact period/radius result. -/
def EquationTwentyThreeNearbySourceFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.nearbySourceDistanceForSignalAt
      framework.nearbySourceDistance framework.lightSignal framework.cosmos
        framework.astronomicalRegime ∧
    framework.equivalentDopplerVelocityForSignalAt
      framework.equivalentDopplerVelocity framework.lightSignal
        framework.cosmos framework.astronomicalRegime ∧
      0 < framework.speedOfLightValue ∧
        0 < framework.radiusValue framework.laterRadius ∧
          0 < framework.distanceValue framework.nearbySourceDistance ∧
            DifferentiableAt ℝ framework.radiusHistoryValue
              (framework.properTimeValue framework.laterTime) ∧
              framework.parameterValue framework.expansionRateParameter =
                framework.radiusRateValueAt framework.laterTime /
                  framework.radiusValue framework.laterRadius ∧
                framework.radiusRateValueAt framework.laterTime /
                    framework.radiusValue framework.laterRadius =
                  framework.velocityValue framework.equivalentDopplerVelocity /
                    (framework.speedOfLightValue *
                      framework.distanceValue framework.nearbySourceDistance)

def HomogeneityPreservingVariableRadiusSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.expansionRegime ∧
    framework.allSpatialPositionsEquivalentAt
        framework.geometry framework.cosmos framework.expansionRegime ∧
      framework.noDistinguishedSpatialCenterAt
          framework.geometry framework.cosmos framework.expansionRegime ∧
        framework.homogeneousPositiveCurvatureAt
            framework.geometry framework.cosmos framework.expansionRegime ∧
          framework.deSitterCoordinatesIntroduceSpuriousCenterAt
              framework.geometry framework.cosmos framework.expansionRegime ∧
            framework.homogeneityPreservingSlicingMakesRadiusVariableAt
                framework.geometry framework.cosmos
                  framework.expansionRegime ∧
              framework.uniformNebularMatterAt
                  framework.matter framework.cosmos
                    framework.expansionRegime ∧
                framework.localCondensationsNeglectedAt
                    framework.matter framework.cosmos
                      framework.expansionRegime ∧
                  framework.densityUniformInSpaceAt
                      framework.matter framework.cosmos
                        framework.expansionRegime ∧
                    framework.pressureUniformInSpaceAt
                        framework.matter framework.cosmos
                          framework.expansionRegime ∧
                      framework.relativisticFieldEquationsApplicableAt
                          framework.geometry framework.matter
                            framework.cosmos framework.expansionRegime ∧
                        framework.radiusRepresentsSpatialScaleAt
                            framework.earlierRadius framework.geometry
                              framework.cosmos framework.earlierTime
                                framework.expansionRegime ∧
                          framework.radiusRepresentsSpatialScaleAt
                              framework.laterRadius framework.geometry
                                framework.cosmos framework.laterTime
                                  framework.expansionRegime ∧
                            framework.timeEarlierThan
                              framework.earlierTime framework.laterTime

theorem homogeneity_preserving_coordinates_motivate_variable_radius
    (framework : ExpandingUniverseFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.expansionRegime)
    (positionsEquivalent :
      framework.allSpatialPositionsEquivalentAt
        framework.geometry framework.cosmos framework.expansionRegime)
    (noCenter :
      framework.noDistinguishedSpatialCenterAt
        framework.geometry framework.cosmos framework.expansionRegime)
    (homogeneousCurvature :
      framework.homogeneousPositiveCurvatureAt
        framework.geometry framework.cosmos framework.expansionRegime)
    (spuriousCenter :
      framework.deSitterCoordinatesIntroduceSpuriousCenterAt
        framework.geometry framework.cosmos framework.expansionRegime)
    (variableRadius :
      framework.homogeneityPreservingSlicingMakesRadiusVariableAt
        framework.geometry framework.cosmos framework.expansionRegime)
    (uniformMatter :
      framework.uniformNebularMatterAt
        framework.matter framework.cosmos framework.expansionRegime)
    (neglectLocalCondensations :
      framework.localCondensationsNeglectedAt
        framework.matter framework.cosmos framework.expansionRegime)
    (uniformDensity :
      framework.densityUniformInSpaceAt
        framework.matter framework.cosmos framework.expansionRegime)
    (uniformPressure :
      framework.pressureUniformInSpaceAt
        framework.matter framework.cosmos framework.expansionRegime)
    (equationsApplicable :
      framework.relativisticFieldEquationsApplicableAt
        framework.geometry framework.matter framework.cosmos
          framework.expansionRegime)
    (earlierScale :
      framework.radiusRepresentsSpatialScaleAt
        framework.earlierRadius framework.geometry framework.cosmos
          framework.earlierTime framework.expansionRegime)
    (laterScale :
      framework.radiusRepresentsSpatialScaleAt
        framework.laterRadius framework.geometry framework.cosmos
          framework.laterTime framework.expansionRegime)
    (ordered :
      framework.timeEarlierThan
        framework.earlierTime framework.laterTime) :
    framework.HomogeneityPreservingVariableRadiusSetup :=
  ⟨valid, positionsEquivalent, noCenter, homogeneousCurvature,
    spuriousCenter, variableRadius, uniformMatter, neglectLocalCondensations,
    uniformDensity, uniformPressure, equationsApplicable,
    earlierScale, laterScale, ordered⟩

def FieldEquationAndConservationCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.HomogeneityPreservingVariableRadiusSetup →
    framework.variableRadiusLineElementObtainedAt
        framework.geometry framework.cosmos framework.expansionRegime ∧
      framework.fieldEquationsReducedAt
          framework.geometry framework.matter framework.cosmos
            framework.cosmologicalParameter framework.expansionRegime ∧
        framework.energyConservationEquationObtainedAt
            framework.geometry framework.matter framework.cosmos
              framework.expansionRegime ∧
          framework.radiationPressureRetainedInGeneralEquationsAt
              framework.radiation framework.cosmos
                framework.expansionRegime ∧
            framework.matterPressureNeglectedForAstronomyAt
              framework.matter framework.cosmos framework.astronomicalRegime ∧
                framework.GeneralFieldEquationFormulaAt

def EstablishedFieldEquationsAndConservation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.HomogeneityPreservingVariableRadiusSetup ∧
    framework.variableRadiusLineElementObtainedAt
        framework.geometry framework.cosmos framework.expansionRegime ∧
      framework.fieldEquationsReducedAt
          framework.geometry framework.matter framework.cosmos
            framework.cosmologicalParameter framework.expansionRegime ∧
        framework.energyConservationEquationObtainedAt
            framework.geometry framework.matter framework.cosmos
              framework.expansionRegime ∧
          framework.radiationPressureRetainedInGeneralEquationsAt
              framework.radiation framework.cosmos
                framework.expansionRegime ∧
            framework.matterPressureNeglectedForAstronomyAt
              framework.matter framework.cosmos framework.astronomicalRegime ∧
                framework.FieldEquationsAndConservationFormulaAt

theorem field_equations_and_conservation_govern_variable_radius
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup)
    (calculation : framework.FieldEquationAndConservationCalculation) :
    framework.EstablishedFieldEquationsAndConservation := by
  rcases calculation setup with
    ⟨lineElement, fieldEquations, conservation, radiationPressure, matterPressure, formula⟩
  exact ⟨setup, lineElement, fieldEquations, conservation, radiationPressure, matterPressure,
    formula, fun time inDomain => framework.general_field_equations_imply_equation_four
      formula time inDomain⟩

theorem field_result_exhibits_actual_fluid_evolution
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedFieldEquationsAndConservation)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.toHomogeneousFluidHistory.NonvacuousHomogeneousFluidEvolutionAt time := by
  rcases result with ⟨_setup, _lineElement, _fieldEquations, _conservation,
    _radiationPressure, _matterPressure, formula⟩
  exact framework.general_field_equations_exhibit_actual_fluid_evolution
    formula.1 time inDomain

/--
Lemaitre's title and conclusion identify the selected increasing universal
radius as expansion. This bridge is kept distinct from the later,
observationally richer claim that nebular recession is an effect of expansion
of space. Its inputs are the selected radius history and its increase, so the
shared adapter cannot obtain physical expansion from an unrelated bundled
conclusion.
-/
def RadiusIncreaseExpansionInterpretationCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
      framework.geometry framework.matter framework.cosmos
        framework.earlierRadius framework.earlierTime
          framework.laterRadius framework.laterTime
            framework.expansionRegime →
    framework.radiusIncreasesBetweenAt
        framework.cosmos framework.earlierRadius
          framework.earlierTime framework.laterRadius
            framework.laterTime framework.expansionRegime →
      framework.homogeneousCosmicExpansionAt
        framework.cosmos framework.earlierRadius
          framework.earlierTime framework.laterRadius
            framework.laterTime framework.expansionRegime

def ConstantMassExpansionCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EstablishedFieldEquationsAndConservation →
    framework.totalMassConstantAt
        framework.totalMassParameter framework.matter framework.cosmos
          framework.expansionRegime ∧
      framework.constantMassDensityScalingObtainedAt
          framework.totalMassParameter framework.matter
            framework.earlierRadius framework.expansionRegime ∧
        framework.radiusEvolutionIntegralObtainedAt
            framework.geometry framework.matter framework.cosmos
              framework.expansionRegime ∧
          framework.asymptoticInitialRadiusAtPastInfinityAt
              framework.asymptoticRadius framework.cosmos
                framework.expansionRegime ∧
            framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
                framework.geometry framework.matter framework.cosmos
                  framework.earlierRadius framework.earlierTime
                    framework.laterRadius framework.laterTime
                      framework.expansionRegime ∧
              framework.radiusIncreasesBetweenAt
                  framework.cosmos framework.earlierRadius
                    framework.earlierTime framework.laterRadius
                      framework.laterTime framework.expansionRegime ∧
                framework.radiusIncreasesWithoutLimitAt
                      framework.cosmos framework.earlierRadius
                        framework.expansionRegime ∧
                    framework.RadiusIncreaseExpansionInterpretationCalculation ∧
                      framework.ConstantMassMatterRadiationScalingAt ∧
                        framework.SelectedAsymptoticDustBranchFormulaAt

def EstablishedConstantMassExpansion
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EstablishedFieldEquationsAndConservation ∧
    framework.totalMassConstantAt
        framework.totalMassParameter framework.matter framework.cosmos
          framework.expansionRegime ∧
      framework.constantMassDensityScalingObtainedAt
          framework.totalMassParameter framework.matter
            framework.earlierRadius framework.expansionRegime ∧
        framework.radiusEvolutionIntegralObtainedAt
            framework.geometry framework.matter framework.cosmos
              framework.expansionRegime ∧
          framework.asymptoticInitialRadiusAtPastInfinityAt
              framework.asymptoticRadius framework.cosmos
                framework.expansionRegime ∧
            framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
                framework.geometry framework.matter framework.cosmos
                  framework.earlierRadius framework.earlierTime
                    framework.laterRadius framework.laterTime
                      framework.expansionRegime ∧
              framework.radiusIncreasesBetweenAt
                  framework.cosmos framework.earlierRadius
                    framework.earlierTime framework.laterRadius
                      framework.laterTime framework.expansionRegime ∧
                framework.SelectedIncreasingRadiusValueAt ∧
                  framework.radiusIncreasesWithoutLimitAt
                      framework.cosmos framework.earlierRadius
                        framework.expansionRegime ∧
                    framework.RadiusIncreaseExpansionInterpretationCalculation ∧
                      framework.ConstantMassMatterRadiationScalingAt ∧
                        framework.SelectedAsymptoticDustBranchFormulaAt

theorem constant_mass_solution_establishes_unbounded_expanding_branch
    (framework : ExpandingUniverseFramework T)
    (equations : framework.EstablishedFieldEquationsAndConservation)
    (calculation : framework.ConstantMassExpansionCalculation) :
    framework.EstablishedConstantMassExpansion := by
  rcases calculation equations with
    ⟨mass, density, integral, asymptotic, history, increase, unbounded,
      interpretation, scaling, branch⟩
  rcases equations with ⟨setup, lineElement, field, conservation,
    radiationPressure, matterPressure, actualEquations⟩
  exact ⟨⟨setup, lineElement, field, conservation, radiationPressure,
    matterPressure, actualEquations⟩, mass, density, integral, asymptotic, history, increase,
    framework.selected_asymptotic_branch_has_increasing_finite_radius_values
      actualEquations.1 branch, unbounded, interpretation, scaling, branch⟩

theorem constant_mass_expansion_retains_actual_density_and_expansion_equations
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion)
    (time : ℝ) (inDomain : time ∈ framework.evolutionTimeDomain) :
    framework.EquationNineTotalEnergyDensityAt time ∧ framework.EquationTenExpansionAt time := by
  rcases result with ⟨fieldResult, _mass, _density, _integral, _asymptotic,
    _history, _increase, _values, _unbounded, _interpretation, scaling, _branch⟩
  rcases fieldResult with ⟨_setup, _line, _field, _conservation, _radiation, _matter, equations⟩
  exact ⟨framework.matter_and_radiation_scaling_give_equation_nine scaling time inDomain,
    framework.matter_scaling_and_constraint_give_equation_ten equations.1 scaling time inDomain⟩

theorem constant_mass_expansion_distinguishes_asymptotic_and_emission_radii
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.radiusValue framework.asymptoticRadius <
      framework.radiusValue framework.earlierRadius := by
  rcases result with ⟨fieldResult, _mass, _density, _integral, _asymptotic,
    _history, _increase, _values, _unbounded, _interpretation, _scaling, branch⟩
  rcases fieldResult with ⟨_setup, _line, _field, _conservation, _radiation, _matter, equations⟩
  exact (framework.selected_asymptotic_branch_separates_finite_and_past_radii
    equations.1 branch).1

/-- Lemaître's selected increasing solution actually orders the numerical
radius values at emission and observation. -/
theorem constant_mass_expansion_retains_strictly_increasing_radius_values
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.SelectedIncreasingRadiusValueAt := by
  rcases result with
    ⟨_fieldResult, _constantMass, _densityScaling, _evolution,
      _asymptoticRadius, _selectedRadiusHistory, _increase,
        increasingValues, _unbounded, _interpretationBridge, _scaling, _branch⟩
  exact increasingValues

theorem constant_mass_radius_history_is_interpreted_as_expansion
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.homogeneousCosmicExpansionAt
      framework.cosmos framework.earlierRadius framework.earlierTime
        framework.laterRadius framework.laterTime
          framework.expansionRegime := by
  rcases result with
    ⟨_fieldResult, _constantMass, _densityScaling, _evolution,
      _asymptoticRadius, selectedRadiusHistory, increase,
        _increasingValues, _unbounded, interpretationBridge, _scaling, _branch⟩
  exact interpretationBridge selectedRadiusHistory increase

def RedshiftAndVelocityDistanceCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EstablishedConstantMassExpansion →
    framework.lightRayEquationObtainedAt
        framework.lightSignal framework.geometry framework.cosmos
          framework.astronomicalRegime ∧
      framework.observedToEmittedPeriodRatioEqualsRadiusRatioAt
          framework.lightSignal framework.earlierRadius
            framework.laterRadius framework.astronomicalRegime ∧
        framework.EquationTwentyTwoRedshiftFormulaAt ∧
          framework.apparentRedshiftDueToExpansionAt
              framework.redshiftRelation framework.lightSignal
                framework.cosmos framework.astronomicalRegime ∧
            framework.nearSourceVelocityDistanceRelationObtainedAt
                framework.velocityDistanceRelation framework.cosmos
                  framework.astronomicalRegime ∧
              framework.EquationTwentyThreeNearbySourceFormulaAt ∧
                framework.nebularRecessionIsCosmicExpansionEffectAt
                  framework.velocityDistanceRelation framework.cosmos
                    framework.astronomicalRegime

def EstablishedRedshiftAndVelocityDistanceRelation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EstablishedConstantMassExpansion ∧
    framework.lightRayEquationObtainedAt
        framework.lightSignal framework.geometry framework.cosmos
          framework.astronomicalRegime ∧
      framework.observedToEmittedPeriodRatioEqualsRadiusRatioAt
          framework.lightSignal framework.earlierRadius
            framework.laterRadius framework.astronomicalRegime ∧
        framework.EquationTwentyTwoRedshiftFormulaAt ∧
          framework.apparentRedshiftDueToExpansionAt
              framework.redshiftRelation framework.lightSignal
                framework.cosmos framework.astronomicalRegime ∧
            framework.nearSourceVelocityDistanceRelationObtainedAt
                framework.velocityDistanceRelation framework.cosmos
                  framework.astronomicalRegime ∧
              framework.EquationTwentyThreeNearbySourceFormulaAt ∧
                framework.nebularRecessionIsCosmicExpansionEffectAt
                  framework.velocityDistanceRelation framework.cosmos
                    framework.astronomicalRegime

theorem radius_change_yields_redshift_and_local_velocity_distance_relation
    (framework : ExpandingUniverseFramework T)
    (expansion : framework.EstablishedConstantMassExpansion)
    (calculation : framework.RedshiftAndVelocityDistanceCalculation) :
    framework.EstablishedRedshiftAndVelocityDistanceRelation :=
  ⟨expansion, calculation expansion⟩

/-- The established redshift route retains Lemaître's exact equation-(22)
period/radius chain, rather than only a named redshift relation. -/
theorem established_redshift_retains_equation_twenty_two_formula
    (framework : ExpandingUniverseFramework T)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation) :
    framework.EquationTwentyTwoRedshiftFormulaAt := by
  rcases redshift with
    ⟨_expansion, _lightRay, _periodRatio, exactFormula, _redshift,
      _nearbyRelation, _nearbyFormula, _interpretation⟩
  exact exactFormula

/-- An exact period/radius ratio becomes a positive spectral redshift and
positive apparent recession velocity only on the selected increasing branch. -/
theorem equation_twenty_two_and_increasing_radius_imply_positive_redshift
    (framework : ExpandingUniverseFramework T)
    (formula : framework.EquationTwentyTwoRedshiftFormulaAt)
    (increasing : framework.SelectedIncreasingRadiusValueAt) :
    framework.periodValue framework.emittedProperPeriod <
        framework.periodValue framework.observedProperPeriod ∧
      0 < framework.velocityValue framework.equivalentDopplerVelocity := by
  rcases formula with
    ⟨_periodSignal, _velocitySignal, lightPositive, emittedPositive,
      _observedPositive, _earlierPositive, _laterPositive, _history,
        periodRatio, velocityPeriodRatio, _velocityRadiusRatio⟩
  rcases increasing with ⟨radiusPositive, radiusIncrease⟩
  have radiusRatioAboveOne :
      1 < framework.radiusValue framework.laterRadius /
        framework.radiusValue framework.earlierRadius := by
    apply (lt_div_iff₀ radiusPositive).2
    simpa using radiusIncrease
  have periodRatioAboveOne :
      1 < framework.periodValue framework.observedProperPeriod /
        framework.periodValue framework.emittedProperPeriod := by
    rw [periodRatio]
    exact radiusRatioAboveOne
  have periodIncrease :
      framework.periodValue framework.emittedProperPeriod <
        framework.periodValue framework.observedProperPeriod := by
    have := (lt_div_iff₀ emittedPositive).1 periodRatioAboveOne
    simpa using this
  have velocityRatioPositive :
      0 < framework.velocityValue framework.equivalentDopplerVelocity /
        framework.speedOfLightValue := by
    rw [velocityPeriodRatio]
    linarith
  have velocityPositive :
      0 < framework.velocityValue framework.equivalentDopplerVelocity := by
    have := (lt_div_iff₀ lightPositive).1 velocityRatioPositive
    simpa using this
  exact ⟨periodIncrease, velocityPositive⟩

/-- The paper's established expanding-universe route genuinely predicts a
positive period shift and apparent recession, not merely an unsigned ratio. -/
theorem established_redshift_has_positive_period_shift_and_recession_velocity
    (framework : ExpandingUniverseFramework T)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation) :
    framework.periodValue framework.emittedProperPeriod <
        framework.periodValue framework.observedProperPeriod ∧
      0 < framework.velocityValue framework.equivalentDopplerVelocity :=
  framework.equation_twenty_two_and_increasing_radius_imply_positive_redshift
    (framework.established_redshift_retains_equation_twenty_two_formula redshift)
    (framework.constant_mass_expansion_retains_strictly_increasing_radius_values
      redshift.1)

/-- The established redshift route separately retains Lemaître's nearby-source
equation (23), without identifying it with the exact equation-(22) chain. -/
theorem established_redshift_retains_equation_twenty_three_formula
    (framework : ExpandingUniverseFramework T)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation) :
    framework.EquationTwentyThreeNearbySourceFormulaAt := by
  rcases redshift with
    ⟨_expansion, _lightRay, _periodRatio, _exactFormula, _redshift,
      _nearbyRelation, nearbyFormula, _interpretation⟩
  exact nearbyFormula

/--
The paper-local observational inputs selected before fitting an expansion
coefficient or interpreting a rough velocity-distance relation.
-/
def NebularCalibrationSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.expansionRegime ∧
    framework.sampleContainsFortyTwoNebulaeAt
        framework.nebulaSample framework.astronomicalRegime ∧
      framework.nebularDistanceDataAssignedAt
          framework.nebularDistanceData framework.nebulaSample
            framework.astronomicalRegime ∧
        framework.nebularRadialVelocityDataAssignedAt
          framework.nebularVelocityData framework.nebulaSample
            framework.astronomicalRegime

def ObservationalCalibrationCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EstablishedRedshiftAndVelocityDistanceRelation →
    framework.sampleContainsFortyTwoNebulaeAt
        framework.nebulaSample framework.astronomicalRegime ∧
      framework.nebularDistanceDataAssignedAt
          framework.nebularDistanceData framework.nebulaSample
            framework.astronomicalRegime ∧
        framework.nebularRadialVelocityDataAssignedAt
            framework.nebularVelocityData framework.nebulaSample
              framework.astronomicalRegime ∧
          framework.distanceAndVelocityErrorsConsiderableAt
              framework.nebulaSample framework.astronomicalRegime ∧
            framework.proportionalVelocityDistanceRelationAssumedAt
              framework.velocityDistanceRelation framework.nebulaSample
                framework.astronomicalRegime ∧
              ¬framework.exactVelocityDistanceLawEmpiricallyEstablishedAt
                  framework.velocityDistanceRelation framework.nebulaSample
                    framework.astronomicalRegime ∧
                framework.expansionRateCalibratedAt
                    framework.expansionRateParameter
                      framework.velocityDistanceRelation
                        framework.nebulaSample
                          framework.astronomicalRegime ∧
                  framework.calibrationRestrictedToSelectedSampleAt
                      framework.velocityDistanceRelation
                        framework.nebulaSample
                          framework.astronomicalRegime ∧
                    framework.roughlyLinearVelocityDistanceRelationAt
                        framework.velocityDistanceRelation
                          framework.expansionRateParameter
                            framework.nebulaSample
                              framework.astronomicalRegime ∧
                      framework.cosmicRadiusEstimatedAt
                        framework.radiusEstimateParameter
                          framework.expansionRateParameter framework.cosmos
                            framework.astronomicalRegime ∧
                        framework.SelectedOriginalNebularCalibrationFormulaAt ∧
                          framework.ActualNebularMeanInputs

def EstablishedQualifiedObservationalCalibration
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EstablishedRedshiftAndVelocityDistanceRelation ∧
    framework.sampleContainsFortyTwoNebulaeAt
        framework.nebulaSample framework.astronomicalRegime ∧
      framework.nebularDistanceDataAssignedAt
          framework.nebularDistanceData framework.nebulaSample
            framework.astronomicalRegime ∧
        framework.nebularRadialVelocityDataAssignedAt
            framework.nebularVelocityData framework.nebulaSample
              framework.astronomicalRegime ∧
          framework.distanceAndVelocityErrorsConsiderableAt
              framework.nebulaSample framework.astronomicalRegime ∧
            framework.proportionalVelocityDistanceRelationAssumedAt
              framework.velocityDistanceRelation framework.nebulaSample
                framework.astronomicalRegime ∧
              ¬framework.exactVelocityDistanceLawEmpiricallyEstablishedAt
                  framework.velocityDistanceRelation framework.nebulaSample
                    framework.astronomicalRegime ∧
                framework.expansionRateCalibratedAt
                    framework.expansionRateParameter
                      framework.velocityDistanceRelation
                        framework.nebulaSample
                          framework.astronomicalRegime ∧
                  framework.calibrationRestrictedToSelectedSampleAt
                      framework.velocityDistanceRelation
                        framework.nebulaSample
                          framework.astronomicalRegime ∧
                    framework.roughlyLinearVelocityDistanceRelationAt
                        framework.velocityDistanceRelation
                          framework.expansionRateParameter
                            framework.nebulaSample
                              framework.astronomicalRegime ∧
                      framework.cosmicRadiusEstimatedAt
                        framework.radiusEstimateParameter
                          framework.expansionRateParameter framework.cosmos
                            framework.astronomicalRegime ∧
                        framework.SelectedOriginalNebularCalibrationFormulaAt ∧
                          framework.ActualNebularMeanInputs ∧
                            framework.EstablishedActualNebularMeanCalibration

/--
Raw source premises for the qualified calibration projection. The token keeps
the paper-local redshift/velocity-distance relation and observational
calibration calculation without storing a shared calibration or explanation.
-/
def LemaitreQualifiedCalibrationDerivationObtains
    (framework : ExpandingUniverseFramework T) :
    LemaitreQualifiedCalibrationDerivation -> Prop
  | .redshiftRelationAndObservationalCalibration =>
      framework.EstablishedRedshiftAndVelocityDistanceRelation ∧
        framework.ObservationalCalibrationCalculation

theorem qualified_nebular_sample_calibrates_expansion_rate
    (framework : ExpandingUniverseFramework T)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation)
    (calculation : framework.ObservationalCalibrationCalculation) :
    framework.EstablishedQualifiedObservationalCalibration := by
  obtain ⟨sample, distances, velocities, errors, selected, notExact, calibrated,
    restricted, rough, radius, original, means⟩ := calculation redshift
  exact ⟨redshift, sample, distances, velocities, errors, selected, notExact,
    calibrated, restricted, rough, radius, original, means,
    framework.actual_selected_data_and_original_reports_derive_mean_calibration original means⟩

theorem the_established_calibration_retains_actual_mean_inference
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.EstablishedActualNebularMeanCalibration := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, means⟩ := calibration
  exact means

/-- The established paper result retains the original numerical calibration;
the readout cannot be supplied separately after deriving a name-only fit. -/
theorem established_calibration_retains_original_source_formula
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.originalNebularCalibrationReadout.SourceFormulaAt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, original, _, _⟩ := calibration
  exact original.1

theorem established_calibration_retains_original_catalog_and_selected_sample
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.radialVelocityCatalogCountAt framework.nebularVelocityData =
        43 ∧
      framework.selectedCommonNebulaCountAt framework.nebulaSample = 42 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, original, _, _⟩ := calibration
  obtain ⟨source, catalog, sample, _⟩ := original
  obtain ⟨sourceCatalog, sourceSample, _⟩ :=
    framework.originalNebularCalibrationReadout
      |>.source_catalog_retains_forty_three_objects_and_associated_exclusion
        source
  exact ⟨catalog.symm.trans sourceCatalog, sample.symm.trans sourceSample⟩

theorem established_calibration_retains_distinct_original_expansion_estimates
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.reportedWeightedExpansionRateKilometersPerSecondPerMegaparsecAt
          framework.expansionRateParameter = 625 ∧
      framework.reportedUnweightedExpansionRateKilometersPerSecondPerMegaparsecAt
            framework.expansionRateParameter = 575 ∧
        framework.reportedWeightedExpansionRateKilometersPerSecondPerMegaparsecAt
              framework.expansionRateParameter ≠
          framework.reportedUnweightedExpansionRateKilometersPerSecondPerMegaparsecAt
              framework.expansionRateParameter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, original, _, _⟩ := calibration
  obtain ⟨source, _, _, _, _, _, _, weighted, unweighted, _⟩ := original
  obtain ⟨sourceWeighted, sourceUnweighted, _⟩ :=
    framework.originalNebularCalibrationReadout
      |>.source_weighted_and_unweighted_expansion_estimates_are_distinct
        source
  refine ⟨weighted.symm.trans sourceWeighted,
    unweighted.symm.trans sourceUnweighted, ?_⟩
  norm_num [← weighted, ← unweighted, sourceWeighted, sourceUnweighted]

theorem established_calibration_retains_nonzero_original_rounding_residuals
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.originalNebularCalibrationReadout.weightedRoundedMeanVelocityResidualValue =
        (25 / 4 : ℝ) ∧
      framework.originalNebularCalibrationReadout.unweightedRoundedMeanVelocityResidualValue =
        3 := by
  have source := framework.established_calibration_retains_original_source_formula
    calibration
  exact ⟨(framework.originalNebularCalibrationReadout
    |>.source_weighted_rounded_means_do_not_exactly_realize_reported_fit
      source).2,
    (framework.originalNebularCalibrationReadout
      |>.source_unweighted_rounded_means_do_not_exactly_realize_reported_fit
        source).2⟩

theorem established_calibration_retains_original_magnitude_and_distance_weight
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    OriginalNebularCalibrationReadout.OriginalMagnitudeDistanceFormulaAt
        framework.originalNebularCalibrationReadout ∧
      OriginalNebularCalibrationReadout.OriginalDistanceWeightFormulaAt
        framework.originalNebularCalibrationReadout := by
  have source := framework.established_calibration_retains_original_source_formula
    calibration
  exact ⟨source.2.2.1, source.2.2.2.1⟩

theorem established_calibration_retains_original_solar_motion_and_uncertainty
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    OriginalNebularCalibrationReadout.OriginalSolarMotionCorrectionAt
        framework.originalNebularCalibrationReadout ∧
      OriginalNebularCalibrationReadout.OriginalDistanceAndVelocityUncertaintyAt
        framework.originalNebularCalibrationReadout := by
  have source := framework.established_calibration_retains_original_source_formula
    calibration
  exact ⟨source.2.2.2.2.2.1, source.2.2.2.2.1⟩

theorem the_selected_photometric_data_use_the_source_magnitude_scale
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration)
    (object : Nat) (_member : object ∈ framework.nebulaMembersAt framework.nebulaSample) :
    Real.logb 10 (framework.nebularMeanSourceData.distanceParsec object) =
      framework.nebularApparentMagnitudeAt framework.nebularDistanceData object / 5 + 101 / 25 := by
  have source := framework.established_calibration_retains_original_source_formula calibration
  exact NebularMeanCalibration.the_original_standard_magnitude_gives_the_printed_distance_formula
    framework.nebularMeanSourceData object source.2.2.1.1

theorem the_selected_calibration_uses_the_original_weight_function
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration)
    (object : Nat) (member : object ∈ framework.nebulaMembersAt framework.nebulaSample) :
    framework.nebularMeanSourceData.toData.weight object =
      framework.originalNebularCalibrationReadout.distanceWeightAt
        (framework.nebularMeanSourceData.toData.distance object) := by
  have source := framework.established_calibration_retains_original_source_formula calibration
  have physical := (framework.the_established_calibration_retains_actual_mean_inference calibration).1
  exact (source.2.2.2.1 _ (physical.2 object member).le).symm

theorem the_selected_radial_data_use_the_source_solar_correction
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.nebularMeanSourceData.solarSpeed = 300 ∧
      framework.nebularMeanSourceData.solarRightAscension = 315 * Real.pi / 180 ∧
        framework.nebularMeanSourceData.solarDeclination = 62 * Real.pi / 180 ∧
          ∀ object ∈ framework.nebulaMembersAt framework.nebulaSample,
            framework.nebularMeanSourceData.toData.correctedVelocity object =
              framework.nebularObservedVelocityAt framework.nebularVelocityData object +
                framework.nebularMeanSourceData.solarMotionProjection object := by
  have source := (framework.established_calibration_retains_original_solar_motion_and_uncertainty calibration).1
  refine ⟨source.1, ?_, ?_, fun object _member => ?_⟩
  · dsimp [nebularMeanSourceData]
    rw [source.2.1]
  · dsimp [nebularMeanSourceData]
    rw [source.2.2]
  · exact NebularMeanCalibration.the_corrected_velocity_adds_the_selected_solar_motion_projection
      framework.nebularMeanSourceData object

-- This is a sensitivity statement about the selected distance prescription,
-- not a new historical calibration or preservation of the reported error bounds.
theorem the_established_calibration_exposes_actual_photometric_scale_dependence
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration)
    (shift : Real) :
    let source := framework.nebularMeanSourceData
    let changed := source.shiftStandardMagnitude shift
    let scale := NebularMeanCalibration.magnitudeDistanceScale shift
    changed.toData.PhysicalSample ∧ changed.sample.card = 42 ∧
      changed.toData = source.toData.rescaleDistance scale ∧
        changed.toData.unweightedCoefficient = source.toData.unweightedCoefficient / scale ∧
          changed.toData.weightedResidual changed.toData.meanCoefficient = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, inputs, _⟩ := calibration
  have changedSelection :=
    (NebularMeanCalibration.the_catalog_selection_is_unchanged_by_magnitude_calibration
      framework.nebularMeanSourceData shift).mpr inputs.1
  have physical := NebularMeanCalibration.the_source_selected_photometric_data_are_a_physical_finite_sample
    (framework.nebularMeanSourceData.shiftStandardMagnitude shift) changedSelection
  exact ⟨physical,
    NebularMeanCalibration.the_catalog_exclusion_derives_the_actual_forty_two_object_sample _ changedSelection,
    NebularMeanCalibration.the_whole_photometric_data_change_only_by_distance_rescaling _ shift,
    NebularMeanCalibration.the_source_selected_unweighted_estimator_tracks_the_assumed_magnitude _ inputs.1 shift,
    NebularMeanCalibration.the_mean_coefficient_has_zero_weighted_mean_residual _ physical⟩

theorem the_selected_photometric_data_realize_shared_radial_scale_comparison
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) (shift : Real) :
    (framework.nebularMeanSourceData.toData.sharedRadialData
      framework.nebularMeanSourceData.toData.meanCoefficient).NonvacuousScaleComparisonAt
        framework.nebularMeanSourceData.sample (NebularMeanCalibration.magnitudeDistanceScale shift) :=
  NebularMeanCalibration.the_actual_finite_sample_realizes_shared_radial_scale_comparison
    framework.nebularMeanSourceData.toData _ _
    (framework.the_established_calibration_retains_actual_mean_inference calibration).1
    (NebularMeanCalibration.the_photometric_calibration_factor_is_positive shift)

-- Common weight transport is sufficient, not necessary. Exact proportional
-- velocities give a separate control where inverse scaling survives reweighting.
theorem common_weight_transport_suffices_for_the_selected_weighted_calibration
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration)
    (shift gain : Real) (gainPositive : 0 < gain)
    (common : ∀ object ∈ framework.nebularMeanSourceData.sample,
      (framework.nebularMeanSourceData.shiftStandardMagnitude shift).toData.weight object =
        gain * framework.nebularMeanSourceData.toData.weight object) :
    (framework.nebularMeanSourceData.shiftStandardMagnitude shift).toData.meanCoefficient =
      framework.nebularMeanSourceData.toData.meanCoefficient /
        NebularMeanCalibration.magnitudeDistanceScale shift := by
  rw [NebularMeanCalibration.the_whole_photometric_data_change_only_by_distance_rescaling] at common ⊢
  exact NebularMeanCalibration.common_weight_transport_suffices_for_inverse_weighted_calibration
    framework.nebularMeanSourceData.toData (NebularMeanCalibration.magnitudeDistanceScale shift) gain
    (NebularMeanCalibration.the_photometric_calibration_factor_is_positive shift) gainPositive
    (framework.the_established_calibration_retains_actual_mean_inference calibration).1 common

theorem established_calibration_distinguishes_initial_current_and_static_radii
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.reportedInitialRadiusEstimateParsecAt
          framework.radiusEstimateParameter = 270000000 ∧
      framework.originalNebularCalibrationReadout.asymptoticInitialRadiusParsecValue <
          framework.originalNebularCalibrationReadout.currentExpandingRadiusParsecValue ∧
        framework.originalNebularCalibrationReadout.currentExpandingRadiusParsecValue <
          framework.originalNebularCalibrationReadout.einsteinStaticRadiusParsecValue := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, original, _, _⟩ := calibration
  obtain ⟨source, _, _, _, _, _, _, _, _, initialRadius⟩ := original
  obtain ⟨_, _, _, initial, _, _⟩ := source.2.2.2.2.2.2.2.2
  obtain ⟨_, initialBelowCurrent, currentBelowStatic⟩ :=
    framework.originalNebularCalibrationReadout
      |>.source_radius_estimates_distinguish_initial_current_and_static_scales
        source
  exact ⟨initialRadius.symm.trans initial, initialBelowCurrent,
    currentBelowStatic⟩

def CausalScope
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.radiationPressureDoesWorkDuringExpansionAt
      framework.radiation framework.cosmos framework.expansionRegime ∧
    ¬framework.causeOfExpansionEstablishedAt
        framework.cosmos framework.expansionRegime ∧
      framework.radiationOriginOfExpansionSuggestedAt
          framework.radiation framework.cosmos framework.expansionRegime ∧
        ¬framework.radiationOriginOfExpansionDerivedAt
          framework.radiation framework.cosmos framework.expansionRegime

theorem radiation_pressure_is_a_suggested_not_established_cause
    (framework : ExpandingUniverseFramework T)
    (work :
      framework.radiationPressureDoesWorkDuringExpansionAt
        framework.radiation framework.cosmos framework.expansionRegime)
    (causeOpen :
      ¬framework.causeOfExpansionEstablishedAt
        framework.cosmos framework.expansionRegime)
    (suggestion :
      framework.radiationOriginOfExpansionSuggestedAt
        framework.radiation framework.cosmos framework.expansionRegime)
    (notDerived :
      ¬framework.radiationOriginOfExpansionDerivedAt
        framework.radiation framework.cosmos framework.expansionRegime) :
    framework.CausalScope :=
  ⟨work, causeOpen, suggestion, notDerived⟩

def CompleteScopedResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.HomogeneityPreservingVariableRadiusSetup ∧
    framework.EstablishedFieldEquationsAndConservation ∧
      framework.EstablishedConstantMassExpansion ∧
        framework.EstablishedRedshiftAndVelocityDistanceRelation ∧
          framework.EstablishedQualifiedObservationalCalibration ∧
            framework.CausalScope

theorem independent_routes_establish_complete_lemaitre_result
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup)
    (equations : framework.EstablishedFieldEquationsAndConservation)
    (expansion : framework.EstablishedConstantMassExpansion)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation)
    (calibration : framework.EstablishedQualifiedObservationalCalibration)
    (causalScope : framework.CausalScope) :
    framework.CompleteScopedResult :=
  ⟨setup, equations, expansion, redshift, calibration, causalScope⟩

def toHomogeneousCosmicExpansionContext
    (framework : ExpandingUniverseFramework T) :
    HomogeneousCosmicExpansionContext
      T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime where
  selectedCosmos := framework.cosmos
  selectedGeometry := framework.geometry
  selectedMatter := framework.matter
  selectedEarlierTime := framework.earlierTime
  selectedLaterTime := framework.laterTime
  selectedEarlierRadius := framework.earlierRadius
  selectedLaterRadius := framework.laterRadius
  selectedRegime := framework.expansionRegime
  homogeneousSpatialGeometryAt := framework.homogeneousPositiveCurvatureAt
  uniformMatterDistributionAt := framework.uniformNebularMatterAt
  relativisticFieldEquationsApplicableAt :=
    framework.relativisticFieldEquationsApplicableAt
  radiusRepresentsSpatialScaleAt :=
    framework.radiusRepresentsSpatialScaleAt
  earlierThan := framework.timeEarlierThan
  radiusEvolutionRelationObtainedAt :=
    framework.radiusEvolutionIntegralObtainedAt
  selectedRadiusHistoryRealizesNonstationarySolutionAt :=
    framework.selectedRadiusHistoryRealizesNonstationarySolutionAt
  radiusIncreasesBetweenAt := framework.radiusIncreasesBetweenAt
  homogeneousCosmicExpansionAt := framework.homogeneousCosmicExpansionAt

def sharedExpansionModel
    (framework : ExpandingUniverseFramework T) :
    HomogeneousCosmicExpansionModel
      T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime :=
  framework.toHomogeneousCosmicExpansionContext.selectedModel

theorem homogeneous_expansion_model_retains_paper_semantics
    (framework : ExpandingUniverseFramework T) :
    framework.toHomogeneousCosmicExpansionContext
      |>.SelectedHomogeneousCosmicExpansionSemanticsAt
        framework.sharedExpansionModel :=
  rfl

theorem variable_radius_setup_realizes_selected_shared_setup
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup) :
    framework.toHomogeneousCosmicExpansionContext
      |>.SelectedHomogeneousCosmicExpansionSetupAt
        framework.sharedExpansionModel := by
  rcases setup with
    ⟨_valid, _positionsEquivalent, _noCenter, homogeneous,
      _spuriousCenter, _variableRadius, uniformMatter,
      _neglectCondensations, _uniformDensity, _uniformPressure,
      equationsApplicable, earlierScale, laterScale, ordered⟩
  exact
    ⟨framework.homogeneous_expansion_model_retains_paper_semantics,
      homogeneous, uniformMatter, equationsApplicable,
      earlierScale, laterScale, ordered⟩

def toHomogeneousCosmicExpansionInterpretation
    (framework : ExpandingUniverseFramework T) :
    HomogeneousCosmicExpansionInterpretation
      LemaitreTheory LemaitreWorld
        T.Cosmos T.Geometry T.Matter T.Time T.Radius T.Regime where
  theoryUsesHomogeneousExpansionModel theory model :=
    model = framework.sharedExpansionModel ∧
      framework.theoryUsesSelectedExpansionModelAt theory model
  homogeneousExpansionModelRepresentsWorld model world :=
    model = framework.sharedExpansionModel ∧
      framework.selectedExpansionModelRepresentsWorldAt model world
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

/--
Raw paper-local contracts realizing Lemaitre's source token. Unlike the
Friedmann token, the constant-mass calculation itself returns the explicit
radius-increase interpretation bridge.
-/
def LemaitreHomogeneousExpansionDerivationObtains
    (framework : ExpandingUniverseFramework T) :
    LemaitreHomogeneousExpansionDerivation → Prop
  | .constantMassIncreasingRadiusWithExplicitExpansion =>
      framework.HomogeneityPreservingVariableRadiusSetup ∧
        framework.FieldEquationAndConservationCalculation ∧
          framework.ConstantMassExpansionCalculation

/--
Lemaitre's raw source inputs make the shared route applicable without
consuming a terminal paper-local or shared expansion result.
-/
theorem lemaitre_source_inputs_make_shared_homogeneous_expansion_route_applicable
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup)
    (fieldCalculation : framework.FieldEquationAndConservationCalculation)
    (expansionCalculation : framework.ConstantMassExpansionCalculation) :
    framework.toHomogeneousCosmicExpansionContext
      |>.HomogeneousCosmicExpansionRouteApplicableAt
        framework.sharedExpansionModel := by
  have fieldResult :=
    framework.field_equations_and_conservation_govern_variable_radius
      setup fieldCalculation
  have expansionOutputs := expansionCalculation fieldResult
  rcases setup with
    ⟨_valid, _positionsEquivalent, _noCenter, homogeneous,
      _spuriousCenter, _variableRadius, uniformMatter,
      _neglectCondensations, _uniformDensity, _uniformPressure,
      equationsApplicable, earlierScale, laterScale, ordered⟩
  rcases expansionOutputs with
    ⟨_constantMass, _densityScaling, evolution, _asymptoticRadius,
      selectedRadiusHistory, increase, _unbounded,
        interpretation, _scaling, _branch⟩
  let shared := framework.toHomogeneousCosmicExpansionContext
  let model := framework.sharedExpansionModel
  have sharedSetup : shared.HomogeneousExpansionSetupAt model :=
    ⟨homogeneous, uniformMatter, equationsApplicable,
      earlierScale, laterScale, ordered⟩
  have evolutionCalculation : shared.RadiusEvolutionCalculationAt model := by
    intro _
    exact evolution
  have branchCalculation : shared.IncreasingBranchCalculationAt model := by
    intro _ _
    exact ⟨selectedRadiusHistory, increase⟩
  have interpretationCalculation : shared.ExpansionInterpretationAt model := by
    intro _ _ _
    exact interpretation selectedRadiusHistory increase
  exact
    shared.setup_calculations_and_interpretation_make_route_applicable
      framework.homogeneous_expansion_model_retains_paper_semantics
        sharedSetup evolutionCalculation branchCalculation
          interpretationCalculation

/--
Lemaitre, original journal pp. 49-59: the homogeneity-preserving
variable-radius setup, field and conservation equations, and constant-mass
increasing solution directly realize the shared structural expansion
explanation. His explicit radius-increase interpretation is applied only
after the selected history is calculated; no terminal paper-local or shared
expansion result is assumed.
-/
theorem lemaitre_source_inputs_realize_structural_homogeneous_expansion_explanation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup)
    (fieldCalculation : framework.FieldEquationAndConservationCalculation)
    (expansionCalculation : framework.ConstantMassExpansionCalculation) :
    framework.toHomogeneousCosmicExpansionContext
      |>.RouteStructuralHomogeneousExpansionExplanationAt
        framework.sharedExpansionModel := by
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.applicable_route_realizes_structural_homogeneous_expansion_explanation
        (framework
          |>.lemaitre_source_inputs_make_shared_homogeneous_expansion_route_applicable
            setup fieldCalculation expansionCalculation)

/--
Lemaitre's raw constant-mass route realizes a source-sensitive explanation
whose distinct token retains his explicit increasing-radius interpretation.
-/
theorem
    lemaitre_source_inputs_realize_source_structural_homogeneous_expansion_explanation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup)
    (fieldCalculation : framework.FieldEquationAndConservationCalculation)
    (expansionCalculation : framework.ConstantMassExpansionCalculation) :
    framework.toHomogeneousCosmicExpansionContext
      |>.SourceStructuralHomogeneousExpansionExplanationAt
        framework.sharedExpansionModel
          .constantMassIncreasingRadiusWithExplicitExpansion
            framework.LemaitreHomogeneousExpansionDerivationObtains := by
  have route :=
    framework
      |>.lemaitre_source_inputs_make_shared_homogeneous_expansion_route_applicable
        setup fieldCalculation expansionCalculation
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.source_derivation_and_applicable_route_realize_structural_homogeneous_expansion_explanation
        .constantMassIncreasingRadiusWithExplicitExpansion
          framework.LemaitreHomogeneousExpansionDerivationObtains
            ⟨setup, fieldCalculation, expansionCalculation⟩ route

/--
Lemaitre's constant-mass solution supplies the shared route in source order.
The adapter retains his field-equation result and expansion interpretation
without consuming a shared established-expansion result.
-/
theorem lemaitre_constant_mass_solution_makes_shared_homogeneous_expansion_route_applicable
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.toHomogeneousCosmicExpansionContext
      |>.HomogeneousCosmicExpansionRouteApplicableAt
        framework.sharedExpansionModel := by
  rcases result with
    ⟨fieldResult, _constantMass, _densityScaling, evolution,
      _asymptoticRadius, selectedRadiusHistory, increase,
        _increasingValues, _unbounded, interpretationBridge, _scaling, _branch⟩
  rcases fieldResult with
    ⟨setup, _lineElement, _fieldEquations, _conservation,
      _radiationPressure, _matterPressure, _formula⟩
  rcases setup with
    ⟨_valid, _positionsEquivalent, _noCenter, homogeneous,
      _spuriousCenter, _variableRadius, uniformMatter,
      _neglectCondensations, _uniformDensity, _uniformPressure,
      equationsApplicable, earlierScale, laterScale, ordered⟩
  exact
    ⟨framework.homogeneous_expansion_model_retains_paper_semantics,
      ⟨homogeneous, uniformMatter, equationsApplicable,
        earlierScale, laterScale, ordered⟩,
      (fun _setup => evolution),
      (fun _setup _evolution => ⟨selectedRadiusHistory, increase⟩),
      (fun _setup _history _increase =>
        interpretationBridge selectedRadiusHistory increase)⟩

/--
The homogeneous field-equation route and expansion interpretation
structurally explain Lemaitre's selected increasing constant-mass history.
The result does not promote his suggested radiation-pressure cause.
-/
theorem lemaitre_constant_mass_solution_realizes_structural_homogeneous_expansion_explanation
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.toHomogeneousCosmicExpansionContext
      |>.RouteStructuralHomogeneousExpansionExplanationAt
        framework.sharedExpansionModel :=
  framework.toHomogeneousCosmicExpansionContext
    |>.applicable_route_realizes_structural_homogeneous_expansion_explanation
      (framework
        |>.lemaitre_constant_mass_solution_makes_shared_homogeneous_expansion_route_applicable
          result)

theorem lemaitre_constant_mass_solution_realizes_shared_homogeneous_expansion
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.toHomogeneousCosmicExpansionContext
      |>.EstablishedHomogeneousCosmicExpansionAt
        framework.sharedExpansionModel :=
  framework.toHomogeneousCosmicExpansionContext
    |>.applicable_route_establishes_homogeneous_cosmic_expansion
      (framework
        |>.lemaitre_constant_mass_solution_makes_shared_homogeneous_expansion_route_applicable
          result)

theorem lemaitre_constant_mass_solution_exhibits_nonvacuous_shared_homogeneous_expansion
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.sharedExpansionModel
      |>.NonvacuousHomogeneousCosmicExpansionAt :=
  (framework
    |>.lemaitre_constant_mass_solution_realizes_shared_homogeneous_expansion
      result).2

/--
Lemaitre's selected constant-mass radius history realizes one neutral forward
evolution.  Expansion of space remains the stronger paper-local
interpretation, and no uniqueness claim is added.
-/
theorem lemaitre_constant_mass_solution_exhibits_selected_forward_radius_evolution
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion) :
    framework.sharedExpansionModel.toRadiusHistoryDynamics.HasForwardEvolutionAt
      (framework.sharedExpansionModel.earlierTime,
        framework.sharedExpansionModel.laterTime)
      framework.sharedExpansionModel.earlierRadius :=
  framework.toHomogeneousCosmicExpansionContext
    |>.established_expansion_exhibits_selected_forward_radius_evolution
      (framework
        |>.lemaitre_constant_mass_solution_realizes_shared_homogeneous_expansion
          result)

theorem shared_expansion_establishes_theory_model_grounding
    (framework : ExpandingUniverseFramework T)
    (setup : framework.HomogeneityPreservingVariableRadiusSetup)
    (theoryUse :
      framework.theoryUsesSelectedExpansionModelAt
        .homogeneousConstantMassExpansion framework.sharedExpansionModel)
    (worldRepresentation :
      framework.selectedExpansionModelRepresentsWorldAt
        framework.sharedExpansionModel .extragalacticNebularUniverse)
    (theoryTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .homogeneousConstantMassExpansion
              framework.sharedExpansionModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.worldRealizesSharedClaimAt
            .extragalacticNebularUniverse
              framework.sharedExpansionModel claim) :
    framework.toHomogeneousCosmicExpansionContext
      |>.TheoryModelGroundingAt
        framework.toHomogeneousCosmicExpansionInterpretation
          .homogeneousConstantMassExpansion
            .extragalacticNebularUniverse
              framework.sharedExpansionModel := by
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.theory_model_inputs_establish_grounding
        framework.toHomogeneousCosmicExpansionInterpretation
        .homogeneousConstantMassExpansion .extragalacticNebularUniverse
        framework.sharedExpansionModel
        (framework
          |>.variable_radius_setup_realizes_selected_shared_setup setup)
        ⟨rfl, theoryUse⟩ ⟨rfl, worldRepresentation⟩
        theoryTransfer worldTransfer

theorem local_result_establishes_grounded_shared_expansion
    (framework : ExpandingUniverseFramework T)
    (result : framework.EstablishedConstantMassExpansion)
    (theoryUse :
      framework.theoryUsesSelectedExpansionModelAt
        .homogeneousConstantMassExpansion framework.sharedExpansionModel)
    (worldRepresentation :
      framework.selectedExpansionModelRepresentsWorldAt
        framework.sharedExpansionModel .extragalacticNebularUniverse)
    (theoryTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .homogeneousConstantMassExpansion
              framework.sharedExpansionModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toHomogeneousCosmicExpansionContext
          |>.ClaimHoldsAt framework.sharedExpansionModel claim) →
          framework.worldRealizesSharedClaimAt
            .extragalacticNebularUniverse
              framework.sharedExpansionModel claim) :
    framework.toHomogeneousCosmicExpansionContext
      |>.TheoryModelGroundedHomogeneousCosmicExpansionAt
        framework.toHomogeneousCosmicExpansionInterpretation
          .homogeneousConstantMassExpansion
            .extragalacticNebularUniverse
              framework.sharedExpansionModel := by
  have established :=
    framework
      |>.lemaitre_constant_mass_solution_realizes_shared_homogeneous_expansion
        result
  have setup : framework.HomogeneityPreservingVariableRadiusSetup :=
    result.1.1
  exact
    framework.toHomogeneousCosmicExpansionContext
      |>.established_expansion_and_grounding_establish_grounded_result
        framework.toHomogeneousCosmicExpansionInterpretation
          established
            (framework
              |>.shared_expansion_establishes_theory_model_grounding
                setup theoryUse worldRepresentation
                  theoryTransfer worldTransfer)

theorem grounded_lemaitre_expansion_transfers_every_shared_claim
    (framework : ExpandingUniverseFramework T)
    (grounded :
      framework.toHomogeneousCosmicExpansionContext
        |>.TheoryModelGroundedHomogeneousCosmicExpansionAt
          framework.toHomogeneousCosmicExpansionInterpretation
            .homogeneousConstantMassExpansion
              .extragalacticNebularUniverse
                framework.sharedExpansionModel) :
    ∀ claim,
      (framework.toHomogeneousCosmicExpansionContext
        |>.toTheoryModelContext
          framework.toHomogeneousCosmicExpansionInterpretation
        |>.theoryEntails
          (HomogeneousCosmicExpansionContext.expansionTheoryAt
            LemaitreTheory.homogeneousConstantMassExpansion
              framework.sharedExpansionModel)
          claim ()) ∧
        (framework.toHomogeneousCosmicExpansionContext
          |>.toTheoryModelContext
            framework.toHomogeneousCosmicExpansionInterpretation
          |>.trueIn
            (HomogeneousCosmicExpansionContext.expansionWorldAt
              LemaitreWorld.extragalacticNebularUniverse
                framework.sharedExpansionModel)
            claim ()) :=
  framework.toHomogeneousCosmicExpansionContext
    |>.grounded_expansion_transfers_every_claim_to_theory_and_world
      grounded

def toNebularDistanceVelocityCalibrationContext
    (framework : ExpandingUniverseFramework T) :
    NebularDistanceVelocityCalibrationContext
      T.Description T.NebulaSample T.DistanceData T.VelocityData
        T.Relation T.Parameter (T.Regime × T.Regime) where
  selectedDescription := framework.description
  selectedSample := framework.nebulaSample
  selectedDistanceData := framework.nebularDistanceData
  selectedVelocityData := framework.nebularVelocityData
  selectedRelation := framework.velocityDistanceRelation
  selectedCoefficient := framework.expansionRateParameter
  selectedRegime :=
    (framework.expansionRegime, framework.astronomicalRegime)
  descriptionValidAt := fun description regimes =>
    framework.descriptionValidAt description regimes.1
  sampleSelectedAt := fun sample regimes =>
    framework.sampleContainsFortyTwoNebulaeAt sample regimes.2
  distanceDataAssignedAt := fun distanceData sample regimes =>
    framework.nebularDistanceDataAssignedAt
      distanceData sample regimes.2
  velocityDataAssignedAt := fun velocityData sample regimes =>
    framework.nebularRadialVelocityDataAssignedAt
      velocityData sample regimes.2
  proportionalRelationSelectedAt :=
    fun relation _distanceData _velocityData sample regimes =>
      framework.proportionalVelocityDistanceRelationAssumedAt
        relation sample regimes.2
  coefficientCalibratedAt :=
    fun coefficient relation _distanceData _velocityData sample regimes =>
      framework.expansionRateCalibratedAt
        coefficient relation sample regimes.2
  observationalUncertaintyQualifiedAt :=
    fun _distanceData _velocityData sample regimes =>
      framework.distanceAndVelocityErrorsConsiderableAt sample regimes.2
  restrictedDistanceRangeAt := fun relation sample regimes =>
    framework.calibrationRestrictedToSelectedSampleAt
      relation sample regimes.2
  exactUniversalRelationEstablishedAt :=
    fun relation sample regimes =>
      framework.exactVelocityDistanceLawEmpiricallyEstablishedAt
        relation sample regimes.2
  roughlyLinearDistanceVelocityRelationAt :=
    fun relation coefficient sample regimes =>
      framework.roughlyLinearVelocityDistanceRelationAt
        relation coefficient sample regimes.2

def sharedCalibrationModel
    (framework : ExpandingUniverseFramework T) :
    NebularDistanceVelocityCalibrationModel
      T.Description T.NebulaSample T.DistanceData T.VelocityData
        T.Relation T.Parameter (T.Regime × T.Regime) :=
  framework.toNebularDistanceVelocityCalibrationContext.selectedModel

theorem calibration_model_retains_paper_semantics
    (framework : ExpandingUniverseFramework T) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.SelectedCalibrationSemanticsAt
        framework.sharedCalibrationModel :=
  rfl

theorem lemaitre_calibration_setup_realizes_shared_selected_setup
    (framework : ExpandingUniverseFramework T)
    (setup : framework.NebularCalibrationSetup) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.SelectedCalibrationSetupAt framework.sharedCalibrationModel :=
  by
    rcases setup with ⟨valid, sample, distanceData, velocityData⟩
    exact
      ⟨framework.calibration_model_retains_paper_semantics, by
        simpa [sharedCalibrationModel,
          toNebularDistanceVelocityCalibrationContext] using
          ⟨valid, sample, distanceData, velocityData⟩⟩

def toNebularDistanceVelocityCalibrationInterpretation
    (framework : ExpandingUniverseFramework T) :
    NebularDistanceVelocityCalibrationInterpretation
      LemaitreTheory LemaitreWorld
        T.Description T.NebulaSample T.DistanceData T.VelocityData
          T.Relation T.Parameter (T.Regime × T.Regime) where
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
  theoryClaim := framework.theoryAcceptsCalibrationClaimAt
  physicalClaim := framework.worldRealizesCalibrationClaimAt

theorem qualified_observational_calibration_makes_shared_route_applicable
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.QualifiedCalibrationRouteApplicableAt
        framework.sharedCalibrationModel := by
  rcases calibration with
    ⟨redshift, sample, distanceData, velocityData, errors, selected,
      notExact, calibrated, restricted, rough, _radiusEstimate⟩
  have valid := redshift.1.1.1.1
  have selectedSetup :=
    framework.lemaitre_calibration_setup_realizes_shared_selected_setup
      ⟨valid, sample, distanceData, velocityData⟩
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
      ⟨errors, restricted, notExact⟩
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
Lemaitre's redshift relation and observational calibration calculation
construct the shared raw route before a shared endpoint is packaged.
-/
theorem lemaitre_source_inputs_make_shared_calibration_route_applicable
    (framework : ExpandingUniverseFramework T)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation)
    (calculation : framework.ObservationalCalibrationCalculation) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.QualifiedCalibrationRouteApplicableAt
        framework.sharedCalibrationModel := by
  have calibration :=
    framework.qualified_nebular_sample_calibrates_expansion_rate
      redshift calculation
  exact
    framework.qualified_observational_calibration_makes_shared_route_applicable
      calibration

/--
The raw Lemaitre calibration route structurally explains the selected
qualified rough relation without consuming an established shared calibration.
-/
theorem
    lemaitre_source_inputs_realize_structural_qualified_calibration_explanation
    (framework : ExpandingUniverseFramework T)
    (redshift : framework.EstablishedRedshiftAndVelocityDistanceRelation)
    (calculation : framework.ObservationalCalibrationCalculation) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        framework.sharedCalibrationModel :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.applicable_route_realizes_structural_qualified_distance_velocity_calibration_explanation
      (framework
        |>.lemaitre_source_inputs_make_shared_calibration_route_applicable
          redshift calculation)

/--
The typed Lemaitre source reconstructs the raw calibration route rather than
storing a completed shared calibration or ordinary explanation.
-/
theorem
    lemaitre_calibration_source_derivation_makes_shared_route_applicable
    (framework : ExpandingUniverseFramework T)
    (source :
      framework.LemaitreQualifiedCalibrationDerivationObtains
        .redshiftRelationAndObservationalCalibration) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.QualifiedCalibrationRouteApplicableAt
        framework.sharedCalibrationModel := by
  rcases source with ⟨redshift, calculation⟩
  exact
    framework
      |>.lemaitre_source_inputs_make_shared_calibration_route_applicable
        redshift calculation

/--
The typed Lemaitre route realizes source-sensitive explanation of the
qualified rough relation without identifying its redshift calculation with
Hubble's sample-fit-validation chain.
-/
theorem
    lemaitre_source_inputs_realize_source_structural_qualified_calibration_explanation
    (framework : ExpandingUniverseFramework T)
    (source :
      framework.LemaitreQualifiedCalibrationDerivationObtains
        .redshiftRelationAndObservationalCalibration) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        framework.sharedCalibrationModel
        .redshiftRelationAndObservationalCalibration
        framework.LemaitreQualifiedCalibrationDerivationObtains := by
  apply
    framework.toNebularDistanceVelocityCalibrationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_qualified_distance_velocity_calibration_explanation
        framework.sharedCalibrationModel
        .redshiftRelationAndObservationalCalibration
        framework.LemaitreQualifiedCalibrationDerivationObtains
  · exact source
  · exact
      framework
        |>.lemaitre_calibration_source_derivation_makes_shared_route_applicable
          source

theorem qualified_observational_calibration_realizes_shared_calibration
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.EstablishedQualifiedDistanceVelocityCalibrationAt
        framework.sharedCalibrationModel :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.applicable_route_establishes_qualified_distance_velocity_calibration
      (framework
        |>.qualified_observational_calibration_makes_shared_route_applicable
          calibration)

theorem qualified_observational_calibration_exhibits_nonvacuous_shared_calibration
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.sharedCalibrationModel
      |>.NonvacuousQualifiedDistanceVelocityCalibrationAt :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.established_calibration_exhibits_nonvacuous_qualified_distance_velocity_calibration
      (framework
        |>.qualified_observational_calibration_realizes_shared_calibration
          calibration)

/-
Source: journal pp. 54-57. The selected 42-nebula sample and its assigned
distance and radial-velocity data support Lemaître's qualified proportional
relation only after his coefficient calibration, uncertainty and range scope,
nonuniversality qualification, and rough-relation interpretation.
-/
theorem qualified_observational_calibration_supports_shared_relation_model
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.sharedCalibrationModel.toModelEvidenceContext.SupportsModel
      framework.sharedCalibrationModel.selectedCalibrationEvidence
        framework.sharedCalibrationModel.selectedQualifiedRelationModel
          framework.sharedCalibrationModel.regime :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.established_calibration_supports_selected_relation_model
      (framework
        |>.qualified_observational_calibration_realizes_shared_calibration
          calibration)

theorem qualified_observational_calibration_realizes_every_shared_claim
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    ∀ claim,
      framework.toNebularDistanceVelocityCalibrationContext
        |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.established_calibration_realizes_every_shared_claim
      framework.sharedCalibrationModel
        (framework
          |>.qualified_observational_calibration_realizes_shared_calibration
            calibration)

/--
The Lemaître calibration model is grounded by the selected 42-nebula sample
and its assigned distance and radial-velocity data on journal pp. 54-57,
before proportional fitting, scope assessment, or physical interpretation.
-/
theorem lemaitre_calibration_model_inputs_establish_theory_model_grounding
    (framework : ExpandingUniverseFramework T)
    (setup : framework.NebularCalibrationSetup)
    (theoryUse :
      framework.theoryUsesSelectedCalibrationModelAt
        .homogeneousConstantMassExpansion framework.sharedCalibrationModel)
    (worldRepresentation :
      framework.selectedCalibrationModelRepresentsWorldAt
        framework.sharedCalibrationModel .extragalacticNebularUniverse)
    (theoryTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.theoryAcceptsCalibrationClaimAt
            .homogeneousConstantMassExpansion
              framework.sharedCalibrationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.worldRealizesCalibrationClaimAt
            .extragalacticNebularUniverse
              framework.sharedCalibrationModel claim) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.TheoryModelGroundingAt
        framework.toNebularDistanceVelocityCalibrationInterpretation
          .homogeneousConstantMassExpansion .extragalacticNebularUniverse
            framework.sharedCalibrationModel := by
  have selectedSetup :=
    framework.lemaitre_calibration_setup_realizes_shared_selected_setup setup
  have interpretedTheoryUse :
      framework.toNebularDistanceVelocityCalibrationInterpretation
        |>.theoryUsesCalibrationModel
          .homogeneousConstantMassExpansion
            framework.sharedCalibrationModel :=
    ⟨selectedSetup.1, selectedSetup.2, theoryUse⟩
  have interpretedWorldRepresentation :
      framework.toNebularDistanceVelocityCalibrationInterpretation
        |>.calibrationModelRepresentsWorld
          framework.sharedCalibrationModel .extragalacticNebularUniverse :=
    ⟨selectedSetup.1, selectedSetup.2, worldRepresentation⟩
  exact
    framework.toNebularDistanceVelocityCalibrationContext
      |>.theory_model_inputs_establish_grounding
        framework.toNebularDistanceVelocityCalibrationInterpretation
          .homogeneousConstantMassExpansion .extragalacticNebularUniverse
            framework.sharedCalibrationModel selectedSetup interpretedTheoryUse
              interpretedWorldRepresentation theoryTransfer worldTransfer

theorem qualified_observational_calibration_establishes_grounded_shared_result
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration)
    (theoryUse :
      framework.theoryUsesSelectedCalibrationModelAt
        .homogeneousConstantMassExpansion framework.sharedCalibrationModel)
    (worldRepresentation :
      framework.selectedCalibrationModelRepresentsWorldAt
        framework.sharedCalibrationModel .extragalacticNebularUniverse)
    (theoryTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.theoryAcceptsCalibrationClaimAt
            .homogeneousConstantMassExpansion
              framework.sharedCalibrationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.SharedClaimHoldsAt framework.sharedCalibrationModel claim) →
          framework.worldRealizesCalibrationClaimAt
            .extragalacticNebularUniverse
              framework.sharedCalibrationModel claim) :
    framework.toNebularDistanceVelocityCalibrationContext
      |>.TheoryModelGroundedQualifiedCalibrationAt
        framework.toNebularDistanceVelocityCalibrationInterpretation
          .homogeneousConstantMassExpansion .extragalacticNebularUniverse
            framework.sharedCalibrationModel := by
  have established :=
    framework
      |>.qualified_observational_calibration_realizes_shared_calibration
        calibration
  have setup : framework.NebularCalibrationSetup := by
    rcases calibration with
      ⟨redshift, sample, distanceData, velocityData, _errors, _selected,
        _notExact, _calibrated, _restricted, _rough, _radiusEstimate⟩
    exact ⟨redshift.1.1.1.1, sample, distanceData, velocityData⟩
  exact
    framework.toNebularDistanceVelocityCalibrationContext
      |>.established_calibration_and_grounding_establish_grounded_result
        framework.toNebularDistanceVelocityCalibrationInterpretation
          established
            (framework
              |>.lemaitre_calibration_model_inputs_establish_theory_model_grounding
                setup theoryUse worldRepresentation
                  theoryTransfer worldTransfer)

theorem grounded_lemaitre_calibration_transfers_every_shared_claim
    (framework : ExpandingUniverseFramework T)
    (grounded :
      framework.toNebularDistanceVelocityCalibrationContext
        |>.TheoryModelGroundedQualifiedCalibrationAt
          framework.toNebularDistanceVelocityCalibrationInterpretation
            .homogeneousConstantMassExpansion .extragalacticNebularUniverse
              framework.sharedCalibrationModel) :
    ∀ claim,
      (framework.toNebularDistanceVelocityCalibrationContext
        |>.toTheoryModelContext
          framework.toNebularDistanceVelocityCalibrationInterpretation
        |>.theoryEntails
          (NebularDistanceVelocityCalibrationContext.calibrationTheoryAt
            LemaitreTheory.homogeneousConstantMassExpansion
              framework.sharedCalibrationModel)
          claim ()) ∧
        (framework.toNebularDistanceVelocityCalibrationContext
          |>.toTheoryModelContext
            framework.toNebularDistanceVelocityCalibrationInterpretation
          |>.trueIn
            (NebularDistanceVelocityCalibrationContext.calibrationWorldAt
              LemaitreWorld.extragalacticNebularUniverse
                framework.sharedCalibrationModel)
            claim ()) :=
  framework.toNebularDistanceVelocityCalibrationContext
    |>.grounded_calibration_transfers_every_claim_to_theory_and_world
      grounded

theorem observational_proportionality_is_assumed_under_large_errors
    (framework : ExpandingUniverseFramework T)
    (calibration : framework.EstablishedQualifiedObservationalCalibration) :
    framework.distanceAndVelocityErrorsConsiderableAt
        framework.nebulaSample framework.astronomicalRegime ∧
      framework.proportionalVelocityDistanceRelationAssumedAt
          framework.velocityDistanceRelation framework.nebulaSample
            framework.astronomicalRegime ∧
        ¬framework.exactVelocityDistanceLawEmpiricallyEstablishedAt
          framework.velocityDistanceRelation framework.nebulaSample
            framework.astronomicalRegime :=
  by
    rcases calibration with
      ⟨_redshift, _sample, _distanceData, _velocityData, errors,
        selected, notExact, _calibrated, _restricted, _rough,
        _radiusEstimate⟩
    exact ⟨errors, selected, notExact⟩

namespace Countermodels

structure ReducedRedshiftRadiusReadout where
  emittedPeriodValue : Real
  observedPeriodValue : Real
  earlierRadiusValue : Real
  laterRadiusValue : Real
  equivalentVelocityValue : Real
  lightSpeedValue : Real

def HasPositiveRedshiftedSignal
    (readout : ReducedRedshiftRadiusReadout) : Prop :=
  0 < readout.emittedPeriodValue ∧
    readout.emittedPeriodValue < readout.observedPeriodValue ∧
      0 < readout.earlierRadiusValue ∧
        readout.earlierRadiusValue < readout.laterRadiusValue ∧
          0 < readout.lightSpeedValue

def RetainsEquationTwentyTwoFormula
    (readout : ReducedRedshiftRadiusReadout) : Prop :=
  readout.observedPeriodValue / readout.emittedPeriodValue =
      readout.laterRadiusValue / readout.earlierRadiusValue ∧
    readout.equivalentVelocityValue / readout.lightSpeedValue =
      readout.observedPeriodValue / readout.emittedPeriodValue - 1 ∧
      readout.equivalentVelocityValue / readout.lightSpeedValue =
        readout.laterRadiusValue / readout.earlierRadiusValue - 1

/-- Positive periods, positive cosmic radii, and positive light speed are
admissible independently of whether the selected universe expands. -/
def HasAdmissibleRadiusSignal
    (readout : ReducedRedshiftRadiusReadout) : Prop :=
  0 < readout.emittedPeriodValue ∧
    0 < readout.observedPeriodValue ∧
      0 < readout.earlierRadiusValue ∧
        0 < readout.laterRadiusValue ∧
          0 < readout.lightSpeedValue

def HasPositivePeriodShiftAndRecession
    (readout : ReducedRedshiftRadiusReadout) : Prop :=
  readout.emittedPeriodValue < readout.observedPeriodValue ∧
    0 < readout.equivalentVelocityValue

def exactContractingRadiusSignalWithBlueshift :
    ReducedRedshiftRadiusReadout :=
  { emittedPeriodValue := 2
    observedPeriodValue := 1
    earlierRadiusValue := 2
    laterRadiusValue := 1
    equivalentVelocityValue := -1
    lightSpeedValue := 2 }

/-- The exact source equation is equally satisfied by a contracting universe
with blueshift and negative recession velocity; strict growth is essential. -/
theorem exact_radius_ratio_without_growth_does_not_imply_positive_redshift :
    (HasAdmissibleRadiusSignal exactContractingRadiusSignalWithBlueshift ∧
      RetainsEquationTwentyTwoFormula
        exactContractingRadiusSignalWithBlueshift) ∧
      ¬HasPositivePeriodShiftAndRecession
        exactContractingRadiusSignalWithBlueshift := by
  norm_num [HasAdmissibleRadiusSignal, RetainsEquationTwentyTwoFormula,
    HasPositivePeriodShiftAndRecession,
    exactContractingRadiusSignalWithBlueshift]

def redshiftedSignalWithInconsistentRadiusRatio :
    ReducedRedshiftRadiusReadout :=
  { emittedPeriodValue := 1
    observedPeriodValue := 2
    earlierRadiusValue := 1
    laterRadiusValue := 3
    equivalentVelocityValue := 1
    lightSpeedValue := 1 }

/-- Positive redshift and increasing cosmic radius do not fix equation (22). -/
theorem named_period_ratio_does_not_supply_equation_twenty_two_formula :
    HasPositiveRedshiftedSignal
        redshiftedSignalWithInconsistentRadiusRatio ∧
      ¬RetainsEquationTwentyTwoFormula
        redshiftedSignalWithInconsistentRadiusRatio := by
  norm_num [HasPositiveRedshiftedSignal, RetainsEquationTwentyTwoFormula,
    redshiftedSignalWithInconsistentRadiusRatio]

structure ReducedNearbySourceReadout where
  redshift : ReducedRedshiftRadiusReadout
  radiusRateValue : Real
  sourceDistanceValue : Real
  selectedExpansionRateValue : Real

def RetainsExactRedshiftAtSource
    (readout : ReducedNearbySourceReadout) : Prop :=
  RetainsEquationTwentyTwoFormula readout.redshift ∧
    0 < readout.sourceDistanceValue ∧
      readout.selectedExpansionRateValue =
        readout.radiusRateValue / readout.redshift.laterRadiusValue

def RetainsEquationTwentyThreeNearbyApproximation
    (readout : ReducedNearbySourceReadout) : Prop :=
  readout.radiusRateValue / readout.redshift.laterRadiusValue =
    readout.redshift.equivalentVelocityValue /
      (readout.redshift.lightSpeedValue * readout.sourceDistanceValue)

def exactRedshiftWithoutNearbyVelocityApproximation :
    ReducedNearbySourceReadout :=
  { redshift :=
      { emittedPeriodValue := 1
        observedPeriodValue := 2
        earlierRadiusValue := 1
        laterRadiusValue := 2
        equivalentVelocityValue := 1
        lightSpeedValue := 1 }
    radiusRateValue := 2
    sourceDistanceValue := 2
    selectedExpansionRateValue := 1 }

/-- The exact radius-ratio redshift relation does not by itself perform the
nearby-source approximation in equation (23). -/
theorem exact_equation_twenty_two_does_not_supply_nearby_equation_twenty_three :
    RetainsExactRedshiftAtSource
        exactRedshiftWithoutNearbyVelocityApproximation ∧
      ¬RetainsEquationTwentyThreeNearbyApproximation
        exactRedshiftWithoutNearbyVelocityApproximation := by
  norm_num [RetainsExactRedshiftAtSource, RetainsEquationTwentyTwoFormula,
    RetainsEquationTwentyThreeNearbyApproximation,
    exactRedshiftWithoutNearbyVelocityApproximation]
  rfl

structure ReducedCalibrationReadout where
  exactRedshiftRelationCount : Nat
  measuredSourceCount : Nat
  totalSourceCount : Nat
  largestVelocityResidualValue : Real
  reportedMeasurementErrorValue : Real

def ExactRedshiftRelationAvailable
    (readout : ReducedCalibrationReadout) : Prop :=
  0 < readout.exactRedshiftRelationCount

def FiniteNoisyObservationalCalibration
    (readout : ReducedCalibrationReadout) : Prop :=
  0 < readout.measuredSourceCount ∧
    readout.measuredSourceCount < readout.totalSourceCount ∧
      0 < readout.reportedMeasurementErrorValue

def ExactUniversalVelocityDistanceLawEstablished
    (readout : ReducedCalibrationReadout) : Prop :=
  readout.measuredSourceCount = readout.totalSourceCount ∧
    readout.largestVelocityResidualValue = 0

def noisyFortyTwoNebulaCalibration : ReducedCalibrationReadout :=
  { exactRedshiftRelationCount := 1
    measuredSourceCount := 42
    totalSourceCount := 100
    largestVelocityResidualValue := 1
    reportedMeasurementErrorValue := 1 }

theorem exact_redshift_formula_does_not_establish_exact_universal_recession_law :
    ExactRedshiftRelationAvailable noisyFortyTwoNebulaCalibration ∧
      ¬ExactUniversalVelocityDistanceLawEstablished
        noisyFortyTwoNebulaCalibration := by
  norm_num [ExactRedshiftRelationAvailable,
    ExactUniversalVelocityDistanceLawEstablished,
    noisyFortyTwoNebulaCalibration]

theorem noisy_finite_nebula_sample_does_not_establish_universal_recession_law :
    FiniteNoisyObservationalCalibration noisyFortyTwoNebulaCalibration ∧
      ¬ExactUniversalVelocityDistanceLawEstablished
        noisyFortyTwoNebulaCalibration := by
  norm_num [FiniteNoisyObservationalCalibration,
    ExactUniversalVelocityDistanceLawEstablished,
    noisyFortyTwoNebulaCalibration]

structure ReducedExpansionHistoryReadout where
  currentRadiusValue : Real
  firstRadiusRateValue : Real
  secondRadiusRateValue : Real
  firstRadiusCurvatureValue : Real
  secondRadiusCurvatureValue : Real
  equivalentVelocityValue : Real
  sourceDistanceValue : Real
  lightSpeedValue : Real

def BothHistoriesRealizeLocalVelocityDistanceLaw
    (readout : ReducedExpansionHistoryReadout) : Prop :=
  0 < readout.currentRadiusValue ∧
    0 < readout.sourceDistanceValue ∧
      0 < readout.lightSpeedValue ∧
        readout.firstRadiusRateValue / readout.currentRadiusValue =
          readout.equivalentVelocityValue /
            (readout.lightSpeedValue * readout.sourceDistanceValue) ∧
        readout.secondRadiusRateValue / readout.currentRadiusValue =
          readout.equivalentVelocityValue /
            (readout.lightSpeedValue * readout.sourceDistanceValue)

def LocalVelocityDistanceLawDeterminesRadiusHistory
    (readout : ReducedExpansionHistoryReadout) : Prop :=
  readout.firstRadiusCurvatureValue = readout.secondRadiusCurvatureValue

def equalLocalExpansionWithDifferentCurvature :
    ReducedExpansionHistoryReadout :=
  { currentRadiusValue := 2
    firstRadiusRateValue := 2
    secondRadiusRateValue := 2
    firstRadiusCurvatureValue := 0
    secondRadiusCurvatureValue := 1
    equivalentVelocityValue := 1
    sourceDistanceValue := 1
    lightSpeedValue := 1 }

theorem local_velocity_distance_law_does_not_determine_full_radius_history :
    BothHistoriesRealizeLocalVelocityDistanceLaw
        equalLocalExpansionWithDifferentCurvature ∧
      ¬LocalVelocityDistanceLawDeterminesRadiusHistory
        equalLocalExpansionWithDifferentCurvature := by
  norm_num [BothHistoriesRealizeLocalVelocityDistanceLaw,
    LocalVelocityDistanceLawDeterminesRadiusHistory,
    equalLocalExpansionWithDifferentCurvature]

structure ReducedPressureApproximationReadout where
  astronomicalPressureValue : Real
  astronomicalDensityValue : Real
  negligiblePressureThresholdValue : Real
  otherRegimePressureValue : Real

def PressureNegligibleInAstronomicalRegime
    (readout : ReducedPressureApproximationReadout) : Prop :=
  0 < readout.astronomicalDensityValue ∧
    0 < readout.negligiblePressureThresholdValue ∧
      |readout.astronomicalPressureValue| <
        readout.negligiblePressureThresholdValue *
          readout.astronomicalDensityValue

def PressureVanishesInEveryRegime
    (readout : ReducedPressureApproximationReadout) : Prop :=
  readout.astronomicalPressureValue = 0 ∧
    readout.otherRegimePressureValue = 0

def negligibleAstronomicalPressureWithRadiationPressure :
    ReducedPressureApproximationReadout :=
  { astronomicalPressureValue := 1
    astronomicalDensityValue := 100
    negligiblePressureThresholdValue := 1
    otherRegimePressureValue := 10 }

theorem astronomical_pressure_approximation_does_not_impose_global_zero_pressure :
    PressureNegligibleInAstronomicalRegime
        negligibleAstronomicalPressureWithRadiationPressure ∧
      ¬PressureVanishesInEveryRegime
        negligibleAstronomicalPressureWithRadiationPressure := by
  norm_num [PressureNegligibleInAstronomicalRegime,
    PressureVanishesInEveryRegime,
    negligibleAstronomicalPressureWithRadiationPressure]

structure ReducedRadiationCausationReadout where
  radiationPressureValue : Real
  radiusChangeValue : Real
  radiationWorkValue : Real
  identifiedDrivingCauseCount : Nat
  radiationDrivingContributionValue : Real
  gravitationalDrivingContributionValue : Real

def RadiationPressureDoesExpansionWork
    (readout : ReducedRadiationCausationReadout) : Prop :=
  0 < readout.radiationPressureValue ∧
    0 < readout.radiusChangeValue ∧
      readout.radiationWorkValue =
        readout.radiationPressureValue * readout.radiusChangeValue

def RadiationEstablishedAsUniqueExpansionCause
    (readout : ReducedRadiationCausationReadout) : Prop :=
  readout.identifiedDrivingCauseCount = 1 ∧
    0 < readout.radiationDrivingContributionValue ∧
      readout.gravitationalDrivingContributionValue = 0

def radiationWorkWithoutEstablishedExpansionCause :
    ReducedRadiationCausationReadout :=
  { radiationPressureValue := 1
    radiusChangeValue := 2
    radiationWorkValue := 2
    identifiedDrivingCauseCount := 0
    radiationDrivingContributionValue := 1
    gravitationalDrivingContributionValue := 1 }

theorem radiation_pressure_work_does_not_identify_expansion_cause :
    RadiationPressureDoesExpansionWork
        radiationWorkWithoutEstablishedExpansionCause ∧
      ¬RadiationEstablishedAsUniqueExpansionCause
        radiationWorkWithoutEstablishedExpansionCause := by
  norm_num [RadiationPressureDoesExpansionWork,
    RadiationEstablishedAsUniqueExpansionCause,
    radiationWorkWithoutEstablishedExpansionCause]

end Countermodels

end ExpandingUniverseFramework

namespace ActualDynamicsControls

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Equation (12) with lambda=3 and alpha=beta=0. This vacuum solution is
not the positive-mass asymptotically Einstein branch of equations (14)-(16). -/
def vacuumBounce (center : ℝ) : HomogeneousFluidHistory where
  radius := fun time => Real.cosh (time - center)
  density := fun _ => 0
  pressure := fun _ => 0
  curvatureSpeed := 1
  coupling := 1
  cosmologicalTerm := 3

theorem vacuum_bounce_rate_is_actual_derivative (center time : ℝ) :
    (vacuumBounce center).rate time = Real.sinh (time - center) := by
  exact (((hasDerivAt_id time).sub_const center).cosh.deriv.trans (by simp))

theorem vacuum_bounce_acceleration_is_actual_second_derivative (center time : ℝ) :
    (vacuumBounce center).acceleration time = Real.cosh (time - center) := by
  have rateFunction : (vacuumBounce center).rate = fun nearby => Real.sinh (nearby - center) :=
    funext (vacuum_bounce_rate_is_actual_derivative center)
  unfold HomogeneousFluidHistory.acceleration
  rw [rateFunction]
  exact (((hasDerivAt_id time).sub_const center).sinh.deriv.trans (by simp))

theorem vacuum_bounce_is_regular (center time : ℝ) :
    (vacuumBounce center).RegularAt time := by
  have rateFunction : (vacuumBounce center).rate = fun nearby => Real.sinh (nearby - center) :=
    funext (vacuum_bounce_rate_is_actual_derivative center)
  refine ⟨Real.cosh_pos _, ?_, ?_, differentiableAt_const _⟩
  · exact ((hasDerivAt_id time).sub_const center).cosh.differentiableAt
  · rw [rateFunction]
    exact ((hasDerivAt_id time).sub_const center).sinh.differentiableAt

theorem vacuum_bounce_solves_constraint_and_pressure (center time : ℝ) :
    (vacuumBounce center).ConstraintAt time ∧
      (vacuumBounce center).PressureEquationAt time := by
  dsimp [HomogeneousFluidHistory.ConstraintAt, HomogeneousFluidHistory.constraintResidual,
    HomogeneousFluidHistory.PressureEquationAt, HomogeneousFluidHistory.pressureResidual]
  rw [vacuum_bounce_rate_is_actual_derivative,
    vacuum_bounce_acceleration_is_actual_second_derivative]
  dsimp [vacuumBounce]
  constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq (time - center)]

theorem vacuum_bounce_is_actual_fluid_evolution (center time : ℝ) :
    (vacuumBounce center).NonvacuousHomogeneousFluidEvolutionAt time := by
  exact (vacuumBounce center).field_equations_realize_nonvacuous_fluid_evolution time
    ⟨by norm_num [vacuumBounce], by norm_num [vacuumBounce]⟩
    (vacuum_bounce_is_regular center time)
    (Filter.Eventually.of_forall (fun nearby =>
      (vacuum_bounce_solves_constraint_and_pressure center nearby).1))
    (vacuum_bounce_solves_constraint_and_pressure center time).2

theorem a_zero_instantaneous_radius_rate_does_not_make_the_solution_static :
    ((vacuumBounce 0).NonvacuousHomogeneousFluidEvolutionAt 0 ∧
      (vacuumBounce 0).rate 0 = 0) ∧
        ¬(∀ time, (vacuumBounce 0).radius time = (vacuumBounce 0).radius 0) := by
  refine ⟨⟨vacuum_bounce_is_actual_fluid_evolution 0 0, ?_⟩, ?_⟩
  · simp [vacuum_bounce_rate_is_actual_derivative]
  · intro stationary
    have atOne := stationary 1
    norm_num [vacuumBounce] at atOne
    have aboveOne := (Real.one_lt_cosh).2 (by norm_num : (1 : ℝ) ≠ 0)
    linarith

def SameInstantaneousRadiusOnActualSolutions : Prop :=
  (∀ time, (vacuumBounce (-1)).NonvacuousHomogeneousFluidEvolutionAt time ∧
    (vacuumBounce 1).NonvacuousHomogeneousFluidEvolutionAt time) ∧
    (vacuumBounce (-1)).radius 0 = (vacuumBounce 1).radius 0

def SameFutureRadiusOnActualSolutions : Prop :=
  (vacuumBounce (-1)).radius 1 = (vacuumBounce 1).radius 1

theorem radius_alone_does_not_determine_the_future_of_actual_solutions :
    SameInstantaneousRadiusOnActualSolutions ∧ ¬SameFutureRadiusOnActualSolutions := by
  refine ⟨⟨fun time => ⟨vacuum_bounce_is_actual_fluid_evolution (-1) time,
    vacuum_bounce_is_actual_fluid_evolution 1 time⟩, ?_⟩, ?_⟩
  · norm_num [vacuumBounce, Real.cosh_neg]
  · dsimp [SameFutureRadiusOnActualSolutions, vacuumBounce]
    norm_num
    simpa using ne_of_gt ((Real.one_lt_cosh).2 (by norm_num : (2 : ℝ) ≠ 0))

theorem opposite_velocity_branches_explain_the_radius_only_ambiguity :
    0 < (vacuumBounce (-1)).rate 0 ∧ (vacuumBounce 1).rate 0 < 0 := by
  rw [vacuum_bounce_rate_is_actual_derivative, vacuum_bounce_rate_is_actual_derivative]
  have positive : 0 < Real.sinh 1 := (Real.sinh_pos_iff).2 (by norm_num)
  simpa only [sub_neg_eq_add, zero_add, zero_sub, Real.sinh_neg, neg_lt_zero]
    using And.intro positive positive

/-- Kinematic histories testing only what a local velocity-distance ratio
can determine. Neither is silently presented as the selected field solution. -/
def linearRadius (time : ℝ) : ℝ := 1 + time

def curvedRadius (time : ℝ) : ℝ := 1 + time + time ^ 2

theorem kinematic_histories_have_the_same_actual_local_hubble_rate :
    (0 < linearRadius 0 ∧ 0 < curvedRadius 0 ∧
      DifferentiableAt ℝ linearRadius 0 ∧ DifferentiableAt ℝ curvedRadius 0 ∧
      deriv linearRadius 0 / linearRadius 0 = 1 ∧
      deriv curvedRadius 0 / curvedRadius 0 = 1) ∧
        ¬(∀ time, linearRadius time = curvedRadius time) := by
  have linearDerivative : HasDerivAt linearRadius 1 0 := by
    simpa [linearRadius] using (hasDerivAt_id (0 : ℝ)).const_add 1
  have curvedDerivative : HasDerivAt curvedRadius 1 0 := by
    convert linearDerivative.add ((hasDerivAt_id (0 : ℝ)).pow 2) using 1
    norm_num
  refine ⟨⟨by norm_num [linearRadius], by norm_num [curvedRadius],
    linearDerivative.differentiableAt, curvedDerivative.differentiableAt, ?_, ?_⟩, ?_⟩
  · rw [linearDerivative.deriv]
    norm_num [linearRadius]
  · rw [curvedDerivative.deriv]
    norm_num [curvedRadius]
  · intro same
    have atOne := same 1
    norm_num [linearRadius, curvedRadius] at atOne

end

end ActualDynamicsControls

end PhysicsLogic.Papers.Lemaitre1927
