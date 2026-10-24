import PhysicsLogic.Framework.RandomDisplacementDiffusion
import PhysicsLogic.Framework.ThermalDragBrownianTransport
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Real.Pi.Bounds
import PhysicsLogic.Philosophy.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi

/-!
# Formal Logic of Smoluchowski's 1906 Brownian-Motion Paper

This module parses Smoluchowski's independent kinetic argument from empirical
exclusions through collision imbalance, equipartition, persistent direction,
large-particle drag, diffusion, and suspension stability.

Collision statistics, angular averaging, equipartition, path summation,
relaxation, drag, diffusion, and numerical comparisons remain explicit
proposition-valued theorem hypotheses.

The source-sensitive thermal-drag adapter constructs its route in
Smoluchowski's dependency order: collision imbalance supplies equipartition to
both particle-size regimes, persistent flight and gas analogy supply the
diffusion branch, and relaxation plus Stokes resistance supply the distinct
large-particle branch. It accepts no established diffusion or transport
endpoint as a premise.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SmoluchowskiBrownian1906

open PhysicsLogic.Philosophy.Probability
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

namespace PersistentFlight

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory StochasticDisplacement

abbrev AzimuthHistory := Nat -> Real
abbrev Frame := Fin 3 -> StochasticDisplacement.Vector 3

def azimuthLaw : Measure Real := cond volume (Set.Ioc 0 (2 * Real.pi))

instance azimuthLaw_isProbabilityMeasure : IsProbabilityMeasure azimuthLaw := by
  apply cond_isProbabilityMeasure_of_finite
  · simp only [Real.volume_Ioc, sub_zero, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt (by positivity : 0 < 2 * Real.pi)
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top

def historyLaw : Measure AzimuthHistory := Measure.infinitePi (fun _step : Nat => azimuthLaw)

instance historyLaw_isProbabilityMeasure : IsProbabilityMeasure historyLaw := by
  unfold historyLaw
  infer_instance

theorem collision_azimuths_are_independent_and_uniform :
    iIndepFun (fun step (history : AzimuthHistory) => history step) historyLaw /\
      ∀ step, historyLaw.map (fun history => history step) = azimuthLaw := by
  exact ⟨iIndepFun_infinitePi (fun _ => measurable_id),
    fun step => Measure.infinitePi_map_eval (fun _ : Nat => azimuthLaw) step⟩

/-- A fixed initial direction is a coordinate choice, not a centered ensemble.
Each collision rotates the forward axis by the fixed deflection angle and
chooses a fresh uniform azimuth around the preceding forward axis. -/
def initialFrame : Frame := fun direction axis => if direction = axis then 1 else 0

def advanceFrame (angle azimuth : Real) (frame : Frame) : Frame :=
  ![Real.cos angle • frame 0 + Real.sin angle •
      (Real.cos azimuth • frame 1 + Real.sin azimuth • frame 2),
    (-Real.sin angle) • frame 0 + Real.cos angle •
      (Real.cos azimuth • frame 1 + Real.sin azimuth • frame 2),
    (-Real.sin azimuth) • frame 1 + Real.cos azimuth • frame 2]

def flightFrame (angle : Real) (history : AzimuthHistory) : Nat -> Frame
  | 0 => initialFrame
  | step + 1 => advanceFrame angle (history step) (flightFrame angle history step)

def OrthonormalFrameAt (frame : Frame) : Prop :=
  ∀ first second, _root_.dotProduct (frame first) (frame second) = if first = second then 1 else 0

theorem initial_frame_is_orthonormal : OrthonormalFrameAt initialFrame := by
  intro first second
  fin_cases first <;> fin_cases second <;> norm_num [initialFrame, _root_.dotProduct, Fin.sum_univ_succ]

theorem fixed_angle_rotation_preserves_frame (angle azimuth : Real) (frame : Frame)
    (orthonormal : OrthonormalFrameAt frame) : OrthonormalFrameAt (advanceFrame angle azimuth frame) := by
  unfold OrthonormalFrameAt at orthonormal
  have cosineAngle : Real.cos angle ^ 2 = 1 - Real.sin angle ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq angle]
  have cosineAzimuth : Real.cos azimuth ^ 2 = 1 - Real.sin azimuth ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq azimuth]
  intro first second
  fin_cases first <;> fin_cases second <;>
    simp [advanceFrame, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      orthonormal, smul_eq_mul] <;> ring_nf <;>
    simp only [cosineAngle, cosineAzimuth] <;> ring

theorem flight_frame_is_orthonormal (angle : Real) (history : AzimuthHistory) (step : Nat) :
    OrthonormalFrameAt (flightFrame angle history step) := by
  induction step with
  | zero => exact initial_frame_is_orthonormal
  | succ step ih => exact fixed_angle_rotation_preserves_frame angle (history step) _ ih

def process (segmentLength angle : Real) : StochasticDisplacement.Process AzimuthHistory 3 where
  law := historyLaw
  increment := fun step history => segmentLength • flightFrame angle history step 0

theorem constructed_flight_has_fixed_segment_length (segmentLength angle : Real)
    (step : Nat) (history : AzimuthHistory) :
    squaredLength ((process segmentLength angle).increment step history) = segmentLength ^ 2 := by
  simp only [squaredLength, pow_two]
  change _root_.dotProduct (segmentLength • flightFrame angle history step 0)
    (segmentLength • flightFrame angle history step 0) = segmentLength * segmentLength
  rw [smul_dotProduct, dotProduct_smul, flight_frame_is_orthonormal angle history step 0 0]
  simp only [ite_true, smul_eq_mul, mul_one]

theorem constructed_flight_has_fixed_deflection (segmentLength angle : Real)
    (step : Nat) (history : AzimuthHistory) :
    StochasticDisplacement.dotProduct ((process segmentLength angle).increment step history)
        ((process segmentLength angle).increment (step + 1) history) =
      segmentLength ^ 2 * Real.cos angle := by
  have orthonormal := flight_frame_is_orthonormal angle history step
  unfold OrthonormalFrameAt at orthonormal
  change _root_.dotProduct (segmentLength • flightFrame angle history step 0)
    (segmentLength • advanceFrame angle (history step) (flightFrame angle history step) 0) = _
  simp [advanceFrame, smul_dotProduct, dotProduct_smul, dotProduct_add,
    orthonormal, smul_eq_mul, pow_two, mul_assoc, mul_comm]

theorem flight_coordinates_are_continuous (angle : Real) (step : Nat) :
    ∀ direction axis, Continuous (fun history => flightFrame angle history step direction axis) := by
  induction step with
  | zero => intro direction axis; exact continuous_const
  | succ step ih =>
    intro direction axis
    have first := ih 0 axis
    have second := ih 1 axis
    have third := ih 2 axis
    have azimuth : Continuous (fun history : AzimuthHistory => history step) := continuous_apply step
    fin_cases direction <;> dsimp [flightFrame, advanceFrame] <;>
      (try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]) <;> fun_prop

theorem constructed_flight_has_square_integrable_steps (segmentLength angle : Real) (count : Nat) :
    SquareIntegrableStepsAt (process segmentLength angle) count := by
  letI : IsProbabilityMeasure (process segmentLength angle).law := historyLaw_isProbabilityMeasure
  intro step _stepMem axis
  have continuousCoordinate : Continuous (fun history => (process segmentLength angle).increment step history axis) :=
    continuous_const.mul (flight_coordinates_are_continuous angle step 0 axis)
  apply MemLp.of_bound continuousCoordinate.aestronglyMeasurable (abs segmentLength)
  apply Filter.Eventually.of_forall
  intro history
  have coordinateBound : ((process segmentLength angle).increment step history axis) ^ 2 <= segmentLength ^ 2 := by
    rw [← constructed_flight_has_fixed_segment_length segmentLength angle step history]
    exact Finset.single_le_sum (fun a _ => sq_nonneg _) (Finset.mem_univ axis)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs ((process segmentLength angle).increment step history axis), sq_abs segmentLength,
    abs_nonneg segmentLength, abs_nonneg ((process segmentLength angle).increment step history axis)]

theorem constructed_flight_is_a_probability_moment_model (segmentLength angle : Real) (count : Nat) :
    ProbabilityMomentDataAt (process segmentLength angle) count :=
  ⟨historyLaw_isProbabilityMeasure, constructed_flight_has_square_integrable_steps segmentLength angle count⟩

theorem diagonal_cross_moment_is_segment_square (segmentLength angle : Real) (step : Nat) :
    stepCrossMoment (process segmentLength angle) step step = segmentLength ^ 2 := by
  have pointwise : ∀ history, StochasticDisplacement.dotProduct
      ((process segmentLength angle).increment step history)
      ((process segmentLength angle).increment step history) = segmentLength ^ 2 := by
    intro history
    simpa only [StochasticDisplacement.dotProduct, squaredLength, pow_two] using
      constructed_flight_has_fixed_segment_length segmentLength angle step history
  unfold stepCrossMoment
  simp_rw [pointwise]
  simp only [process, integral_const, probReal_univ, one_smul]

/-- Original p. 766 equation (5), applied inside the product azimuth integral:
integrating the newest collision projects its direction onto the preceding
one with factor cos(epsilon). This mathematical integration remains explicit;
neither a finite-path MSD nor a diffusion-limit formula is an input. -/
def AngularProjectionCalculationAt (segmentLength angle : Real) : Prop :=
  ∀ first step, first <= step ->
    stepCrossMoment (process segmentLength angle) first (step + 1) =
      Real.cos angle * stepCrossMoment (process segmentLength angle) first step

def pastStepProjection (segmentLength angle : Real) (count : Nat) : Real :=
  ∑ step ∈ Finset.range count, stepCrossMoment (process segmentLength angle) step count

theorem actual_angular_projection_gives_source_recurrence (segmentLength angle : Real)
    (angularAverage : AngularProjectionCalculationAt segmentLength angle) (count : Nat) :
    pastStepProjection segmentLength angle (count + 1) =
      Real.cos angle * (pastStepProjection segmentLength angle count + segmentLength ^ 2) := by
  unfold pastStepProjection
  rw [Finset.sum_range_succ]
  simp_rw [angularAverage count count (le_refl count)]
  have projected : (∑ step ∈ Finset.range count,
      stepCrossMoment (process segmentLength angle) step (count + 1)) =
      Real.cos angle * ∑ step ∈ Finset.range count,
        stepCrossMoment (process segmentLength angle) step count := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro step stepMem
    exact angularAverage step count (Nat.le_of_lt (Finset.mem_range.mp stepMem))
  rw [projected, diagonal_cross_moment_is_segment_square]
  ring

theorem angular_projection_sums_to_geometric_persistence (segmentLength angle : Real)
    (cosineNotOne : Real.cos angle ≠ 1)
    (angularAverage : AngularProjectionCalculationAt segmentLength angle) (count : Nat) :
    pastStepProjection segmentLength angle count =
      segmentLength ^ 2 * Real.cos angle * (1 - Real.cos angle ^ count) / (1 - Real.cos angle) := by
  have denominator : 1 - Real.cos angle ≠ 0 := sub_ne_zero.mpr (Ne.symm cosineNotOne)
  induction count with
  | zero => simp [pastStepProjection]
  | succ count ih =>
    rw [actual_angular_projection_gives_source_recurrence segmentLength angle angularAverage count, ih, pow_succ]
    field_simp
    ring

/-- Original p. 767 equation (8): n collision angles join n+1 segments.
This is the finite equal-segment model, before the small-loss/large-count
truncation in equation (12). -/
def finitePathFactor (cosine : Real) (collisions : Nat) : Real :=
  (collisions : Real) * (1 + cosine) / (1 - cosine) +
    (1 - 2 * cosine - cosine ^ 2 + 2 * cosine ^ (collisions + 2)) / (1 - cosine) ^ 2

theorem finite_path_starts_with_one_segment (cosine : Real) (cosineNotOne : cosine ≠ 1) :
    finitePathFactor cosine 0 = 1 := by
  unfold finitePathFactor
  have denominator : 1 - cosine ≠ 0 := sub_ne_zero.mpr (Ne.symm cosineNotOne)
  norm_num
  field_simp
  ring

theorem finite_path_factor_obeys_printed_recurrence (cosine : Real) (cosineNotOne : cosine ≠ 1)
    (collisions : Nat) :
    finitePathFactor cosine (collisions + 1) = finitePathFactor cosine collisions + 1 +
      2 * cosine * (1 - cosine ^ (collisions + 1)) / (1 - cosine) := by
  unfold finitePathFactor
  have denominator : 1 - cosine ≠ 0 := sub_ne_zero.mpr (Ne.symm cosineNotOne)
  simp only [Nat.cast_add, Nat.cast_one, pow_add]
  field_simp
  ring

theorem angular_average_derives_actual_finite_path_mean_square (segmentLength angle : Real)
    (cosineNotOne : Real.cos angle ≠ 1)
    (angularAverage : AngularProjectionCalculationAt segmentLength angle) (collisions : Nat) :
    meanSquareDisplacement (process segmentLength angle) (collisions + 1) =
      segmentLength ^ 2 * finitePathFactor (Real.cos angle) collisions := by
  induction collisions with
  | zero =>
    rw [finite_path_starts_with_one_segment _ cosineNotOne, mul_one,
      mean_square_is_sum_of_actual_cross_moments _ 1
        (constructed_flight_has_square_integrable_steps segmentLength angle 1)]
    simpa using diagonal_cross_moment_is_segment_square segmentLength angle 0
  | succ collisions ih =>
    rw [mean_square_successor_retains_cross_moments _ (collisions + 1)
      (constructed_flight_has_square_integrable_steps segmentLength angle _), ih,
      diagonal_cross_moment_is_segment_square]
    change _ + segmentLength ^ 2 + 2 * pastStepProjection segmentLength angle (collisions + 1) = _
    rw [angular_projection_sums_to_geometric_persistence segmentLength angle cosineNotOne angularAverage,
      finite_path_factor_obeys_printed_recurrence _ cosineNotOne]
    ring

theorem finite_path_factor_is_positive (cosine : Real) (cosineNonnegative : 0 <= cosine)
    (cosineSmall : cosine < 1) (collisions : Nat) : 0 < finitePathFactor cosine collisions := by
  induction collisions with
  | zero => rw [finite_path_starts_with_one_segment _ (ne_of_lt cosineSmall)]; norm_num
  | succ collisions ih =>
    rw [finite_path_factor_obeys_printed_recurrence _ (ne_of_lt cosineSmall)]
    have remainder : 0 <= 2 * cosine * (1 - cosine ^ (collisions + 1)) / (1 - cosine) := by
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) cosineNonnegative)
        (sub_nonneg.mpr (pow_le_one₀ cosineNonnegative cosineSmall.le))) (sub_pos.mpr cosineSmall).le
    linarith

theorem actual_finite_flight_realizes_nonvacuous_displacement (segmentLength angle : Real)
    (lengthPositive : 0 < segmentLength) (cosineNonnegative : 0 <= Real.cos angle)
    (cosineSmall : Real.cos angle < 1)
    (angularAverage : AngularProjectionCalculationAt segmentLength angle) (collisions : Nat) :
    (observationAt (process segmentLength angle) (collisions + 1)).NonvacuousSpreadingAt := by
  apply nonvacuous_process_spread_retains_actual_observation
  refine ⟨constructed_flight_is_a_probability_moment_model segmentLength angle _, by omega, ?_⟩
  rw [angular_average_derives_actual_finite_path_mean_square segmentLength angle (ne_of_lt cosineSmall)
    angularAverage collisions]
  exact mul_pos (sq_pos_of_pos lengthPositive)
    (finite_path_factor_is_positive _ cosineNonnegative cosineSmall collisions)

theorem finite_path_factor_retains_exact_loss_remainder (cosine : Real) (cosineNotOne : cosine ≠ 1)
    (collisions : Nat) :
    finitePathFactor cosine collisions = 2 * (collisions : Real) / (1 - cosine) + 1 - collisions -
      2 * (cosine ^ 2 - cosine ^ (collisions + 2)) / (1 - cosine) ^ 2 := by
  have denominator : 1 - cosine ≠ 0 := sub_ne_zero.mpr (Ne.symm cosineNotOne)
  unfold finitePathFactor
  field_simp
  ring

theorem finite_path_to_leading_ratio_retains_count_correction (cosine : Real)
    (cosineNotOne : cosine ≠ 1) (collisions : Nat) (positiveCount : 0 < collisions) :
    finitePathFactor cosine collisions / (2 * (collisions : Real) / (1 - cosine)) =
      (1 + cosine) / 2 +
        (1 - 2 * cosine - cosine ^ 2 + 2 * cosine ^ (collisions + 2)) /
          (2 * (1 - cosine)) * (collisions : Real)⁻¹ := by
  have denominator : 1 - cosine ≠ 0 := sub_ne_zero.mpr (Ne.symm cosineNotOne)
  have countNonzero : (collisions : Real) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr positiveCount)
  unfold finitePathFactor
  field_simp

/-- Increasing the collision count at fixed nonzero deflection does not
remove the small-loss correction. Equation (12) also discards that correction;
the condition n*delta > 1 alone is not a relative-error guarantee. -/
theorem large_count_limit_does_not_erase_fixed_deflection_correction
    (cosine : Real) (cosineNonnegative : 0 <= cosine) (cosineSmall : cosine < 1) :
    Filter.Tendsto (fun collisions : Nat => finitePathFactor cosine collisions /
      (2 * (collisions : Real) / (1 - cosine))) Filter.atTop (nhds ((1 + cosine) / 2)) /\
      (1 + cosine) / 2 < 1 := by
  have powers : Filter.Tendsto (fun n : Nat => cosine ^ (n + 2)) Filter.atTop (nhds (0 : Real)) := by
    simpa only [pow_add, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one cosineNonnegative cosineSmall).mul_const (cosine ^ 2)
  have inverses : Filter.Tendsto (fun n : Nat => (n : Real)⁻¹) Filter.atTop (nhds (0 : Real)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have numerator : Filter.Tendsto
      (fun n : Nat => 1 - 2 * cosine - cosine ^ 2 + 2 * cosine ^ (n + 2))
      Filter.atTop (nhds (1 - 2 * cosine - cosine ^ 2)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := 1 - 2 * cosine - cosine ^ 2)).add (powers.const_mul 2)
  have correction : Filter.Tendsto (fun n : Nat =>
      (1 - 2 * cosine - cosine ^ 2 + 2 * cosine ^ (n + 2)) /
        (2 * (1 - cosine)) * (n : Real)⁻¹) Filter.atTop (nhds (0 : Real)) := by
    simpa only [mul_zero] using (numerator.div_const (2 * (1 - cosine))).mul inverses
  have combined : Filter.Tendsto (fun n : Nat => (1 + cosine) / 2 +
      (1 - 2 * cosine - cosine ^ 2 + 2 * cosine ^ (n + 2)) /
        (2 * (1 - cosine)) * (n : Real)⁻¹) Filter.atTop (nhds ((1 + cosine) / 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 + cosine) / 2)).add correction
  refine ⟨combined.congr' ?_, by linarith⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with count countBound
  exact (finite_path_to_leading_ratio_retains_count_correction cosine (ne_of_lt cosineSmall) count
    (by omega)).symm

theorem actual_adjacent_cross_moment_retains_deflection (segmentLength angle : Real) (step : Nat) :
    stepCrossMoment (process segmentLength angle) step (step + 1) = segmentLength ^ 2 * Real.cos angle := by
  unfold stepCrossMoment
  simp_rw [constructed_flight_has_fixed_deflection]
  simp only [process, integral_const, probReal_univ, one_smul]

theorem first_segment_has_raw_second_moment (segmentLength angle : Real) :
    (observationAt (process segmentLength angle) 1).meanSquare = segmentLength ^ 2 := by
  change meanSquareDisplacement (process segmentLength angle) 1 = _
  rw [mean_square_is_sum_of_actual_cross_moments _ 1
    (constructed_flight_has_square_integrable_steps segmentLength angle 1)]
  simpa using diagonal_cross_moment_is_segment_square segmentLength angle 0

theorem fixed_initial_direction_has_zero_central_dispersion (segmentLength angle : Real) :
    (observationAt (process segmentLength angle) 1).centeredMeanSquare = 0 := by
  simp [Observation.centeredMeanSquare, Observation.meanVector, observationAt, prefixDisplacement,
    process, flightFrame, squaredLength]

namespace Countermodels

theorem positive_raw_displacement_does_not_supply_statistical_dispersion :
    (observationAt (process 1 (Real.pi / 3)) 1).NonvacuousSpreadingAt /\
      ¬(observationAt (process 1 (Real.pi / 3)) 1).PositiveDispersionAt := by
  refine ⟨⟨probability_moment_data_gives_physical_prefix_observation _ 1
    (constructed_flight_is_a_probability_moment_model 1 (Real.pi / 3) 1), ?_⟩, ?_⟩
  · rw [first_segment_has_raw_second_moment]
    norm_num
  · intro positive
    have variancePositive := positive.2
    rw [fixed_initial_direction_has_zero_central_dispersion] at variancePositive
    exact (lt_irrefl 0) variancePositive

theorem independent_collision_azimuths_do_not_erase_raw_cross_moments :
    (iIndepFun (fun step (history : AzimuthHistory) => history step) historyLaw /\
      ProbabilityMomentDataAt (process 1 (Real.pi / 3)) 2) /\
      ¬stepCrossMoment (process 1 (Real.pi / 3)) 0 1 = 0 := by
  refine ⟨⟨collision_azimuths_are_independent_and_uniform.1,
    constructed_flight_is_a_probability_moment_model 1 (Real.pi / 3) 2⟩, ?_⟩
  rw [actual_adjacent_cross_moment_retains_deflection 1 (Real.pi / 3) 0]
  norm_num [Real.cos_pi_div_three]

theorem coarse_many_collision_gate_does_not_make_finite_factor_exactly_leading :
    (ProbabilityMomentDataAt (process 1 (Real.pi / 3)) 4 /\
      1 < (3 : Real) * (1 - Real.cos (Real.pi / 3)) /\
      0 < Real.cos (Real.pi / 3) /\ Real.cos (Real.pi / 3) < 1) /\
      ¬finitePathFactor (Real.cos (Real.pi / 3)) 3 = 2 * (3 : Real) / (1 - Real.cos (Real.pi / 3)) := by
  refine ⟨⟨constructed_flight_is_a_probability_moment_model 1 (Real.pi / 3) 4, ?_⟩, ?_⟩ <;>
    norm_num [finitePathFactor, Real.cos_pi_div_three]

theorem increasing_count_alone_does_not_give_unit_relative_asymptotics :
    Filter.Tendsto (fun n : Nat => finitePathFactor (1 / 2) n / (2 * (n : Real) / (1 - 1 / 2)))
      Filter.atTop (nhds (3 / 4 : Real)) /\
      ¬Filter.Tendsto (fun n : Nat => finitePathFactor (1 / 2) n / (2 * (n : Real) / (1 - 1 / 2)))
        Filter.atTop (nhds (1 : Real)) := by
  have limit : Filter.Tendsto
      (fun n : Nat => finitePathFactor (1 / 2) n / (2 * (n : Real) / (1 - 1 / 2)))
      Filter.atTop (nhds (3 / 4 : Real)) := by
    convert (large_count_limit_does_not_erase_fixed_deflection_correction
      (1 / 2) (by norm_num) (by norm_num)).1 using 1
    norm_num
  refine ⟨limit, ?_⟩
  intro unitLimit
  have impossible := tendsto_nhds_unique limit unitLimit
  norm_num at impossible

end Countermodels

end

end PersistentFlight

universe u

structure BrownianTypes where
  Description : Type u
  System : Type u
  Particle : Type u
  Medium : Type u
  Collision : Type u
  CollisionExcess : Type u
  Path : Type u
  Velocity : Type u
  Energy : Type u
  Time : Type u
  Displacement : Type u
  Resistance : Type u
  DiffusionCoefficient : Type u
  Profile : Type u
  Observation : Type u
  Regime : Type u

/-- Typed name for Smoluchowski's persistent-flight diffusion route. -/
inductive SmoluchowskiRandomDisplacementDiffusionDerivation where
  | persistentCollisionFlightAndGasKineticDiffusionAnalogy
deriving DecidableEq, Repr

inductive SmoluchowskiBrownianTheory where
  | kineticCollisionTheory

inductive SmoluchowskiBrownianWorld where
  | selectedSuspensionProcess

/-- The exact geometric loss and the paper's quadratic small-angle model are
separate descriptions of one selected physical deflection observable. -/
inductive SmallAngleApproximationDescription where
  | exactCosineGeometry
  | quadraticDeflectionModel
deriving DecidableEq, Repr

inductive SmallAngleObservable where
  | cosineLoss
deriving DecidableEq, Repr

/-- Smoluchowski's paper-local source of the shared thermal-drag mechanism. -/
inductive SmoluchowskiThermalDragDerivation where
  | collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion
deriving DecidableEq, Repr

/-- The paper-local join between persistent flight and large-particle drag. -/
inductive SmoluchowskiDiffusionThermalDragHandoffDerivation where
  | finiteCollisionExcessPersistentSmallFlightLargeRelaxationAndApproximateCoefficient
deriving DecidableEq, Repr

structure BrownianFramework (T : BrownianTypes) where
  kineticDescription : T.Description
  selectedSystem : T.System
  selectedParticle : T.Particle
  selectedMedium : T.Medium
  molecularCollision : T.Collision
  positiveCollisionExcess : T.CollisionExcess
  negativeCollisionExcess : T.CollisionExcess
  zigzagPath : T.Path
  microscopicVelocity : T.Velocity
  visibleVelocity : T.Velocity
  stationaryKineticEnergy : T.Energy
  observationInterval : T.Time
  relaxationTime : T.Time
  rmsDisplacement : T.Displacement
  stokesResistance : T.Resistance
  selectedDiffusionCoefficient : T.DiffusionCoefficient
  gravitationalProfile : T.Profile
  selectedObservation : T.Observation
  experimentalRegime : T.Regime
  kineticRegime : T.Regime
  smallParticleRegime : T.Regime
  largeParticleRegime : T.Regime
  diffusionRegime : T.Regime
  suspensionRegime : T.Regime

  particleMassValue : Real
  molecularMassValue : Real
  molecularSpeedValue : Real
  particleSpeedValue : Real
  collisionRateValue : Real
  persistentSegmentLengthValue : Real
  directionDeflectionAngleValue : Real
  directionDeflectionDeltaValue : Real
  directionDeflectionExactCosineLossValue : Real
  directionDeflectionApproximationToleranceValue : Real
  persistentSegmentCountValue : Real
  observationDurationValue : Real
  rmsDisplacementValueAt : T.Displacement → Real
  relaxationTimeValue : Real
  resistanceValueAt : T.Resistance → Real
  relaxationVelocityValueAt : Real → Real
  effectiveFreePathValue : Real
  preliminaryRelaxationDisplacementValue : Real
  fluidViscosityValue : Real
  particleRadiusValue : Real

  validAt : T.Description → T.Regime → Prop

  brownianMotionGeneralAcrossSubstances : T.Observation → T.Regime → Prop
  motionStrongerForSmallerParticles : T.Observation → T.Regime → Prop
  motionDependsOnMediumViscosity : T.Observation → T.Medium → T.Regime → Prop
  motionPersistsWhileSuspended : T.Observation → T.Regime → Prop
  controlledExternalChangesLeaveMotion : T.Observation → T.Regime → Prop
  convectionExplanationExcluded : T.Observation → T.Regime → Prop
  illuminationExplanationExcluded : T.Observation → T.Regime → Prop
  capillaryExplanationExcluded : T.Observation → T.Regime → Prop
  externalCauseSurveyExhaustive : T.Observation → T.Regime → Prop

  molecularImpactsDriveParticle :
    T.Collision → T.Particle → T.Medium → T.Regime → Prop
  individualImpulseMicroscopicallySmall :
    T.Collision → T.Particle → T.Regime → Prop
  collisionDirectionsStatisticallyBalanced :
    T.Collision → T.Regime → Prop
  positiveAndNegativeExcessesEquiprobableAt :
    T.Collision → T.CollisionExcess → T.CollisionExcess →
      T.Regime → Prop
  collisionExcessAssignedPositiveWeightAt :
    T.Collision → T.CollisionExcess → T.Regime → Prop
  finiteCollisionExcessScalesAsSquareRoot :
    T.Collision → T.Time → T.Regime → Prop
  collisionImpulsesCancelExactly :
    T.Collision → T.Time → T.Regime → Prop
  randomExcessProducesMacroscopicVelocityChange :
    T.Collision → T.Particle → T.Time → T.Regime → Prop
  equipartitionSetsStationaryEnergy :
    T.Particle → T.Medium → T.Energy → T.Regime → Prop
  stationaryEnergyBoundsVelocityGrowth :
    T.Energy → T.Velocity → T.Regime → Prop
  microscopicDirectionChangesRapidly :
    T.Particle → T.Velocity → T.Regime → Prop
  microscopeTracksAveragedPosition :
    T.Observation → T.Particle → T.Time → T.Regime → Prop
  visibleMotionIsProjectionOfSpatialMotion :
    T.Observation → T.Path → T.Regime → Prop
  visibleVelocityEqualsMicroscopicVelocity :
    T.Velocity → T.Velocity → T.Regime → Prop

  particleSmallRelativeToMeanFreePath : T.Particle → T.Medium → T.Regime → Prop
  neighboringMediumResponseNegligible : T.Particle → T.Medium → T.Regime → Prop
  successiveCollisionsIndependent : T.Collision → T.Regime → Prop
  collisionPlaneIsotropic : T.Collision → T.Regime → Prop
  typicalSpeedTreatedAsConstant : T.Velocity → T.Regime → Prop
  directionPersistentAcrossOneCollision :
    T.Path → T.Collision → T.Regime → Prop
  equalSegmentApproximation : T.Path → T.Regime → Prop
  angularAveragingCalculationSupplied : T.Path → T.Collision → T.Regime → Prop
  manyCollisionLimitApplicable : T.Path → T.Regime → Prop
  meanSquareDisplacementLinear :
    T.Path → T.Time → T.Regime → Prop
  rmsDisplacementSquareRootLaw :
    T.Displacement → T.Time → T.Regime → Prop
  displacementIndependentOfParticleMass :
    T.Displacement → T.Particle → T.Regime → Prop
  persistentPathFormulaExactMicroscopicDynamics : T.Path → T.Regime → Prop

  particleLargeRelativeToMeanFreePath : T.Particle → T.Medium → T.Regime → Prop
  neighboringMediumPartlyFollowsParticle :
    T.Particle → T.Medium → T.Regime → Prop
  relaxationLawCalculated :
    T.Particle → T.Resistance → T.Time → T.Regime → Prop
  relaxationTimeDefinesEffectiveStraightSegment :
    T.Time → T.Path → T.Regime → Prop
  randomFlightReplacementApplicable : T.Path → T.Regime → Prop
  stokesResistanceApplicable :
    T.Particle → T.Medium → T.Resistance → T.Regime → Prop
  largeParticleSpreadCalculated :
    T.Displacement → T.Resistance → T.Time → T.Regime → Prop
  nearAgreementWithEinsteinCoefficient :
    T.Displacement → T.Regime → Prop
  numericalFactorDiffersFromEinstein :
    T.Displacement → T.Regime → Prop
  exactCoefficientAgreementWithEinstein :
    T.Displacement → T.Regime → Prop

  gasMoleculeAnalogyApplicable :
    T.Particle → T.Medium → T.Regime → Prop
  stochasticSpreadImpliesDiffusiveTransport :
    T.Displacement → T.System → T.Regime → Prop
  diffusionCoefficientCalculated :
    T.DiffusionCoefficient → T.Displacement → T.Regime → Prop
  suspendedParticlesDiffuseThroughMedium :
    T.System → T.DiffusionCoefficient → T.Regime → Prop
  observedEmulsionDiffusionSupportsPrediction :
    T.Observation → T.System → T.Regime → Prop
  osmoticConsequencesExpected : T.System → T.Regime → Prop

  gravityActsOnSuspendedParticles : T.System → T.Regime → Prop
  stationaryGravitationalProfileCalculated :
    T.Profile → T.DiffusionCoefficient → T.Regime → Prop
  realStabilitySignificantForVisibleParticles : T.Profile → T.Regime → Prop
  viscousSettlingCanBeObservationallyHidden :
    T.Particle → T.Medium → T.Regime → Prop
  apparentStabilityExplainedBySlowSettling :
    T.System → T.Regime → Prop
  aggregationMechanismResolved : T.System → T.Regime → Prop
  stabilityMechanismsExhaustAllObservations : T.System → T.Regime → Prop

  directExperimentalVerificationCompleted : T.Observation → Prop
  agreementStronglySupportsKineticInterpretation :
    T.Observation → T.Description → T.Regime → Prop
  approximationValidForLiquidsWithoutQualification : T.Regime → Prop

namespace BrownianFramework

variable {T : BrownianTypes}

def validityContext
    (framework : BrownianFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.validAt

def ExperimentalRecord (framework : BrownianFramework T) : Prop :=
  framework.brownianMotionGeneralAcrossSubstances
      framework.selectedObservation framework.experimentalRegime ∧
    framework.motionStrongerForSmallerParticles
      framework.selectedObservation framework.experimentalRegime ∧
    framework.motionDependsOnMediumViscosity
      framework.selectedObservation framework.selectedMedium
        framework.experimentalRegime ∧
    framework.motionPersistsWhileSuspended
      framework.selectedObservation framework.experimentalRegime ∧
    framework.controlledExternalChangesLeaveMotion
      framework.selectedObservation framework.experimentalRegime

def ExternalCauseAssessment (framework : BrownianFramework T) : Prop :=
  framework.ExperimentalRecord →
    framework.convectionExplanationExcluded
        framework.selectedObservation framework.experimentalRegime ∧
      framework.illuminationExplanationExcluded
        framework.selectedObservation framework.experimentalRegime ∧
      framework.capillaryExplanationExcluded
        framework.selectedObservation framework.experimentalRegime ∧
      ¬framework.externalCauseSurveyExhaustive
        framework.selectedObservation framework.experimentalRegime

theorem experimental_generality_and_controls_exclude_named_macroscopic_causes
    (framework : BrownianFramework T)
    (record : framework.ExperimentalRecord)
    (assessment : framework.ExternalCauseAssessment) :
    framework.convectionExplanationExcluded
        framework.selectedObservation framework.experimentalRegime ∧
      framework.illuminationExplanationExcluded
        framework.selectedObservation framework.experimentalRegime ∧
      framework.capillaryExplanationExcluded
        framework.selectedObservation framework.experimentalRegime ∧
      ¬framework.externalCauseSurveyExhaustive
        framework.selectedObservation framework.experimentalRegime :=
  assessment record

/-!
Raw local assumptions for Smoluchowski's molecular-impact picture. The
preceding exclusion of named macroscopic causes is deliberately not included:
the source-ordered setup below receives that conclusion from the experimental
route.
-/
def KineticImpulseConditions (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.kineticRegime ∧
    framework.molecularImpactsDriveParticle
      framework.molecularCollision framework.selectedParticle
        framework.selectedMedium framework.kineticRegime ∧
    framework.individualImpulseMicroscopicallySmall
      framework.molecularCollision framework.selectedParticle
        framework.kineticRegime ∧
    framework.collisionDirectionsStatisticallyBalanced
      framework.molecularCollision framework.kineticRegime

def KineticImpulseSetup (framework : BrownianFramework T) : Prop :=
  framework.convectionExplanationExcluded
      framework.selectedObservation framework.experimentalRegime ∧
    framework.illuminationExplanationExcluded
      framework.selectedObservation framework.experimentalRegime ∧
    framework.capillaryExplanationExcluded
      framework.selectedObservation framework.experimentalRegime ∧
    framework.validityContext.validAt
      framework.kineticDescription framework.kineticRegime ∧
    framework.molecularImpactsDriveParticle
      framework.molecularCollision framework.selectedParticle
        framework.selectedMedium framework.kineticRegime ∧
    framework.individualImpulseMicroscopicallySmall
      framework.molecularCollision framework.selectedParticle
        framework.kineticRegime ∧
    framework.collisionDirectionsStatisticallyBalanced
      framework.molecularCollision framework.kineticRegime

/-!
Smoluchowski's random-excess argument explicitly assumes equal probabilities
for positive and negative excesses. This gives a predictive branching model;
it does not establish that the model exhausts fundamental possibilities.
-/
def BinomialExcessBranchingSetup
    (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.kineticRegime ∧
    framework.collisionDirectionsStatisticallyBalanced
      framework.molecularCollision framework.kineticRegime ∧
    framework.positiveAndNegativeExcessesEquiprobableAt
      framework.molecularCollision framework.positiveCollisionExcess
        framework.negativeCollisionExcess framework.kineticRegime ∧
    framework.positiveCollisionExcess ≠ framework.negativeCollisionExcess

def BinomialPositiveSupportCalculation
    (framework : BrownianFramework T) : Prop :=
  framework.BinomialExcessBranchingSetup →
    framework.collisionExcessAssignedPositiveWeightAt
        framework.molecularCollision framework.positiveCollisionExcess
          framework.kineticRegime ∧
      framework.collisionExcessAssignedPositiveWeightAt
        framework.molecularCollision framework.negativeCollisionExcess
          framework.kineticRegime

def toProbabilisticDescription
    (framework : BrownianFramework T) :
    ProbabilisticDescription
      T.Description T.System T.CollisionExcess where
  assignsPositiveWeight := fun description system excess =>
    description = framework.kineticDescription ∧
      system = framework.selectedSystem ∧
        framework.collisionExcessAssignedPositiveWeightAt
          framework.molecularCollision excess framework.kineticRegime

def PredictiveCollisionExcessBranching
    (framework : BrownianFramework T) : Prop :=
  framework.toProbabilisticDescription.PredictivelyBranchesAt
    framework.kineticDescription framework.selectedSystem

theorem equiprobable_binomial_excess_realizes_predictive_branching
    (framework : BrownianFramework T)
    (setup : framework.BinomialExcessBranchingSetup)
    (calculation : framework.BinomialPositiveSupportCalculation) :
    framework.toProbabilisticDescription.PredictivelyBranchesAt
      framework.kineticDescription framework.selectedSystem := by
  have weights := calculation setup
  rcases setup with ⟨_valid, _balanced, _equiprobable, distinct⟩
  exact
    ⟨framework.positiveCollisionExcess,
      framework.negativeCollisionExcess,
      ⟨rfl, rfl, weights.1⟩,
      ⟨rfl, rfl, weights.2⟩,
      distinct⟩

theorem binomial_excess_entails_ontic_branching_only_through_complete_state_and_soundness
    (framework : BrownianFramework T)
    (possibility :
      PossibilityContext T.System T.CollisionExcess)
    (setup : framework.BinomialExcessBranchingSetup)
    (calculation : framework.BinomialPositiveSupportCalculation)
    (complete : possibility.stateComplete framework.selectedSystem)
    (sound : framework.toProbabilisticDescription.SoundFor
      possibility framework.kineticDescription) :
    possibility.OnticallyBranchesAt framework.selectedSystem :=
  complete_state_and_sound_prediction_imply_ontic_branching
    framework.toProbabilisticDescription possibility
      framework.kineticDescription framework.selectedSystem complete sound
        (framework
          |>.equiprobable_binomial_excess_realizes_predictive_branching
            setup calculation)

def RandomExcessAndEquipartitionCalculation
    (framework : BrownianFramework T) : Prop :=
  framework.KineticImpulseSetup →
    framework.finiteCollisionExcessScalesAsSquareRoot
        framework.molecularCollision framework.observationInterval
          framework.kineticRegime ∧
      ¬framework.collisionImpulsesCancelExactly
        framework.molecularCollision framework.observationInterval
          framework.kineticRegime ∧
      framework.randomExcessProducesMacroscopicVelocityChange
        framework.molecularCollision framework.selectedParticle
          framework.observationInterval framework.kineticRegime ∧
      framework.equipartitionSetsStationaryEnergy
        framework.selectedParticle framework.selectedMedium
          framework.stationaryKineticEnergy framework.kineticRegime ∧
      framework.stationaryEnergyBoundsVelocityGrowth
        framework.stationaryKineticEnergy framework.microscopicVelocity
          framework.kineticRegime ∧
      framework.microscopicDirectionChangesRapidly
        framework.selectedParticle framework.microscopicVelocity
          framework.kineticRegime ∧
      framework.microscopeTracksAveragedPosition
        framework.selectedObservation framework.selectedParticle
          framework.observationInterval framework.kineticRegime ∧
      framework.visibleMotionIsProjectionOfSpatialMotion
        framework.selectedObservation framework.zigzagPath
          framework.kineticRegime ∧
      ¬framework.visibleVelocityEqualsMicroscopicVelocity
        framework.visibleVelocity framework.microscopicVelocity
          framework.kineticRegime

theorem finite_collision_imbalance_and_equipartition_explain_visible_motion
    (framework : BrownianFramework T)
    (setup : framework.KineticImpulseSetup)
    (calculation : framework.RandomExcessAndEquipartitionCalculation) :
    framework.finiteCollisionExcessScalesAsSquareRoot
        framework.molecularCollision framework.observationInterval
          framework.kineticRegime ∧
      ¬framework.collisionImpulsesCancelExactly
        framework.molecularCollision framework.observationInterval
          framework.kineticRegime ∧
      framework.randomExcessProducesMacroscopicVelocityChange
        framework.molecularCollision framework.selectedParticle
          framework.observationInterval framework.kineticRegime ∧
      framework.equipartitionSetsStationaryEnergy
        framework.selectedParticle framework.selectedMedium
          framework.stationaryKineticEnergy framework.kineticRegime ∧
      framework.stationaryEnergyBoundsVelocityGrowth
        framework.stationaryKineticEnergy framework.microscopicVelocity
          framework.kineticRegime ∧
      framework.microscopicDirectionChangesRapidly
        framework.selectedParticle framework.microscopicVelocity
          framework.kineticRegime ∧
      framework.microscopeTracksAveragedPosition
        framework.selectedObservation framework.selectedParticle
          framework.observationInterval framework.kineticRegime ∧
      framework.visibleMotionIsProjectionOfSpatialMotion
        framework.selectedObservation framework.zigzagPath
          framework.kineticRegime ∧
      ¬framework.visibleVelocityEqualsMicroscopicVelocity
        framework.visibleVelocity framework.microscopicVelocity
          framework.kineticRegime :=
  calculation setup

/-!
Raw small-particle geometric and persistence conditions. Equipartition is
excluded because the source-ordered route obtains it from the earlier kinetic
impulse calculation.
-/
def SmallParticleConditions (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.smallParticleRegime ∧
    framework.particleSmallRelativeToMeanFreePath
      framework.selectedParticle framework.selectedMedium
        framework.smallParticleRegime ∧
    framework.neighboringMediumResponseNegligible
      framework.selectedParticle framework.selectedMedium
        framework.smallParticleRegime ∧
    framework.successiveCollisionsIndependent
      framework.molecularCollision framework.smallParticleRegime ∧
    framework.collisionPlaneIsotropic
      framework.molecularCollision framework.smallParticleRegime ∧
    framework.typicalSpeedTreatedAsConstant
      framework.microscopicVelocity framework.smallParticleRegime ∧
    framework.directionPersistentAcrossOneCollision
      framework.zigzagPath framework.molecularCollision
        framework.smallParticleRegime ∧
    framework.equalSegmentApproximation
      framework.zigzagPath framework.smallParticleRegime

def SmallParticleSetup (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.smallParticleRegime ∧
    framework.equipartitionSetsStationaryEnergy
      framework.selectedParticle framework.selectedMedium
        framework.stationaryKineticEnergy framework.kineticRegime ∧
    framework.particleSmallRelativeToMeanFreePath
      framework.selectedParticle framework.selectedMedium
        framework.smallParticleRegime ∧
    framework.neighboringMediumResponseNegligible
      framework.selectedParticle framework.selectedMedium
        framework.smallParticleRegime ∧
    framework.successiveCollisionsIndependent
      framework.molecularCollision framework.smallParticleRegime ∧
    framework.collisionPlaneIsotropic
      framework.molecularCollision framework.smallParticleRegime ∧
    framework.typicalSpeedTreatedAsConstant
      framework.microscopicVelocity framework.smallParticleRegime ∧
    framework.directionPersistentAcrossOneCollision
      framework.zigzagPath framework.molecularCollision
        framework.smallParticleRegime ∧
    framework.equalSegmentApproximation
      framework.zigzagPath framework.smallParticleRegime

def SharedSmallStepControl (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.smallParticleRegime ∧
    framework.equipartitionSetsStationaryEnergy
      framework.selectedParticle framework.selectedMedium
        framework.stationaryKineticEnergy framework.kineticRegime ∧
    framework.particleSmallRelativeToMeanFreePath
      framework.selectedParticle framework.selectedMedium
        framework.smallParticleRegime ∧
    framework.neighboringMediumResponseNegligible
      framework.selectedParticle framework.selectedMedium
        framework.smallParticleRegime ∧
    framework.typicalSpeedTreatedAsConstant
      framework.microscopicVelocity framework.smallParticleRegime ∧
    framework.directionPersistentAcrossOneCollision
      framework.zigzagPath framework.molecularCollision
        framework.smallParticleRegime ∧
    framework.equalSegmentApproximation
      framework.zigzagPath framework.smallParticleRegime

/--
Original pp. 767-769 persistent-flight spine. The displayed large-`n delta`
limit, equations (12)-(15), and the one-second substitution are retained as
scalar values inside Smoluchowski's controlled equal-segment model. They are
not promoted to exact microscopic dynamics.
-/
def OriginalPersistentFlightFormulaPackageAt
    (framework : BrownianFramework T) : Prop :=
  let particleMass := framework.particleMassValue
  let molecularMass := framework.molecularMassValue
  let molecularSpeed := framework.molecularSpeedValue
  let particleSpeed := framework.particleSpeedValue
  let collisionRate := framework.collisionRateValue
  let segmentLength := framework.persistentSegmentLengthValue
  let angle := framework.directionDeflectionAngleValue
  let delta := framework.directionDeflectionDeltaValue
  let exactCosineLoss := framework.directionDeflectionExactCosineLossValue
  let approximationTolerance :=
    framework.directionDeflectionApproximationToleranceValue
  let segmentCount := framework.persistentSegmentCountValue
  let displacement :=
    framework.rmsDisplacementValueAt framework.rmsDisplacement
  0 < particleMass ∧
    0 < molecularMass ∧
      0 < molecularSpeed ∧
        0 < particleSpeed ∧
          0 < collisionRate ∧
            0 < segmentLength ∧
              0 < angle ∧
                0 < delta ∧
                  0 < exactCosineLoss ∧
                    0 ≤ approximationTolerance ∧
                      approximationTolerance < delta ∧
                        0 < segmentCount ∧
                          framework.observationDurationValue = 1 ∧
                            segmentCount =
                              collisionRate * framework.observationDurationValue ∧
                              1 < segmentCount * delta ∧
                                Real.cos angle = 1 - exactCosineLoss ∧
                                  delta = angle ^ 2 / 2 ∧
                                    abs (exactCosineLoss - delta) ≤
                                      approximationTolerance ∧
                                      delta =
                                        9 / 32 *
                                          (molecularMass * molecularSpeed /
                                            (particleMass * particleSpeed)) ^ 2 ∧
                                        delta =
                                          9 / 32 *
                                            (molecularMass / particleMass) ∧
                                          displacement =
                                            segmentLength *
                                              Real.sqrt (2 * segmentCount / delta) ∧
                                            displacement =
                                              8 * segmentLength / 3 *
                                                Real.sqrt
                                                  (particleMass * segmentCount /
                                                    molecularMass) ∧
                                              segmentLength =
                                                particleSpeed / collisionRate ∧
                                                segmentLength =
                                                  molecularSpeed / collisionRate *
                                                    Real.sqrt
                                                      (molecularMass /
                                                        particleMass) ∧
                                                  displacement =
                                                    8 / 3 * molecularSpeed /
                                                      Real.sqrt collisionRate

/-- The nonzero small-angle cosine loss is strictly smaller than its
quadratic approximation; the paper controls rather than erases this error. -/
def ControlledSmallAngleTruncationGapAt
    (framework : BrownianFramework T) : Prop :=
  0 < framework.directionDeflectionExactCosineLossValue ∧
    framework.directionDeflectionExactCosineLossValue <
      framework.directionDeflectionDeltaValue ∧
      abs
          (framework.directionDeflectionExactCosineLossValue -
            framework.directionDeflectionDeltaValue) ≤
        framework.directionDeflectionApproximationToleranceValue ∧
        framework.directionDeflectionApproximationToleranceValue <
          framework.directionDeflectionDeltaValue

/-- A nonzero deflection cannot identify the exact cosine loss with the
quadratic loss used in Smoluchowski's controlled equation-(13) model. -/
theorem original_persistent_flight_derives_strict_small_angle_truncation_gap
    (framework : BrownianFramework T)
    (formulas : framework.OriginalPersistentFlightFormulaPackageAt) :
    framework.ControlledSmallAngleTruncationGapAt := by
  unfold OriginalPersistentFlightFormulaPackageAt at formulas
  dsimp at formulas
  rcases formulas with
    ⟨_, _, _, _, _, _, anglePositive, _deltaPositive, lossPositive,
      _toleranceNonnegative, toleranceSmall, _segmentCountPositive,
      _oneSecond, _segmentCount, _manyCollisions, cosineLoss,
      quadraticLoss, approximationError, _⟩
  have strictCosine :=
    Real.one_sub_sq_div_two_lt_cos (ne_of_gt anglePositive)
  rw [cosineLoss, ← quadraticLoss] at strictCosine
  exact ⟨lossPositive, by linarith, approximationError, toleranceSmall⟩

/-- A source-valued instance of the foundational approximation paradigm:
both descriptions address the same selected collision-angle observable in
Smoluchowski's actual small-particle regime. -/
def toSmallAngleApproximationContext
    (framework : BrownianFramework T) :
    ApproximationContext SmallAngleApproximationDescription T.Regime
      SmallAngleObservable Real Real where
  predictions :=
    { observableIn := fun observable regime =>
        observable = .cosineLoss ∧
          regime = framework.smallParticleRegime
      predicts := fun description observable value =>
        observable = .cosineLoss ∧
          match description with
          | .exactCosineGeometry =>
              value = framework.directionDeflectionExactCosineLossValue
          | .quadraticDeflectionModel =>
              value = framework.directionDeflectionDeltaValue }
  validity :=
    { validAt := fun _description regime =>
        regime = framework.smallParticleRegime ∧
          framework.validAt framework.kineticDescription regime }
  agreesWithin := fun tolerance approximateValue exactValue =>
    abs (approximateValue - exactValue) ≤ tolerance

/-- The quadratic model is controlled at its actual source-valued tolerance,
not at exact-equality accuracy and not in an unselected regime or sector. -/
noncomputable def ControlledPersistentDeflectionApproximationAt
    (framework : BrownianFramework T) : Prop :=
  framework.toSmallAngleApproximationContext.ControlledApproximation
    .quadraticDeflectionModel .exactCosineGeometry
      framework.smallParticleRegime
        (fun observable => observable = .cosineLoss)
          framework.directionDeflectionApproximationToleranceValue

/-- Physical regime validity, a real selected target prediction, and the
bounded cosine-truncation error instantiate the shared approximation logic. -/
theorem small_angle_gap_realizes_foundational_controlled_approximation
    (framework : BrownianFramework T)
    (setup : framework.SmallParticleSetup)
    (gap : framework.ControlledSmallAngleTruncationGapAt) :
    framework.toSmallAngleApproximationContext.ControlledApproximation
      .quadraticDeflectionModel .exactCosineGeometry
        framework.smallParticleRegime
          (fun observable => observable = .cosineLoss)
            framework.directionDeflectionApproximationToleranceValue := by
  have valid :
      framework.validAt framework.kineticDescription
        framework.smallParticleRegime := setup.1
  refine ⟨⟨rfl, valid⟩, ⟨rfl, valid⟩, ?_, ?_⟩
  · exact
      ⟨.cosineLoss, framework.directionDeflectionExactCosineLossValue,
        rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  intro observable selected observableIn exactValue exactPrediction
  rcases selected with rfl
  rcases exactPrediction with ⟨_selected, rfl⟩
  refine ⟨framework.directionDeflectionDeltaValue,
    ⟨rfl, rfl⟩, ?_⟩
  simpa [abs_sub_comm] using gap.2.2.1

/-- A nonzero source deflection is controlled at its bounded physical error
while exact, zero-tolerance agreement is provably false. -/
theorem controlled_small_angle_approximation_does_not_imply_exact_prediction
    (framework : BrownianFramework T)
    (setup : framework.SmallParticleSetup)
    (gap : framework.ControlledSmallAngleTruncationGapAt) :
    framework.ControlledPersistentDeflectionApproximationAt ∧
      ¬framework.toSmallAngleApproximationContext.ControlledApproximation
        .quadraticDeflectionModel .exactCosineGeometry
          framework.smallParticleRegime
            (fun observable => observable = .cosineLoss) 0 := by
  refine
    ⟨framework.small_angle_gap_realizes_foundational_controlled_approximation
      setup gap, ?_⟩
  intro exactApproximation
  obtain ⟨quadraticValue, quadraticPrediction, exactAgreement⟩ :=
    exactApproximation.2.2.2 .cosineLoss rfl ⟨rfl, rfl⟩
      framework.directionDeflectionExactCosineLossValue ⟨rfl, rfl⟩
  rcases quadraticPrediction with ⟨_selected, rfl⟩
  have disagreement :
      0 < abs
        (framework.directionDeflectionDeltaValue -
          framework.directionDeflectionExactCosineLossValue) := by
    exact abs_pos.mpr (ne_of_gt (sub_pos.mpr gap.2.1))
  exact (not_le_of_gt disagreement) exactAgreement

def FiniteFlightAngularInputAt (framework : BrownianFramework T) : Prop :=
  0 < Real.cos framework.directionDeflectionAngleValue /\
    Real.cos framework.directionDeflectionAngleValue < 1 /\
      PersistentFlight.AngularProjectionCalculationAt framework.persistentSegmentLengthValue
        framework.directionDeflectionAngleValue

/-- The finite model has n+1 equal segments for n collisions. Its actual raw
moment is not the scalar large-count/small-angle estimate in equations (12)-(15). -/
def ActualFiniteFlightResultAt (framework : BrownianFramework T) : Prop :=
  ∀ collisions : Nat,
    let observation := StochasticDisplacement.observationAt
      (PersistentFlight.process framework.persistentSegmentLengthValue framework.directionDeflectionAngleValue)
      (collisions + 1)
    observation.NonvacuousSpreadingAt /\
      observation.meanSquare = framework.persistentSegmentLengthValue ^ 2 *
        PersistentFlight.finitePathFactor (Real.cos framework.directionDeflectionAngleValue) collisions /\
      observation.rms = Real.sqrt (framework.persistentSegmentLengthValue ^ 2 *
        PersistentFlight.finitePathFactor (Real.cos framework.directionDeflectionAngleValue) collisions)

theorem actual_finite_flight_follows_from_original_angular_input
    (framework : BrownianFramework T) (formulas : framework.OriginalPersistentFlightFormulaPackageAt)
    (angularInput : framework.FiniteFlightAngularInputAt) : framework.ActualFiniteFlightResultAt := by
  have lengthPositive : 0 < framework.persistentSegmentLengthValue := formulas.2.2.2.2.2.1
  intro collisions
  have moment := PersistentFlight.angular_average_derives_actual_finite_path_mean_square
    framework.persistentSegmentLengthValue framework.directionDeflectionAngleValue
    (ne_of_lt angularInput.2.1) angularInput.2.2 collisions
  refine ⟨PersistentFlight.actual_finite_flight_realizes_nonvacuous_displacement _ _
    lengthPositive angularInput.1.le angularInput.2.1 angularInput.2.2 collisions, moment, ?_⟩
  change Real.sqrt (StochasticDisplacement.meanSquareDisplacement _ _) = _
  rw [moment]

def PersistentPathCalculation (framework : BrownianFramework T) : Prop :=
  framework.SmallParticleSetup →
    framework.angularAveragingCalculationSupplied
        framework.zigzagPath framework.molecularCollision
          framework.smallParticleRegime ∧
      framework.manyCollisionLimitApplicable
        framework.zigzagPath framework.smallParticleRegime ∧
      framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.smallParticleRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.smallParticleRegime ∧
      framework.displacementIndependentOfParticleMass
        framework.rmsDisplacement framework.selectedParticle
          framework.smallParticleRegime ∧
      ¬framework.persistentPathFormulaExactMicroscopicDynamics
        framework.zigzagPath framework.smallParticleRegime ∧
      framework.OriginalPersistentFlightFormulaPackageAt ∧
        framework.FiniteFlightAngularInputAt

theorem persistent_direction_model_gives_large_step_square_root_spread
    (framework : BrownianFramework T)
    (setup : framework.SmallParticleSetup)
    (calculation : framework.PersistentPathCalculation) :
    framework.angularAveragingCalculationSupplied
        framework.zigzagPath framework.molecularCollision
          framework.smallParticleRegime ∧
      framework.manyCollisionLimitApplicable
        framework.zigzagPath framework.smallParticleRegime ∧
      framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.smallParticleRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.smallParticleRegime ∧
      framework.displacementIndependentOfParticleMass
        framework.rmsDisplacement framework.selectedParticle
          framework.smallParticleRegime ∧
      ¬framework.persistentPathFormulaExactMicroscopicDynamics
        framework.zigzagPath framework.smallParticleRegime ∧
      framework.OriginalPersistentFlightFormulaPackageAt ∧
        framework.ActualFiniteFlightResultAt := by
  rcases calculation setup with
    ⟨angular, manyCollisions, linear, root, massIndependent, approximate, formulas, angularInput⟩
  exact ⟨angular, manyCollisions, linear, root, massIndependent, approximate, formulas,
    framework.actual_finite_flight_follows_from_original_angular_input formulas angularInput⟩

/--
The controlled small-particle result retains Smoluchowski's original
equations (12)-(15), not merely a named square-root-spread predicate.
-/
theorem persistent_path_calculation_retains_original_formulas
    (framework : BrownianFramework T)
    (setup : framework.SmallParticleSetup)
    (calculation : framework.PersistentPathCalculation) :
    framework.OriginalPersistentFlightFormulaPackageAt :=
  (calculation setup).2.2.2.2.2.2.1

/-!
Raw large-particle hydrodynamic conditions. As in the small-particle branch,
equipartition is supplied by the earlier kinetic-impulse route.
-/
def LargeParticleConditions (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.largeParticleRegime ∧
    framework.particleLargeRelativeToMeanFreePath
      framework.selectedParticle framework.selectedMedium
        framework.largeParticleRegime ∧
    framework.neighboringMediumPartlyFollowsParticle
      framework.selectedParticle framework.selectedMedium
        framework.largeParticleRegime

def LargeParticleSetup (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.largeParticleRegime ∧
    framework.particleLargeRelativeToMeanFreePath
      framework.selectedParticle framework.selectedMedium
        framework.largeParticleRegime ∧
    framework.neighboringMediumPartlyFollowsParticle
      framework.selectedParticle framework.selectedMedium
        framework.largeParticleRegime ∧
    framework.equipartitionSetsStationaryEnergy
      framework.selectedParticle framework.selectedMedium
        framework.stationaryKineticEnergy framework.kineticRegime

/--
Original pp. 770-772 relaxation/Stokes spine. Equations (16)-(18) retain the
exponential relaxation and effective random-flight replacement; equations
(23)-(25) retain Smoluchowski's improved prefactor and Stokes substitution.
The equalities are equations of the declared approximate large-particle
model, not claims of unqualified liquid exactness.
-/
def OriginalRelaxationStokesFormulaPackageAt
    (framework : BrownianFramework T) : Prop :=
  let particleMass := framework.particleMassValue
  let molecularMass := framework.molecularMassValue
  let molecularSpeed := framework.molecularSpeedValue
  let particleSpeed := framework.particleSpeedValue
  let relaxationTime := framework.relaxationTimeValue
  let resistance := framework.resistanceValueAt framework.stokesResistance
  let viscosity := framework.fluidViscosityValue
  let radius := framework.particleRadiusValue
  let preliminaryDisplacement :=
    framework.preliminaryRelaxationDisplacementValue
  let correctedDisplacement :=
    framework.rmsDisplacementValueAt framework.rmsDisplacement
  0 < particleMass ∧
    0 < molecularMass ∧
      0 < molecularSpeed ∧
        0 < particleSpeed ∧
          0 < relaxationTime ∧
            0 < resistance ∧
              0 < viscosity ∧
                0 < radius ∧
                  framework.observationDurationValue = 1 ∧
                    (∀ time,
                      framework.relaxationVelocityValueAt time =
                        particleSpeed *
                          Real.exp (-(time / relaxationTime))) ∧
                      relaxationTime = particleMass / resistance ∧
                        framework.effectiveFreePathValue =
                          particleSpeed * relaxationTime ∧
                          preliminaryDisplacement =
                            particleSpeed *
                              Real.sqrt (2 * relaxationTime) ∧
                            preliminaryDisplacement =
                              particleSpeed *
                                Real.sqrt
                                  (2 * particleMass / resistance) ∧
                              preliminaryDisplacement =
                                molecularSpeed *
                                  Real.sqrt
                                    (2 * molecularMass / resistance) ∧
                                correctedDisplacement =
                                  8 * Real.sqrt 2 /
                                      (3 * Real.sqrt 3) *
                                    molecularSpeed *
                                      Real.sqrt
                                        (molecularMass / resistance) ∧
                                  resistance =
                                    6 * Real.pi * viscosity * radius ∧
                                    correctedDisplacement =
                                      8 / (9 * Real.sqrt Real.pi) *
                                        molecularSpeed *
                                          Real.sqrt molecularMass /
                                            Real.sqrt (viscosity * radius)

/-- Equation (23) improves, rather than repeats, the preliminary equation-(18)
random-flight prediction by its actual source-specific numerical factor. -/
noncomputable def CorrectedRelaxationApproximationAt
    (framework : BrownianFramework T) : Prop :=
  0 < framework.preliminaryRelaxationDisplacementValue ∧
    framework.rmsDisplacementValueAt framework.rmsDisplacement =
      (8 / (3 * Real.sqrt 3)) *
        framework.preliminaryRelaxationDisplacementValue ∧
      framework.preliminaryRelaxationDisplacementValue <
        framework.rmsDisplacementValueAt framework.rmsDisplacement

/-- Keeping preliminary and corrected displacements distinct makes the
printed equations compatible and derives their strict correction factor. -/
theorem original_relaxation_formulas_derive_distinct_corrected_prediction
    (framework : BrownianFramework T)
    (formulas : framework.OriginalRelaxationStokesFormulaPackageAt) :
    framework.CorrectedRelaxationApproximationAt := by
  unfold OriginalRelaxationStokesFormulaPackageAt at formulas
  dsimp at formulas
  rcases formulas with
    ⟨_particleMassPositive, molecularMassPositive, molecularSpeedPositive,
      _particleSpeedPositive, _relaxationPositive, resistancePositive,
      _viscosityPositive, _radiusPositive, _oneSecond, _velocity,
      _relaxationTime, _freePath, _particleRelaxation,
      _particleResistance, preliminaryFormula, correctedFormula, _⟩
  have molecularRatioPositive :
      0 < framework.molecularMassValue /
        framework.resistanceValueAt framework.stokesResistance := by
    positivity
  have molecularRootPositive :
      0 < Real.sqrt
        (framework.molecularMassValue /
          framework.resistanceValueAt framework.stokesResistance) := by
    positivity
  have sqrtThreePositive : 0 < Real.sqrt (3 : Real) := by positivity
  have splitRoot :
      Real.sqrt
          (2 * framework.molecularMassValue /
            framework.resistanceValueAt framework.stokesResistance) =
        Real.sqrt 2 *
          Real.sqrt
            (framework.molecularMassValue /
              framework.resistanceValueAt framework.stokesResistance) := by
    calc
      Real.sqrt
          (2 * framework.molecularMassValue /
            framework.resistanceValueAt framework.stokesResistance) =
          Real.sqrt
            (2 *
              (framework.molecularMassValue /
                framework.resistanceValueAt framework.stokesResistance)) := by
            congr 1
            ring
      _ = _ := Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2) _
  have preliminaryPositive :
      0 < framework.preliminaryRelaxationDisplacementValue := by
    rw [preliminaryFormula]
    positivity
  have correctionIdentity :
      framework.rmsDisplacementValueAt framework.rmsDisplacement =
        (8 / (3 * Real.sqrt 3)) *
          framework.preliminaryRelaxationDisplacementValue := by
    rw [correctedFormula, preliminaryFormula, splitRoot]
    ring
  have threeRootThreeLessThanEight :
      3 * Real.sqrt (3 : Real) < 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3)]
  have correctionGreaterThanOne :
      1 < (8 : Real) / (3 * Real.sqrt 3) := by
    apply (lt_div_iff₀ (by positivity : 0 < 3 * Real.sqrt (3 : Real))).2
    simpa using threeRootThreeLessThanEight
  refine ⟨preliminaryPositive, correctionIdentity, ?_⟩
  rw [correctionIdentity]
  nlinarith [mul_pos (sub_pos.mpr correctionGreaterThanOne)
    preliminaryPositive]

def RelaxationDragCalculation (framework : BrownianFramework T) : Prop :=
  framework.LargeParticleSetup →
    framework.relaxationLawCalculated
        framework.selectedParticle framework.stokesResistance
          framework.relaxationTime framework.largeParticleRegime ∧
      framework.relaxationTimeDefinesEffectiveStraightSegment
        framework.relaxationTime framework.zigzagPath
          framework.largeParticleRegime ∧
      framework.randomFlightReplacementApplicable
        framework.zigzagPath framework.largeParticleRegime ∧
      framework.stokesResistanceApplicable
        framework.selectedParticle framework.selectedMedium
          framework.stokesResistance framework.largeParticleRegime ∧
      framework.largeParticleSpreadCalculated
        framework.rmsDisplacement framework.stokesResistance
          framework.observationInterval framework.largeParticleRegime ∧
      framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.largeParticleRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.largeParticleRegime ∧
      framework.nearAgreementWithEinsteinCoefficient
        framework.rmsDisplacement framework.largeParticleRegime ∧
      framework.numericalFactorDiffersFromEinstein
        framework.rmsDisplacement framework.largeParticleRegime ∧
      ¬framework.exactCoefficientAgreementWithEinstein
        framework.rmsDisplacement framework.largeParticleRegime ∧
      framework.OriginalRelaxationStokesFormulaPackageAt

theorem relaxation_and_stokes_drag_give_approximate_large_particle_spread
    (framework : BrownianFramework T)
    (setup : framework.LargeParticleSetup)
    (calculation : framework.RelaxationDragCalculation) :
    framework.relaxationLawCalculated
        framework.selectedParticle framework.stokesResistance
          framework.relaxationTime framework.largeParticleRegime ∧
      framework.relaxationTimeDefinesEffectiveStraightSegment
        framework.relaxationTime framework.zigzagPath
          framework.largeParticleRegime ∧
      framework.randomFlightReplacementApplicable
        framework.zigzagPath framework.largeParticleRegime ∧
      framework.stokesResistanceApplicable
        framework.selectedParticle framework.selectedMedium
          framework.stokesResistance framework.largeParticleRegime ∧
      framework.largeParticleSpreadCalculated
        framework.rmsDisplacement framework.stokesResistance
          framework.observationInterval framework.largeParticleRegime ∧
      framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.largeParticleRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.largeParticleRegime ∧
      framework.nearAgreementWithEinsteinCoefficient
        framework.rmsDisplacement framework.largeParticleRegime ∧
      framework.numericalFactorDiffersFromEinstein
        framework.rmsDisplacement framework.largeParticleRegime ∧
      ¬framework.exactCoefficientAgreementWithEinstein
        framework.rmsDisplacement framework.largeParticleRegime ∧
      framework.OriginalRelaxationStokesFormulaPackageAt :=
  calculation setup

/--
The controlled large-particle result retains Smoluchowski's original
equations (16)-(18) and (23)-(25), not merely a named Stokes-spread result.
-/
theorem relaxation_stokes_calculation_retains_original_formulas
    (framework : BrownianFramework T)
    (setup : framework.LargeParticleSetup)
    (calculation : framework.RelaxationDragCalculation) :
    framework.OriginalRelaxationStokesFormulaPackageAt :=
  (calculation setup).2.2.2.2.2.2.2.2.2.2

/--
The retained relaxation equation still has Smoluchowski's intended initial
condition: at zero elapsed time the longitudinal velocity equals `C`.
-/
theorem original_relaxation_formula_starts_at_particle_speed
    (framework : BrownianFramework T)
    (formulas : framework.OriginalRelaxationStokesFormulaPackageAt) :
    framework.relaxationVelocityValueAt 0 =
      framework.particleSpeedValue := by
  unfold OriginalRelaxationStokesFormulaPackageAt at formulas
  dsimp at formulas
  rcases formulas with
    ⟨_, _, _, _, _, _, _, _, _, relaxationFormula, _⟩
  simpa using relaxationFormula 0

def SpreadRegimeBridge (framework : BrownianFramework T) : Prop :=
  ((framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.smallParticleRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.smallParticleRegime) ∨
    (framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.largeParticleRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.largeParticleRegime)) →
    framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.diffusionRegime ∧
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.diffusionRegime

/-!
Local inputs for the gas-kinetic diffusion inference. The stochastic spread
in the diffusion regime is inherited separately from the persistent-path
route through the spread-regime bridge.
-/
def DiffusionConditions (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.diffusionRegime ∧
    framework.gasMoleculeAnalogyApplicable
      framework.selectedParticle framework.selectedMedium
        framework.diffusionRegime

def DiffusionSetup (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.diffusionRegime ∧
    framework.meanSquareDisplacementLinear
      framework.zigzagPath framework.observationInterval
        framework.diffusionRegime ∧
    framework.rmsDisplacementSquareRootLaw
      framework.rmsDisplacement framework.observationInterval
        framework.diffusionRegime ∧
    framework.gasMoleculeAnalogyApplicable
      framework.selectedParticle framework.selectedMedium
        framework.diffusionRegime

def DiffusionCalculation (framework : BrownianFramework T) : Prop :=
  framework.DiffusionSetup →
    framework.stochasticSpreadImpliesDiffusiveTransport
        framework.rmsDisplacement framework.selectedSystem
          framework.diffusionRegime ∧
      framework.diffusionCoefficientCalculated
        framework.selectedDiffusionCoefficient framework.rmsDisplacement
          framework.diffusionRegime ∧
      framework.suspendedParticlesDiffuseThroughMedium
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.diffusionRegime ∧
      framework.observedEmulsionDiffusionSupportsPrediction
        framework.selectedObservation framework.selectedSystem
          framework.diffusionRegime ∧
      framework.osmoticConsequencesExpected
        framework.selectedSystem framework.diffusionRegime

theorem gas_kinetic_analogy_turns_stochastic_spread_into_diffusion
    (framework : BrownianFramework T)
    (setup : framework.DiffusionSetup)
    (calculation : framework.DiffusionCalculation) :
    framework.stochasticSpreadImpliesDiffusiveTransport
        framework.rmsDisplacement framework.selectedSystem
          framework.diffusionRegime ∧
      framework.diffusionCoefficientCalculated
        framework.selectedDiffusionCoefficient framework.rmsDisplacement
          framework.diffusionRegime ∧
      framework.suspendedParticlesDiffuseThroughMedium
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.diffusionRegime ∧
      framework.observedEmulsionDiffusionSupportsPrediction
        framework.selectedObservation framework.selectedSystem
          framework.diffusionRegime ∧
      framework.osmoticConsequencesExpected
        framework.selectedSystem framework.diffusionRegime :=
  calculation setup

def DiffusionToSuspensionBridge (framework : BrownianFramework T) : Prop :=
  framework.suspendedParticlesDiffuseThroughMedium
      framework.selectedSystem framework.selectedDiffusionCoefficient
        framework.diffusionRegime →
    framework.suspendedParticlesDiffuseThroughMedium
      framework.selectedSystem framework.selectedDiffusionCoefficient
        framework.suspensionRegime

/-!
Local inputs for the gravitational suspension problem. Diffusion in the
suspension regime is inherited separately from the preceding diffusion route.
-/
def SuspensionConditions (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.suspensionRegime ∧
    framework.gravityActsOnSuspendedParticles
      framework.selectedSystem framework.suspensionRegime

def SuspensionSetup (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.kineticDescription framework.suspensionRegime ∧
    framework.suspendedParticlesDiffuseThroughMedium
      framework.selectedSystem framework.selectedDiffusionCoefficient
        framework.suspensionRegime ∧
    framework.gravityActsOnSuspendedParticles
      framework.selectedSystem framework.suspensionRegime

def SuspensionCalculation (framework : BrownianFramework T) : Prop :=
  framework.SuspensionSetup →
    framework.stationaryGravitationalProfileCalculated
        framework.gravitationalProfile
          framework.selectedDiffusionCoefficient
            framework.suspensionRegime ∧
      ¬framework.realStabilitySignificantForVisibleParticles
        framework.gravitationalProfile framework.suspensionRegime ∧
      framework.viscousSettlingCanBeObservationallyHidden
        framework.selectedParticle framework.selectedMedium
          framework.suspensionRegime ∧
      framework.apparentStabilityExplainedBySlowSettling
        framework.selectedSystem framework.suspensionRegime ∧
      ¬framework.aggregationMechanismResolved
        framework.selectedSystem framework.suspensionRegime ∧
      ¬framework.stabilityMechanismsExhaustAllObservations
        framework.selectedSystem framework.suspensionRegime

theorem diffusion_and_gravity_distinguish_real_and_apparent_stability
    (framework : BrownianFramework T)
    (setup : framework.SuspensionSetup)
    (calculation : framework.SuspensionCalculation) :
    framework.stationaryGravitationalProfileCalculated
        framework.gravitationalProfile
          framework.selectedDiffusionCoefficient
            framework.suspensionRegime ∧
      ¬framework.realStabilitySignificantForVisibleParticles
        framework.gravitationalProfile framework.suspensionRegime ∧
      framework.viscousSettlingCanBeObservationallyHidden
        framework.selectedParticle framework.selectedMedium
          framework.suspensionRegime ∧
      framework.apparentStabilityExplainedBySlowSettling
        framework.selectedSystem framework.suspensionRegime ∧
      ¬framework.aggregationMechanismResolved
        framework.selectedSystem framework.suspensionRegime ∧
      ¬framework.stabilityMechanismsExhaustAllObservations
        framework.selectedSystem framework.suspensionRegime :=
  calculation setup

def ScopeAssessment (framework : BrownianFramework T) : Prop :=
  ¬framework.directExperimentalVerificationCompleted
      framework.selectedObservation ∧
    framework.agreementStronglySupportsKineticInterpretation
      framework.selectedObservation framework.kineticDescription
        framework.experimentalRegime ∧
    ¬framework.approximationValidForLiquidsWithoutQualification
      framework.largeParticleRegime ∧
    ¬framework.exactCoefficientAgreementWithEinstein
      framework.rmsDisplacement framework.largeParticleRegime ∧
    ¬framework.aggregationMechanismResolved
      framework.selectedSystem framework.suspensionRegime

theorem paper_scope_retains_verification_and_approximation_limits
    (framework : BrownianFramework T)
    (scope : framework.ScopeAssessment) :
    ¬framework.directExperimentalVerificationCompleted
        framework.selectedObservation ∧
      framework.agreementStronglySupportsKineticInterpretation
        framework.selectedObservation framework.kineticDescription
          framework.experimentalRegime ∧
      ¬framework.approximationValidForLiquidsWithoutQualification
        framework.largeParticleRegime ∧
      ¬framework.exactCoefficientAgreementWithEinstein
        framework.rmsDisplacement framework.largeParticleRegime ∧
      ¬framework.aggregationMechanismResolved
        framework.selectedSystem framework.suspensionRegime :=
  scope

def toRandomDisplacementDiffusionContext
    (framework : BrownianFramework T) :
    RandomDisplacementDiffusionContext
      T.Description T.System T.Path T.Time T.Regime where
  selectedDescription := framework.kineticDescription
  selectedSystem := framework.selectedSystem
  selectedStepModel := framework.zigzagPath
  selectedTime := framework.observationInterval
  selectedRegime := framework.diffusionRegime
  validity := framework.validityContext
  coarseStepDescriptionControlled :=
    fun _ _ _ _ _ => framework.SharedSmallStepControl
  directionalBiasControlled :=
    fun _ _ _ =>
      framework.collisionPlaneIsotropic
        framework.molecularCollision framework.smallParticleRegime
  interStepDependenceControlled :=
    fun _ _ _ _ =>
      framework.successiveCollisionsIndependent
          framework.molecularCollision framework.smallParticleRegime ∧
        framework.directionPersistentAcrossOneCollision
          framework.zigzagPath framework.molecularCollision
            framework.smallParticleRegime
  meanSquareDisplacementLinear :=
    fun _ _ _ _ =>
      framework.meanSquareDisplacementLinear
        framework.zigzagPath framework.observationInterval
          framework.diffusionRegime
  rmsDisplacementSquareRoot :=
    fun _ _ _ _ =>
      framework.rmsDisplacementSquareRootLaw
        framework.rmsDisplacement framework.observationInterval
          framework.diffusionRegime
  diffusiveTransport :=
    fun _ _ _ =>
      framework.suspendedParticlesDiffuseThroughMedium
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.diffusionRegime

def randomDisplacementModel
    (framework : BrownianFramework T) :
    RandomDisplacementModel T.Description T.System T.Path T.Time T.Regime :=
  framework.toRandomDisplacementDiffusionContext.selectedModel

theorem random_displacement_model_retains_paper_selected_data
    (framework : BrownianFramework T) :
    framework.toRandomDisplacementDiffusionContext
      |>.SelectedRandomDisplacementDataAt
        framework.randomDisplacementModel :=
  rfl

def toRandomDisplacementInterpretation
    (framework : BrownianFramework T) :
    RandomDisplacementInterpretation
      SmoluchowskiBrownianTheory SmoluchowskiBrownianWorld
        T.Description T.System T.Path T.Time T.Regime where
  theoryUsesRandomDisplacementModel := fun theory model =>
    theory = .kineticCollisionTheory ∧
      model = framework.randomDisplacementModel
  randomDisplacementModelRepresentsWorld := fun model world =>
    world = .selectedSuspensionProcess ∧
      model = framework.randomDisplacementModel
  theoryClaim := fun theory model claim =>
    theory = .kineticCollisionTheory ∧
      (framework.toRandomDisplacementDiffusionContext
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedSuspensionProcess ∧
      (framework.toRandomDisplacementDiffusionContext
        |>.ClaimHoldsAt model claim)

theorem small_particle_setup_realizes_shared_random_displacement_setup
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime) :
    framework.toRandomDisplacementDiffusionContext
      |>.RandomDisplacementSetupAt
        framework.randomDisplacementModel := by
  have control : framework.SharedSmallStepControl :=
    ⟨smallSetup.1, smallSetup.2.1, smallSetup.2.2.1,
      smallSetup.2.2.2.1, smallSetup.2.2.2.2.2.2.1,
      smallSetup.2.2.2.2.2.2.2.1,
      smallSetup.2.2.2.2.2.2.2.2⟩
  exact
    ⟨framework.random_displacement_model_retains_paper_selected_data,
      validDiffusion, control, smallSetup.2.2.2.2.2.1,
      ⟨smallSetup.2.2.2.2.1, smallSetup.2.2.2.2.2.2.2.1⟩⟩

theorem persistent_path_and_regime_bridge_realize_shared_spread_calculation
    (framework : BrownianFramework T)
    (calculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge) :
    framework.toRandomDisplacementDiffusionContext
      |>.SpreadCalculationAt
        framework.randomDisplacementModel := by
  intro sharedSetup
  have control := sharedSetup.2.2.1
  have smallSetup : framework.SmallParticleSetup :=
    ⟨control.1, control.2.1, control.2.2.1,
      control.2.2.2.1, sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.1, control.2.2.2.2.1,
      control.2.2.2.2.2.1, control.2.2.2.2.2.2⟩
  have smallResult :=
    framework.persistent_direction_model_gives_large_step_square_root_spread
      smallSetup calculation
  exact
    regimeBridge
      (Or.inl ⟨smallResult.2.2.1, smallResult.2.2.2.1⟩)

theorem gas_kinetic_analogy_realizes_shared_diffusive_transport_calculation
    (framework : BrownianFramework T)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (calculation : framework.DiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.DiffusiveTransportCalculationAt
        framework.randomDisplacementModel := by
  intro sharedSetup
  have sharedSpreadCalculation :=
    framework
      |>.persistent_path_and_regime_bridge_realize_shared_spread_calculation
        persistentCalculation regimeBridge
  have spread := sharedSpreadCalculation sharedSetup
  have diffusionSetup : framework.DiffusionSetup :=
    ⟨sharedSetup.2.1, spread.1, spread.2, analogy⟩
  have result :=
    framework.gas_kinetic_analogy_turns_stochastic_spread_into_diffusion
      diffusionSetup calculation
  exact result.2.2.1

theorem smoluchowski_inputs_make_shared_random_displacement_route_applicable
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RandomDisplacementDiffusionRouteApplicableAt
        framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have sharedSetup :=
    framework.small_particle_setup_realizes_shared_random_displacement_setup
      smallSetup validDiffusion
  have sharedCalculation :=
    framework
      |>.persistent_path_and_regime_bridge_realize_shared_spread_calculation
        persistentCalculation regimeBridge
  have sharedTransportCalculation :=
    framework
      |>.gas_kinetic_analogy_realizes_shared_diffusive_transport_calculation
        persistentCalculation regimeBridge analogy diffusionCalculation
  exact
    shared.setup_spread_and_transport_calculations_make_route_applicable
      sharedSetup sharedCalculation sharedTransportCalculation

/--
Smoluchowski's persistent-flight and gas-kinetic calculations structurally
explain the selected spread and diffusion outputs. Collision imbalance and
the gas analogy remain paper-local rather than becoming a universal random-
displacement mechanism.
-/
theorem
    smoluchowski_route_realizes_structural_random_displacement_explanation
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RouteStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel :=
  framework.toRandomDisplacementDiffusionContext
    |>.applicable_route_realizes_structural_random_displacement_explanation
      (framework
        |>.smoluchowski_inputs_make_shared_random_displacement_route_applicable
          smallSetup validDiffusion persistentCalculation regimeBridge analogy
            diffusionCalculation)

/-!
Smoluchowski's source relation preserves the pp. 764-779 route: molecular
collision geometry and directional persistence, angular averaging of an
equal-segment random flight, its many-collision square-root asymptotics, the
regime bridge, and the later gas-kinetic analogy used to infer diffusion of
the suspended particles.
-/
def smoluchowskiRandomDisplacementDiffusionDerivationObtains
    (framework : BrownianFramework T) :
    SmoluchowskiRandomDisplacementDiffusionDerivation -> Prop
  | .persistentCollisionFlightAndGasKineticDiffusionAnalogy =>
      framework.SmallParticleSetup ∧
        framework.validAt
            framework.kineticDescription framework.diffusionRegime ∧
          framework.PersistentPathCalculation ∧
            framework.SpreadRegimeBridge ∧
              framework.gasMoleculeAnalogyApplicable
                  framework.selectedParticle framework.selectedMedium
                    framework.diffusionRegime ∧
                framework.DiffusionCalculation

/-!
The persistent collision flight and gas-kinetic analogy realize
Smoluchowski's source-sensitive diffusion explanation without consuming the
established shared endpoint or the source-neutral explanation.
-/
theorem
    persistent_collision_flight_and_gas_kinetic_analogy_realize_source_structural_random_displacement_explanation
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel
          .persistentCollisionFlightAndGasKineticDiffusionAnalogy
            framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains := by
  exact
    framework.toRandomDisplacementDiffusionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_random_displacement_explanation
        .persistentCollisionFlightAndGasKineticDiffusionAnalogy
          framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains
            ⟨smallSetup, validDiffusion, persistentCalculation, regimeBridge,
              analogy, diffusionCalculation⟩
            (framework
              |>.smoluchowski_inputs_make_shared_random_displacement_route_applicable
                smallSetup validDiffusion persistentCalculation regimeBridge
                  analogy diffusionCalculation)

theorem smoluchowski_route_realizes_shared_random_displacement_diffusion
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.EstablishedRandomDisplacementDiffusionAt
        framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have applicable :
      shared.RandomDisplacementDiffusionRouteApplicableAt
        framework.randomDisplacementModel :=
    framework
      |>.smoluchowski_inputs_make_shared_random_displacement_route_applicable
        smallSetup validDiffusion persistentCalculation regimeBridge analogy
          diffusionCalculation
  exact
    shared.applicable_route_establishes_random_displacement_diffusion
      applicable

/--
Smoluchowski's controlled small-particle collision route on pp. 764-770 and
the gas-molecule diffusion inference on p. 778 jointly realize every direct
relation in the shared random-displacement model.
-/
theorem smoluchowski_route_exhibits_nonvacuous_shared_random_displacement_diffusion
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.randomDisplacementModel
      |>.NonvacuousRandomDisplacementDiffusionAt :=
  framework.toRandomDisplacementDiffusionContext
    |>.established_diffusion_exhibits_nonvacuous_random_displacement_route
      (framework
        |>.smoluchowski_route_realizes_shared_random_displacement_diffusion
          smallSetup validDiffusion persistentCalculation regimeBridge analogy
            diffusionCalculation)

/--
The selected random-flight model is grounded from the exact inhabited
small-particle collision setup on pp. 764-770, diffusion-regime validity, and
explicit theory/world interpretation bridges. The persistent-path, regime-
bridge, analogy, and diffusion calculations remain downstream of grounding.
-/
theorem smoluchowski_diffusion_model_inputs_establish_theory_model_grounding
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime) :
    framework.toRandomDisplacementDiffusionContext
      |>.TheoryModelGroundingAt
        framework.toRandomDisplacementInterpretation
          .kineticCollisionTheory .selectedSuspensionProcess
            framework.randomDisplacementModel := by
  let model := framework.randomDisplacementModel
  have theoryUse :
      framework.toRandomDisplacementInterpretation
        |>.theoryUsesRandomDisplacementModel
          .kineticCollisionTheory model :=
    ⟨rfl, rfl⟩
  have representation :
      framework.toRandomDisplacementInterpretation
        |>.randomDisplacementModelRepresentsWorld
      model .selectedSuspensionProcess :=
    ⟨rfl, rfl⟩
  have sharedSetup :=
    framework.small_particle_setup_realizes_shared_random_displacement_setup
      smallSetup validDiffusion
  exact
    framework.toRandomDisplacementDiffusionContext
      |>.theory_model_inputs_establish_grounding
        framework.toRandomDisplacementInterpretation
          .kineticCollisionTheory .selectedSuspensionProcess
            model
              sharedSetup
              theoryUse representation
              (fun _claim modelConclusion => ⟨rfl, modelConclusion⟩)
              (fun _claim modelConclusion => ⟨rfl, modelConclusion⟩)

theorem smoluchowski_route_establishes_theory_model_grounded_diffusion
    (framework : BrownianFramework T)
    (smallSetup : framework.SmallParticleSetup)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.TheoryModelGroundedRandomDisplacementDiffusionAt
        framework.toRandomDisplacementInterpretation
          .kineticCollisionTheory .selectedSuspensionProcess
            framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have established :=
    framework.smoluchowski_route_realizes_shared_random_displacement_diffusion
      smallSetup validDiffusion persistentCalculation regimeBridge analogy
        diffusionCalculation
  exact
    shared
      |>.established_diffusion_and_grounding_establish_theory_model_grounded_diffusion
        framework.toRandomDisplacementInterpretation
        established
        (framework
          |>.smoluchowski_diffusion_model_inputs_establish_theory_model_grounding
            smallSetup validDiffusion)

theorem grounded_smoluchowski_diffusion_transfers_every_shared_claim
    (framework : BrownianFramework T)
    (grounded :
      framework.toRandomDisplacementDiffusionContext
        |>.TheoryModelGroundedRandomDisplacementDiffusionAt
          framework.toRandomDisplacementInterpretation
            .kineticCollisionTheory .selectedSuspensionProcess
              framework.randomDisplacementModel) :
    ∀ claim : RandomDisplacementClaim,
      (framework.toRandomDisplacementDiffusionContext
        |>.toTheoryModelContext framework.toRandomDisplacementInterpretation
        |>.theoryEntails
          (randomDisplacementTheoryAt
            SmoluchowskiBrownianTheory.kineticCollisionTheory
              framework.randomDisplacementModel)
          claim ()) ∧
        (framework.toRandomDisplacementDiffusionContext
          |>.toTheoryModelContext framework.toRandomDisplacementInterpretation
          |>.trueIn
            (randomDisplacementWorldAt
              SmoluchowskiBrownianWorld.selectedSuspensionProcess
                framework.randomDisplacementModel)
            claim ()) :=
  framework.toRandomDisplacementDiffusionContext
    |>.grounded_diffusion_transfers_all_selected_claims_to_theory_and_world
      grounded

/-!
## Shared thermal-drag transport

Source: pp. 769-779. Smoluchowski combines equipartition, relaxation over a
Stokes resistance, and a random-flight replacement to calculate the
large-particle spread on pp. 770-772, then relates that spread to diffusion
only in section 21 on p. 778. The shared layer therefore keeps spread and
drag/coefficient as setup-dependent siblings rather than imposing Einstein's
opposite order. His explicit numerical-factor discrepancy with Einstein
remains paper-local.
-/

def toThermalDragBrownianTransportContext
    (framework : BrownianFramework T) :
    ThermalDragBrownianTransportContext
      T.Description T.System T.Path T.Particle T.Medium T.Time T.Regime
        T.Resistance T.DiffusionCoefficient T.Displacement where
  diffusion := framework.toRandomDisplacementDiffusionContext
  selectedCarrier := framework.selectedParticle
  selectedMedium := framework.selectedMedium
  selectedDrag := framework.stokesResistance
  selectedCoefficient := framework.selectedDiffusionCoefficient
  selectedSpread := framework.rmsDisplacement
  selectedDragRegime := framework.largeParticleRegime
  thermalDriveControlledAt :=
    fun description system carrier medium regime =>
      description = framework.kineticDescription ∧
        system = framework.selectedSystem ∧
          carrier = framework.selectedParticle ∧
            medium = framework.selectedMedium ∧
              regime = framework.largeParticleRegime ∧
                framework.LargeParticleSetup
  hydrodynamicDragCalculatedAt :=
    fun carrier medium drag regime =>
      carrier = framework.selectedParticle ∧
        medium = framework.selectedMedium ∧
          drag = framework.stokesResistance ∧
            regime = framework.largeParticleRegime ∧
              framework.stokesResistanceApplicable
                carrier medium drag regime
  coefficientRelatedToThermalDriveAndDragAt :=
    fun description system carrier medium drag coefficient
        stochasticRegime dragRegime =>
      description = framework.kineticDescription ∧
        system = framework.selectedSystem ∧
          carrier = framework.selectedParticle ∧
            medium = framework.selectedMedium ∧
              drag = framework.stokesResistance ∧
                coefficient = framework.selectedDiffusionCoefficient ∧
                  stochasticRegime = framework.diffusionRegime ∧
                    dragRegime = framework.largeParticleRegime ∧
                      framework.largeParticleSpreadCalculated
                          framework.rmsDisplacement drag
                            framework.observationInterval dragRegime ∧
                        framework.diffusionCoefficientCalculated
                          coefficient framework.rmsDisplacement
                            stochasticRegime
  rmsSpreadRelatedToTransportAt :=
    fun system coefficient time spread stochasticRegime dragRegime =>
      system = framework.selectedSystem ∧
        coefficient = framework.selectedDiffusionCoefficient ∧
          time = framework.observationInterval ∧
            spread = framework.rmsDisplacement ∧
              stochasticRegime = framework.diffusionRegime ∧
                dragRegime = framework.largeParticleRegime ∧
                  framework.rmsDisplacementSquareRootLaw
                    spread time dragRegime

def thermalDragBrownianTransportModel
    (framework : BrownianFramework T) :
    ThermalDragBrownianTransportModel
      T.Description T.System T.Path T.Particle T.Medium T.Time T.Regime
        T.Resistance T.DiffusionCoefficient T.Displacement :=
  framework.toThermalDragBrownianTransportContext.selectedModel

theorem thermal_drag_model_retains_exact_paper_semantics
    (framework : BrownianFramework T) :
    framework.toThermalDragBrownianTransportContext
      |>.SelectedThermalDragBrownianTransportSemanticsAt
        framework.thermalDragBrownianTransportModel :=
  rfl

def toThermalDragBrownianTransportInterpretation
    (framework : BrownianFramework T) :
    ThermalDragBrownianTransportInterpretation
      SmoluchowskiBrownianTheory SmoluchowskiBrownianWorld
        T.Description T.System T.Path T.Particle T.Medium T.Time T.Regime
          T.Resistance T.DiffusionCoefficient T.Displacement where
  theoryUsesThermalDragModel := fun theory model =>
    theory = .kineticCollisionTheory ∧
      model = framework.thermalDragBrownianTransportModel
  thermalDragModelRepresentsWorld := fun model world =>
    world = .selectedSuspensionProcess ∧
      model = framework.thermalDragBrownianTransportModel
  theoryClaim := fun theory model claim =>
    theory = .kineticCollisionTheory ∧
      (framework.toThermalDragBrownianTransportContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedSuspensionProcess ∧
      (framework.toThermalDragBrownianTransportContext
        |>.SharedClaimHoldsAt model claim)

theorem smoluchowski_large_particle_setup_realizes_shared_thermal_drag_setup
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup) :
    framework.toThermalDragBrownianTransportContext
      |>.ThermalDragSetupAt
        framework.thermalDragBrownianTransportModel :=
  ⟨establishedDiffusion, largeSetup.1,
    rfl, rfl, rfl, rfl, rfl, largeSetup⟩

theorem smoluchowski_relaxation_and_diffusion_realize_shared_drag_transport
    (framework : BrownianFramework T)
    (relaxationCalculation : framework.RelaxationDragCalculation)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.DragTransportCalculationAt
        framework.thermalDragBrownianTransportModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨establishedDiffusion, _validLargeParticle, thermalDrive⟩
  rcases thermalDrive with
    ⟨_description, _system, _carrier, _medium, _regime,
      largeSetup⟩
  have dragResult :=
    framework.relaxation_and_stokes_drag_give_approximate_large_particle_spread
      largeSetup relaxationCalculation
  have diffusionValidity :=
    framework.toRandomDisplacementDiffusionContext
      |>.established_route_exposes_validity_and_step_control
        establishedDiffusion
  have diffusionOutputs :=
    framework.toRandomDisplacementDiffusionContext
      |>.established_route_exposes_spread_and_diffusion establishedDiffusion
  have diffusionSetup : framework.DiffusionSetup :=
    ⟨diffusionValidity.1, diffusionOutputs.1,
      diffusionOutputs.2.1, analogy⟩
  have diffusionResult :=
    framework.gas_kinetic_analogy_turns_stochastic_spread_into_diffusion
      diffusionSetup diffusionCalculation
  exact
    ⟨⟨rfl, rfl, rfl, rfl, dragResult.2.2.2.1⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        dragResult.2.2.2.2.1, diffusionResult.2.1⟩⟩

theorem smoluchowski_relaxation_realizes_shared_drag_spread
    (framework : BrownianFramework T)
    (relaxationCalculation : framework.RelaxationDragCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.SpreadCalculationAt
        framework.thermalDragBrownianTransportModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨_establishedDiffusion, _validLargeParticle, thermalDrive⟩
  rcases thermalDrive with
    ⟨_description, _system, _carrier, _medium, _regime,
      largeSetup⟩
  have result :=
    framework.relaxation_and_stokes_drag_give_approximate_large_particle_spread
      largeSetup relaxationCalculation
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, result.2.2.2.2.2.2.1⟩

theorem smoluchowski_inputs_make_shared_thermal_drag_route_applicable
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup)
    (relaxationCalculation : framework.RelaxationDragCalculation)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.ThermalDragBrownianTransportRouteApplicableAt
        framework.thermalDragBrownianTransportModel := by
  let shared := framework.toThermalDragBrownianTransportContext
  exact
    shared.setup_and_calculations_make_route_applicable
      framework.thermal_drag_model_retains_exact_paper_semantics
      (framework
        |>.smoluchowski_large_particle_setup_realizes_shared_thermal_drag_setup
          establishedDiffusion largeSetup)
      (framework
        |>.smoluchowski_relaxation_and_diffusion_realize_shared_drag_transport
          relaxationCalculation analogy diffusionCalculation)
      (framework.smoluchowski_relaxation_realizes_shared_drag_spread
        relaxationCalculation)

/-!
Build the shared thermal-drag route in Smoluchowski's source dependency order.
The collision-imbalance calculation supplies equipartition to both particle
regimes; the persistent-flight and gas-kinetic route constructs stochastic
diffusion, while the relaxation/Stokes calculation supplies the distinct
large-particle spread and drag relation.
-/
theorem smoluchowski_source_inputs_make_shared_thermal_drag_route_applicable
    (framework : BrownianFramework T)
    (kineticSetup : framework.KineticImpulseSetup)
    (kineticCalculation : framework.RandomExcessAndEquipartitionCalculation)
    (smallConditions : framework.SmallParticleConditions)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation)
    (largeConditions : framework.LargeParticleConditions)
    (relaxationCalculation : framework.RelaxationDragCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.ThermalDragBrownianTransportRouteApplicableAt
        framework.thermalDragBrownianTransportModel := by
  have kinetic :=
    framework.finite_collision_imbalance_and_equipartition_explain_visible_motion
      kineticSetup kineticCalculation
  rcases kinetic with
    ⟨_finiteExcess, _notExactCancellation, _macroscopicChange,
      equipartition, _boundedVelocity, _rapidDirection, _averagedPosition,
      _spatialProjection, _notMicroscopicVelocity⟩
  rcases smallConditions with
    ⟨smallValidity, particleSmall, negligibleResponse,
      independentCollisions, isotropicCollisions, constantSpeed,
      persistentDirection, equalSegments⟩
  have smallSetup : framework.SmallParticleSetup :=
    ⟨smallValidity, equipartition, particleSmall, negligibleResponse,
      independentCollisions, isotropicCollisions, constantSpeed,
      persistentDirection, equalSegments⟩
  have establishedDiffusion :=
    framework.smoluchowski_route_realizes_shared_random_displacement_diffusion
      smallSetup validDiffusion persistentCalculation regimeBridge analogy
        diffusionCalculation
  rcases largeConditions with
    ⟨largeValidity, particleLarge, followingMedium⟩
  have largeSetup : framework.LargeParticleSetup :=
    ⟨largeValidity, particleLarge, followingMedium, equipartition⟩
  exact
    framework.smoluchowski_inputs_make_shared_thermal_drag_route_applicable
      establishedDiffusion largeSetup relaxationCalculation analogy
        diffusionCalculation

/-- Smoluchowski's raw source route retained by the mechanistic explanation. -/
def smoluchowskiThermalDragDerivationObtains
    (framework : BrownianFramework T) :
    SmoluchowskiThermalDragDerivation -> Prop
  | .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion =>
      framework.KineticImpulseSetup ∧
        framework.RandomExcessAndEquipartitionCalculation ∧
          framework.SmallParticleConditions ∧
            framework.validAt
                framework.kineticDescription framework.diffusionRegime ∧
              framework.PersistentPathCalculation ∧
                framework.SpreadRegimeBridge ∧
                  framework.gasMoleculeAnalogyApplicable
                      framework.selectedParticle framework.selectedMedium
                        framework.diffusionRegime ∧
                    framework.DiffusionCalculation ∧
                      framework.LargeParticleConditions ∧
                        framework.RelaxationDragCalculation

/-!
Smoluchowski's source mechanism retains collision imbalance and equipartition,
small-particle persistent flight, large-particle relaxation and Stokes
resistance, and the later gas-kinetic diffusion inference. No established
diffusion or thermal-drag endpoint is accepted as input.
-/
theorem
    collision_relaxation_and_gas_diffusion_realize_source_mechanistic_thermal_drag_explanation
    (framework : BrownianFramework T)
    (kineticSetup : framework.KineticImpulseSetup)
    (kineticCalculation : framework.RandomExcessAndEquipartitionCalculation)
    (smallConditions : framework.SmallParticleConditions)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation)
    (largeConditions : framework.LargeParticleConditions)
    (relaxationCalculation : framework.RelaxationDragCalculation) :
    framework.thermalDragBrownianTransportModel
      |>.DirectSourceMechanisticThermalDragExplanationAt
        .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion
          framework.smoluchowskiThermalDragDerivationObtains := by
  have applicable :=
    framework
      |>.smoluchowski_source_inputs_make_shared_thermal_drag_route_applicable
        kineticSetup kineticCalculation smallConditions validDiffusion
          persistentCalculation regimeBridge analogy diffusionCalculation
            largeConditions relaxationCalculation
  have sourceRealized :
      framework.smoluchowskiThermalDragDerivationObtains
        .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion :=
    ⟨kineticSetup, kineticCalculation, smallConditions, validDiffusion,
      persistentCalculation, regimeBridge, analogy, diffusionCalculation,
        largeConditions, relaxationCalculation⟩
  exact
    framework.toThermalDragBrownianTransportContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_thermal_drag_explanation
        .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion
          framework.smoluchowskiThermalDragDerivationObtains sourceRealized
            applicable

/--
Smoluchowski's complete source route retains both source-sensitive stages.
The collision/equipartition calculation first reconstructs the small-particle
setup needed for the persistent-flight diffusion explanation; the full route
then retains the separate large-particle relaxation/Stokes thermal-drag
explanation. The conjunction does not collapse these two regimes.
-/
theorem
    smoluchowski_source_inputs_realize_source_diffusion_and_thermal_drag_explanations
    (framework : BrownianFramework T)
    (kineticSetup : framework.KineticImpulseSetup)
    (kineticCalculation : framework.RandomExcessAndEquipartitionCalculation)
    (smallConditions : framework.SmallParticleConditions)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation)
    (largeConditions : framework.LargeParticleConditions)
    (relaxationCalculation : framework.RelaxationDragCalculation) :
    (framework.toRandomDisplacementDiffusionContext
      |>.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel
          .persistentCollisionFlightAndGasKineticDiffusionAnalogy
          framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains) ∧
      (framework.thermalDragBrownianTransportModel
        |>.DirectSourceMechanisticThermalDragExplanationAt
          .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion
          framework.smoluchowskiThermalDragDerivationObtains) := by
  have thermalExplanation :=
    framework
      |>.collision_relaxation_and_gas_diffusion_realize_source_mechanistic_thermal_drag_explanation
        kineticSetup kineticCalculation smallConditions validDiffusion
          persistentCalculation regimeBridge analogy diffusionCalculation
            largeConditions relaxationCalculation
  have kinetic :=
    framework.finite_collision_imbalance_and_equipartition_explain_visible_motion
      kineticSetup kineticCalculation
  rcases kinetic with
    ⟨_finiteExcess, _notExactCancellation, _macroscopicChange,
      equipartition, _boundedVelocity, _rapidDirection, _averagedPosition,
      _spatialProjection, _notMicroscopicVelocity⟩
  rcases smallConditions with
    ⟨smallValidity, particleSmall, negligibleResponse,
      independentCollisions, isotropicCollisions, constantSpeed,
      persistentDirection, equalSegments⟩
  have smallSetup : framework.SmallParticleSetup :=
    ⟨smallValidity, equipartition, particleSmall, negligibleResponse,
      independentCollisions, isotropicCollisions, constantSpeed,
      persistentDirection, equalSegments⟩
  exact
    ⟨framework
        |>.persistent_collision_flight_and_gas_kinetic_analogy_realize_source_structural_random_displacement_explanation
          smallSetup validDiffusion persistentCalculation regimeBridge analogy
            diffusionCalculation,
      thermalExplanation⟩

/--
The source-specific join retains both collision-derived particle-size setups,
the original persistent-flight and relaxation/Stokes formulas, and the
strictly approximate comparison with Einstein's numerical coefficient.
-/
def smoluchowskiDiffusionThermalDragHandoffDerivationObtains
    (framework : BrownianFramework T) :
    SmoluchowskiDiffusionThermalDragHandoffDerivation -> Prop
  | .finiteCollisionExcessPersistentSmallFlightLargeRelaxationAndApproximateCoefficient =>
      framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains
          .persistentCollisionFlightAndGasKineticDiffusionAnalogy ∧
        framework.smoluchowskiThermalDragDerivationObtains
            .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion ∧
          framework.SmallParticleSetup ∧
            framework.LargeParticleSetup ∧
              framework.OriginalPersistentFlightFormulaPackageAt ∧
                framework.OriginalRelaxationStokesFormulaPackageAt ∧
                  framework.nearAgreementWithEinsteinCoefficient
                      framework.rmsDisplacement
                        framework.largeParticleRegime ∧
                    framework.numericalFactorDiffersFromEinstein
                        framework.rmsDisplacement
                          framework.largeParticleRegime ∧
                      ¬framework.exactCoefficientAgreementWithEinstein
                        framework.rmsDisplacement
                          framework.largeParticleRegime

/--
Smoluchowski's collision/equipartition source feeds two separately retained
regimes. Their composition preserves the original persistent-flight and
relaxation equations without incorrectly asserting Einstein's exact prefactor.
-/
theorem
    persistent_small_particle_diffusion_and_large_particle_relaxation_realize_source_sensitive_brownian_transport
    (framework : BrownianFramework T)
    (kineticSetup : framework.KineticImpulseSetup)
    (kineticCalculation : framework.RandomExcessAndEquipartitionCalculation)
    (smallConditions : framework.SmallParticleConditions)
    (validDiffusion :
      framework.validAt
        framework.kineticDescription framework.diffusionRegime)
    (persistentCalculation : framework.PersistentPathCalculation)
    (regimeBridge : framework.SpreadRegimeBridge)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation)
    (largeConditions : framework.LargeParticleConditions)
    (relaxationCalculation : framework.RelaxationDragCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
        framework.thermalDragBrownianTransportModel
          .persistentCollisionFlightAndGasKineticDiffusionAnalogy
          framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains
          .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion
          framework.smoluchowskiThermalDragDerivationObtains
          .finiteCollisionExcessPersistentSmallFlightLargeRelaxationAndApproximateCoefficient
          framework.smoluchowskiDiffusionThermalDragHandoffDerivationObtains := by
  let context := framework.toThermalDragBrownianTransportContext
  have applicable :=
    framework
      |>.smoluchowski_source_inputs_make_shared_thermal_drag_route_applicable
        kineticSetup kineticCalculation smallConditions validDiffusion
          persistentCalculation regimeBridge analogy diffusionCalculation
            largeConditions relaxationCalculation
  have transport :=
    context
      |>.applicable_route_exhibits_nonvacuous_thermal_drag_brownian_transport
        applicable
  have sources :=
    framework
      |>.smoluchowski_source_inputs_realize_source_diffusion_and_thermal_drag_explanations
        kineticSetup kineticCalculation smallConditions validDiffusion
          persistentCalculation regimeBridge analogy diffusionCalculation
            largeConditions relaxationCalculation
  rcases
      framework
        |>.finite_collision_imbalance_and_equipartition_explain_visible_motion
          kineticSetup kineticCalculation with
    ⟨_finiteExcess, _notExactCancellation, _macroscopicChange,
      equipartition, _boundedVelocity, _rapidDirection, _averagedPosition,
      _spatialProjection, _notMicroscopicVelocity⟩
  rcases smallConditions with
    ⟨smallValidity, particleSmall, negligibleResponse,
      independentCollisions, isotropicCollisions, constantSpeed,
      persistentDirection, equalSegments⟩
  have smallSetup : framework.SmallParticleSetup :=
    ⟨smallValidity, equipartition, particleSmall, negligibleResponse,
      independentCollisions, isotropicCollisions, constantSpeed,
        persistentDirection, equalSegments⟩
  rcases largeConditions with
    ⟨largeValidity, particleLarge, followingMedium⟩
  have largeSetup : framework.LargeParticleSetup :=
    ⟨largeValidity, particleLarge, followingMedium, equipartition⟩
  rcases relaxationCalculation largeSetup with
    ⟨_relaxation, _effectiveSegment, _randomFlight, _stokesResistance,
      _largeSpread, _meanSquare, _rootTime, approximateAgreement,
        differentPrefactor, notExactAgreement, originalRelaxation⟩
  have handoffRealized :
      framework.smoluchowskiDiffusionThermalDragHandoffDerivationObtains
        .finiteCollisionExcessPersistentSmallFlightLargeRelaxationAndApproximateCoefficient :=
    ⟨⟨smallSetup, validDiffusion, persistentCalculation,
        regimeBridge, analogy, diffusionCalculation⟩,
      ⟨kineticSetup, kineticCalculation,
        ⟨smallValidity, particleSmall, negligibleResponse,
          independentCollisions, isotropicCollisions, constantSpeed,
            persistentDirection, equalSegments⟩,
        validDiffusion, persistentCalculation, regimeBridge, analogy,
        diffusionCalculation,
        ⟨largeValidity, particleLarge, followingMedium⟩,
        relaxationCalculation⟩,
      smallSetup, largeSetup,
      framework.persistent_path_calculation_retains_original_formulas
        smallSetup persistentCalculation,
      originalRelaxation, approximateAgreement, differentPrefactor,
        notExactAgreement⟩
  have diffusionExplanation :
      context.diffusion.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.thermalDragBrownianTransportModel.stochasticModel
          .persistentCollisionFlightAndGasKineticDiffusionAnalogy
          framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains := by
    change
      framework.toRandomDisplacementDiffusionContext
        |>.RouteSourceStructuralRandomDisplacementExplanationAt
          framework.randomDisplacementModel
            .persistentCollisionFlightAndGasKineticDiffusionAnalogy
            framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains
    exact sources.1
  exact
    context
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_brownian_composition
        .persistentCollisionFlightAndGasKineticDiffusionAnalogy
        framework.smoluchowskiRandomDisplacementDiffusionDerivationObtains
        .collisionEquipartitionPersistentFlightRelaxationStokesAndGasDiffusion
        framework.smoluchowskiThermalDragDerivationObtains
        .finiteCollisionExcessPersistentSmallFlightLargeRelaxationAndApproximateCoefficient
        framework.smoluchowskiDiffusionThermalDragHandoffDerivationObtains
        framework.thermal_drag_model_retains_exact_paper_semantics transport
          diffusionExplanation sources.2 handoffRealized

theorem smoluchowski_routes_establish_shared_thermal_drag_transport
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup)
    (relaxationCalculation : framework.RelaxationDragCalculation)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.EstablishedThermalDragBrownianTransportAt
        framework.thermalDragBrownianTransportModel := by
  let shared := framework.toThermalDragBrownianTransportContext
  exact
    shared.applicable_route_establishes_thermal_drag_brownian_transport
      (framework.smoluchowski_inputs_make_shared_thermal_drag_route_applicable
        establishedDiffusion largeSetup relaxationCalculation
          analogy diffusionCalculation)

/--
Smoluchowski 1906, pp. 770-773, sections 14-16, eqs. (16)-(25), and
pp. 778-779, section 21: the explicitly approximate relaxation/random-flight
route, Stokes resistance, and gas-kinetic diffusion bridge together realize
one inhabited shared thermal-drag route.
-/
theorem smoluchowski_routes_exhibit_nonvacuous_shared_thermal_drag_transport
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup)
    (relaxationCalculation : framework.RelaxationDragCalculation)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.thermalDragBrownianTransportModel
      |>.NonvacuousThermalDragBrownianTransportAt := by
  let shared := framework.toThermalDragBrownianTransportContext
  exact
    shared
      |>.established_transport_exhibits_nonvacuous_thermal_drag_brownian_transport
        (framework.smoluchowski_routes_establish_shared_thermal_drag_transport
          establishedDiffusion largeSetup relaxationCalculation
            analogy diffusionCalculation)

/--
Smoluchowski's relaxation, random-flight, Stokes-resistance, and diffusion
route realizes the shared mechanistic explanation without identifying its
paper-local derivation with Einstein's.
-/
theorem smoluchowski_thermal_drag_route_realizes_shared_mechanistic_explanation
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup)
    (relaxationCalculation : framework.RelaxationDragCalculation)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.thermalDragBrownianTransportModel
      |>.DirectMechanisticThermalDragExplanationAt :=
  framework.toThermalDragBrownianTransportContext
    |>.established_transport_realizes_mechanistic_explanation
      (framework.smoluchowski_routes_establish_shared_thermal_drag_transport
        establishedDiffusion largeSetup relaxationCalculation
          analogy diffusionCalculation)

theorem established_smoluchowski_thermal_drag_transport_realizes_every_shared_claim
    (framework : BrownianFramework T)
    (established :
      framework.toThermalDragBrownianTransportContext
        |>.EstablishedThermalDragBrownianTransportAt
          framework.thermalDragBrownianTransportModel) :
    ∀ claim,
      framework.toThermalDragBrownianTransportContext
        |>.SharedClaimHoldsAt
          framework.thermalDragBrownianTransportModel claim :=
  framework.toThermalDragBrownianTransportContext
    |>.established_transport_realizes_every_shared_claim established

theorem smoluchowski_thermal_drag_model_inputs_establish_grounding
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup) :
    framework.toThermalDragBrownianTransportContext
      |>.TheoryModelGroundingAt
        framework.toThermalDragBrownianTransportInterpretation
          .kineticCollisionTheory .selectedSuspensionProcess
            framework.thermalDragBrownianTransportModel := by
  apply
    framework.toThermalDragBrownianTransportContext
      |>.theory_model_inputs_establish_grounding
        framework.toThermalDragBrownianTransportInterpretation
  · exact
      ⟨framework.thermal_drag_model_retains_exact_paper_semantics,
        framework
          |>.smoluchowski_large_particle_setup_realizes_shared_thermal_drag_setup
            establishedDiffusion largeSetup⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩

theorem smoluchowski_routes_establish_grounded_shared_thermal_drag_transport
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (largeSetup : framework.LargeParticleSetup)
    (relaxationCalculation : framework.RelaxationDragCalculation)
    (analogy :
      framework.gasMoleculeAnalogyApplicable
        framework.selectedParticle framework.selectedMedium
          framework.diffusionRegime)
    (diffusionCalculation : framework.DiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.TheoryModelGroundedThermalDragBrownianTransportAt
        framework.toThermalDragBrownianTransportInterpretation
          .kineticCollisionTheory .selectedSuspensionProcess
            framework.thermalDragBrownianTransportModel := by
  let shared := framework.toThermalDragBrownianTransportContext
  have established :=
    framework.smoluchowski_routes_establish_shared_thermal_drag_transport
      establishedDiffusion largeSetup relaxationCalculation
        analogy diffusionCalculation
  exact
    shared.established_transport_and_grounding_establish_grounded_result
      framework.toThermalDragBrownianTransportInterpretation
      established
      (framework.smoluchowski_thermal_drag_model_inputs_establish_grounding
        establishedDiffusion largeSetup)

theorem grounded_smoluchowski_thermal_drag_transport_transfers_every_shared_claim
    (framework : BrownianFramework T)
    (grounded :
      framework.toThermalDragBrownianTransportContext
        |>.TheoryModelGroundedThermalDragBrownianTransportAt
          framework.toThermalDragBrownianTransportInterpretation
          .kineticCollisionTheory .selectedSuspensionProcess
            framework.thermalDragBrownianTransportModel) :
    ∀ claim,
      (framework.toThermalDragBrownianTransportContext
        |>.toTheoryModelContext
          framework.toThermalDragBrownianTransportInterpretation
        |>.theoryEntails
          (ThermalDragBrownianTransportContext.transportTheoryAt
            SmoluchowskiBrownianTheory.kineticCollisionTheory
            framework.thermalDragBrownianTransportModel)
          claim ()) ∧
        (framework.toThermalDragBrownianTransportContext
          |>.toTheoryModelContext
            framework.toThermalDragBrownianTransportInterpretation
          |>.trueIn
            (ThermalDragBrownianTransportContext.transportWorldAt
              SmoluchowskiBrownianWorld.selectedSuspensionProcess
              framework.thermalDragBrownianTransportModel)
            claim ()) :=
  framework.toThermalDragBrownianTransportContext
    |>.grounded_transport_transfers_all_claims_to_theory_and_world
      framework.toThermalDragBrownianTransportInterpretation grounded

namespace Countermodels

/-- A source-shaped small-particle persistent-flight readout. -/
structure ReducedPersistentFlightReadout where
  molecularSpeed : Real
  collisionRate : Real
  observationDuration : Real
  segmentCount : Real
  directionDeflectionDelta : Real
  rmsDisplacement : Real

def namedPersistentFlightSpreadAvailable
    (readout : ReducedPersistentFlightReadout) : Prop :=
  0 < readout.molecularSpeed ∧
    0 < readout.collisionRate ∧
      0 < readout.observationDuration ∧
        0 < readout.rmsDisplacement

noncomputable def originalPersistentFlightFormulas
    (readout : ReducedPersistentFlightReadout) : Prop :=
  readout.observationDuration = 1 ∧
    readout.segmentCount =
      readout.collisionRate * readout.observationDuration ∧
      1 < readout.segmentCount * readout.directionDeflectionDelta ∧
        readout.rmsDisplacement =
          8 / 3 * readout.molecularSpeed /
            Real.sqrt readout.collisionRate

def persistentSpreadWithoutOriginalFormula :
    ReducedPersistentFlightReadout where
  molecularSpeed := 3
  collisionRate := 1
  observationDuration := 1
  segmentCount := 1
  directionDeflectionDelta := 2
  rmsDisplacement := 1

theorem named_persistent_flight_spread_does_not_supply_original_formulas :
    namedPersistentFlightSpreadAvailable
        persistentSpreadWithoutOriginalFormula ∧
      ¬originalPersistentFlightFormulas
        persistentSpreadWithoutOriginalFormula := by
  norm_num [namedPersistentFlightSpreadAvailable,
    originalPersistentFlightFormulas,
    persistentSpreadWithoutOriginalFormula]

/-- A source-shaped large-particle relaxation and Stokes readout. -/
structure ReducedRelaxationStokesReadout where
  particleMass : Real
  particleSpeed : Real
  relaxationTime : Real
  resistance : Real
  viscosity : Real
  particleRadius : Real
  relaxationVelocityAt : Real -> Real
  rmsDisplacement : Real

def namedRelaxationStokesSpreadAvailable
    (readout : ReducedRelaxationStokesReadout) : Prop :=
  0 < readout.particleMass ∧
    0 < readout.particleSpeed ∧
      0 < readout.relaxationTime ∧
        0 < readout.resistance ∧
          0 < readout.viscosity ∧
            0 < readout.particleRadius ∧
              0 < readout.rmsDisplacement

noncomputable def originalRelaxationStokesFormulas
    (readout : ReducedRelaxationStokesReadout) : Prop :=
  (∀ time,
    readout.relaxationVelocityAt time =
      readout.particleSpeed *
        Real.exp (-(time / readout.relaxationTime))) ∧
    readout.relaxationTime =
      readout.particleMass / readout.resistance ∧
      readout.resistance =
        6 * Real.pi * readout.viscosity * readout.particleRadius ∧
        readout.rmsDisplacement =
          readout.particleSpeed *
            Real.sqrt (2 * readout.relaxationTime)

noncomputable def relaxationSpreadWithoutStokesFormula :
    ReducedRelaxationStokesReadout where
  particleMass := 1
  particleSpeed := 1
  relaxationTime := 1
  resistance := 1
  viscosity := 1
  particleRadius := 1
  relaxationVelocityAt := fun time => Real.exp (-time)
  rmsDisplacement := Real.sqrt 2

theorem named_relaxation_stokes_spread_does_not_supply_original_formulas :
    namedRelaxationStokesSpreadAvailable
        relaxationSpreadWithoutStokesFormula ∧
      ¬originalRelaxationStokesFormulas
        relaxationSpreadWithoutStokesFormula := by
  constructor
  · norm_num [namedRelaxationStokesSpreadAvailable,
      relaxationSpreadWithoutStokesFormula]
  · intro formulas
    have stokes := formulas.2.2.1
    norm_num [originalRelaxationStokesFormulas,
      relaxationSpreadWithoutStokesFormula] at stokes
    nlinarith [Real.pi_gt_three]

/-- A physical small-angle readout retains the exact cosine loss and a
separately controlled quadratic approximation. -/
structure ReducedSmallAngleApproximationReadout where
  angle : Real
  exactCosineLoss : Real
  quadraticLoss : Real
  approximationTolerance : Real

noncomputable def controlledSmallAngleApproximationAt
    (readout : ReducedSmallAngleApproximationReadout) : Prop :=
  0 < readout.angle ∧
    0 < readout.exactCosineLoss ∧
      0 < readout.quadraticLoss ∧
        0 ≤ readout.approximationTolerance ∧
          readout.approximationTolerance < readout.quadraticLoss ∧
            Real.cos readout.angle = 1 - readout.exactCosineLoss ∧
              readout.quadraticLoss = readout.angle ^ 2 / 2 ∧
                abs (readout.exactCosineLoss - readout.quadraticLoss) ≤
                  readout.approximationTolerance

def exactQuadraticCosineIdentityAt
    (readout : ReducedSmallAngleApproximationReadout) : Prop :=
  readout.exactCosineLoss = readout.quadraticLoss

noncomputable def piThirdControlledSmallAngleApproximation :
    ReducedSmallAngleApproximationReadout where
  angle := Real.pi / 3
  exactCosineLoss := 1 / 2
  quadraticLoss := Real.pi ^ 2 / 18
  approximationTolerance := Real.pi ^ 2 / 18 - 1 / 2

theorem controlled_small_angle_approximation_does_not_make_truncation_exact :
    controlledSmallAngleApproximationAt
        piThirdControlledSmallAngleApproximation ∧
      ¬exactQuadraticCosineIdentityAt
        piThirdControlledSmallAngleApproximation := by
  have nineLessThanPiSquared : (9 : Real) < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have quadraticGreaterThanHalf : (1 / 2 : Real) < Real.pi ^ 2 / 18 := by
    nlinarith
  constructor
  · dsimp [controlledSmallAngleApproximationAt,
      piThirdControlledSmallAngleApproximation]
    refine ⟨by positivity, by norm_num, by positivity, by linarith,
      by linarith, ?_, ?_, ?_⟩
    · rw [Real.cos_pi_div_three]
      norm_num
    · ring
    · rw [abs_of_neg (sub_neg.mpr quadraticGreaterThanHalf)]
      linarith
  · dsimp [exactQuadraticCosineIdentityAt,
      piThirdControlledSmallAngleApproximation]
    linarith

/-- The preliminary equation-(18) displacement and corrected equation-(23)
prediction are distinct, physically positive values. -/
structure ReducedRelaxationApproximationStagesReadout where
  molecularMass : Real
  molecularSpeed : Real
  resistance : Real
  preliminaryDisplacement : Real
  correctedDisplacement : Real

noncomputable def originalRelaxationApproximationStagesAt
    (readout : ReducedRelaxationApproximationStagesReadout) : Prop :=
  0 < readout.molecularMass ∧
    0 < readout.molecularSpeed ∧
      0 < readout.resistance ∧
        readout.preliminaryDisplacement =
          readout.molecularSpeed *
            Real.sqrt (2 * readout.molecularMass / readout.resistance) ∧
          readout.correctedDisplacement =
            8 * Real.sqrt 2 / (3 * Real.sqrt 3) *
              readout.molecularSpeed *
                Real.sqrt (readout.molecularMass / readout.resistance)

def approximationStagesCoincideAt
    (readout : ReducedRelaxationApproximationStagesReadout) : Prop :=
  readout.preliminaryDisplacement = readout.correctedDisplacement

noncomputable def positiveDistinctRelaxationApproximationStages :
    ReducedRelaxationApproximationStagesReadout where
  molecularMass := 1
  molecularSpeed := 1
  resistance := 1
  preliminaryDisplacement := Real.sqrt 2
  correctedDisplacement := 8 * Real.sqrt 2 / (3 * Real.sqrt 3)

theorem original_relaxation_stages_do_not_identify_preliminary_and_corrected_spread :
    originalRelaxationApproximationStagesAt
        positiveDistinctRelaxationApproximationStages ∧
      ¬approximationStagesCoincideAt
        positiveDistinctRelaxationApproximationStages := by
  constructor
  · norm_num [originalRelaxationApproximationStagesAt,
      positiveDistinctRelaxationApproximationStages]
  · intro identical
    dsimp [approximationStagesCoincideAt,
      positiveDistinctRelaxationApproximationStages] at identical
    have sqrtTwoPositive : 0 < Real.sqrt (2 : Real) := by positivity
    have sqrtThreePositive : 0 < Real.sqrt (3 : Real) := by positivity
    have denominatorNonzero : 3 * Real.sqrt (3 : Real) ≠ 0 := by positivity
    have numeratorIdentity := (eq_div_iff denominatorNonzero).mp identical
    have factorIdentity : 3 * Real.sqrt (3 : Real) = 8 := by
      nlinarith
    nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3)]

/-- Balanced collision probabilities permit a nonzero finite collision excess. -/
structure ReducedCollisionExcessReadout where
  positiveCollisionProbability : Real
  negativeCollisionProbability : Real
  positiveCollisionCount : Nat
  negativeCollisionCount : Nat
  impulseMagnitude : Real

def balancedCollisionDirections
    (readout : ReducedCollisionExcessReadout) : Prop :=
  0 < readout.positiveCollisionProbability ∧
    readout.positiveCollisionProbability =
      readout.negativeCollisionProbability ∧
      readout.positiveCollisionProbability +
          readout.negativeCollisionProbability = 1 ∧
        0 < readout.impulseMagnitude

def exactCollisionCancellation
    (readout : ReducedCollisionExcessReadout) : Prop :=
  (readout.positiveCollisionCount : Real) * readout.impulseMagnitude =
    (readout.negativeCollisionCount : Real) * readout.impulseMagnitude

noncomputable def balancedDirectionsWithFiniteExcess :
    ReducedCollisionExcessReadout where
  positiveCollisionProbability := 1 / 2
  negativeCollisionProbability := 1 / 2
  positiveCollisionCount := 3
  negativeCollisionCount := 1
  impulseMagnitude := 1

theorem balanced_collision_directions_do_not_imply_exact_cancellation :
    balancedCollisionDirections balancedDirectionsWithFiniteExcess ∧
      ¬exactCollisionCancellation balancedDirectionsWithFiniteExcess := by
  norm_num [balancedCollisionDirections, exactCollisionCancellation,
    balancedDirectionsWithFiniteExcess]

/-- Square-root spread and the local diffusion bridge remain independent. -/
structure ReducedSpreadDiffusionReadout where
  diffusionCoefficient : Real
  observationTime : Real
  rmsDisplacement : Real
  densityTimeDerivative : Real
  densitySecondSpatialDerivative : Real

def squareRootSpreadAvailable
    (readout : ReducedSpreadDiffusionReadout) : Prop :=
  0 < readout.diffusionCoefficient ∧
    0 < readout.observationTime ∧
      0 < readout.rmsDisplacement ∧
        readout.rmsDisplacement ^ 2 =
          2 * readout.diffusionCoefficient * readout.observationTime

def diffusionTransportBridge
    (readout : ReducedSpreadDiffusionReadout) : Prop :=
  readout.densityTimeDerivative =
    readout.diffusionCoefficient * readout.densitySecondSpatialDerivative

noncomputable def spreadWithoutDiffusionBridge :
    ReducedSpreadDiffusionReadout where
  diffusionCoefficient := 2
  observationTime := 1 / 4
  rmsDisplacement := 1
  densityTimeDerivative := 0
  densitySecondSpatialDerivative := 1

theorem square_root_spread_does_not_supply_diffusion_bridge :
    squareRootSpreadAvailable spreadWithoutDiffusionBridge ∧
      ¬diffusionTransportBridge spreadWithoutDiffusionBridge := by
  norm_num [squareRootSpreadAvailable, diffusionTransportBridge,
    spreadWithoutDiffusionBridge]
  rfl

/-- Numerical closeness of the two Brownian coefficients is not exact equality. -/
structure ReducedCoefficientComparisonReadout where
  einsteinCoefficient : Real
  smoluchowskiCoefficient : Real
  agreementTolerance : Real

def nearCoefficientAgreement
    (readout : ReducedCoefficientComparisonReadout) : Prop :=
  0 < readout.einsteinCoefficient ∧
    0 < readout.smoluchowskiCoefficient ∧
      0 < readout.agreementTolerance ∧
        abs (readout.smoluchowskiCoefficient -
          readout.einsteinCoefficient) ≤ readout.agreementTolerance

def exactCoefficientAgreement
    (readout : ReducedCoefficientComparisonReadout) : Prop :=
  readout.smoluchowskiCoefficient = readout.einsteinCoefficient

noncomputable def nearButDistinctBrownianCoefficients :
    ReducedCoefficientComparisonReadout where
  einsteinCoefficient := 1
  smoluchowskiCoefficient := 11 / 10
  agreementTolerance := 1 / 5

theorem near_coefficient_agreement_does_not_imply_exact_agreement :
    nearCoefficientAgreement nearButDistinctBrownianCoefficients ∧
      ¬exactCoefficientAgreement nearButDistinctBrownianCoefficients := by
  norm_num [nearCoefficientAgreement, exactCoefficientAgreement,
    nearButDistinctBrownianCoefficients]

/-- Sub-resolution settling does not establish a mechanism for aggregation. -/
structure ReducedSettlingAggregationReadout where
  settlingDisplacement : Real
  observationResolution : Real
  aggregationObservationCount : Nat
  proposedAggregationRate : Real

def apparentStabilityFromSlowSettling
    (readout : ReducedSettlingAggregationReadout) : Prop :=
  0 < readout.settlingDisplacement ∧
    readout.settlingDisplacement < readout.observationResolution

def aggregationMechanismResolved
    (readout : ReducedSettlingAggregationReadout) : Prop :=
  0 < readout.aggregationObservationCount ∧
    0 < readout.proposedAggregationRate

noncomputable def slowSettlingWithoutAggregationResolution :
    ReducedSettlingAggregationReadout where
  settlingDisplacement := 1 / 10
  observationResolution := 1
  aggregationObservationCount := 0
  proposedAggregationRate := 0

theorem slow_settling_does_not_resolve_aggregation :
    apparentStabilityFromSlowSettling
        slowSettlingWithoutAggregationResolution ∧
      ¬aggregationMechanismResolved
        slowSettlingWithoutAggregationResolution := by
  norm_num [apparentStabilityFromSlowSettling,
    aggregationMechanismResolved, slowSettlingWithoutAggregationResolution]

end Countermodels

end BrownianFramework

end PhysicsLogic.Papers.SmoluchowskiBrownian1906
