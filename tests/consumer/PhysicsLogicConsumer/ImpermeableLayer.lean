import PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
An independent nondimensional planar viscous-flow diagnostic. The impermeable
wall has prescribed tangential velocity cos(t), density is one, and the outer
fluid is at rest. These boundary data do not depend on epsilon. The family is
time-periodic, not a fixed-initial-data inviscid-limit theorem.

Prandtl 1904, original pp. 486-487, motivates retaining thin-layer viscous
effects and matching the actual wall velocity. His displayed reduction is
steady: the oscillating-wall family below is not a solution attributed to that
paper or an instance of its steady equation. It tests the shared unsteady
field operators and distinguishes vanishing equation residuals, pointwise
outer recovery, and uniform convergence across a shrinking layer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogicConsumer.ImpermeableLayer

open PhysicsLogic.Framework.BoundaryLayerFieldReduction Filter Set
open scoped Topology

noncomputable section

def velocity (epsilon time y : Real) : Real :=
  Real.exp (-y / epsilon) * Real.cos (time - y / epsilon)

def gradient (epsilon time y : Real) : Real :=
  Real.exp (-y / epsilon) *
    (Real.sin (time - y / epsilon) - Real.cos (time - y / epsilon)) / epsilon

def layer (epsilon : Real) : Data where
  density := 1
  viscosity := epsilon ^ 2 / 2
  tangential := fun time _x y => velocity epsilon time y
  normal := fun _time _x _y => 0
  pressure := fun _time _x _y => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => 0

theorem velocity_has_actual_time_derivative (epsilon time y : Real) :
    HasDerivAt (fun time => velocity epsilon time y)
      (-Real.exp (-y / epsilon) * Real.sin (time - y / epsilon)) time := by
  convert (((hasDerivAt_id' time).sub_const (y / epsilon)).cos)
    |>.const_mul (Real.exp (-y / epsilon)) using 1
  dsimp [velocity]
  ring

theorem velocity_has_actual_normal_derivative (epsilon time y : Real) :
    HasDerivAt (velocity epsilon time) (gradient epsilon time y) y := by
  have phase := (hasDerivAt_const y time).sub ((hasDerivAt_id' y).div_const epsilon)
  have amplitude := ((hasDerivAt_id' y).neg.div_const epsilon).exp
  convert amplitude.mul phase.cos using 1
  dsimp [velocity, gradient]
  ring

theorem velocity_has_actual_second_normal_derivative (epsilon time y : Real) :
    HasDerivAt (deriv (velocity epsilon time))
      (-2 * Real.exp (-y / epsilon) * Real.sin (time - y / epsilon) / epsilon ^ 2) y := by
  have derivative : deriv (velocity epsilon time) = gradient epsilon time :=
    funext fun y => (velocity_has_actual_normal_derivative epsilon time y).deriv
  rw [derivative]
  have phase := (hasDerivAt_const y time).sub ((hasDerivAt_id' y).div_const epsilon)
  have amplitude := ((hasDerivAt_id' y).neg.div_const epsilon).exp
  convert (amplitude.mul (phase.sin.sub phase.cos)).div_const epsilon using 1
  dsimp [gradient]
  ring

theorem actual_fields_are_regular (epsilon time x y : Real) :
    (layer epsilon).RegularAt time x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [FieldRegularAt, layer, dx, dy, deriv_const]
    exact ⟨(velocity_has_actual_time_derivative epsilon time y).differentiableAt,
      by fun_prop, (velocity_has_actual_normal_derivative epsilon time y).differentiableAt,
      by fun_prop, (velocity_has_actual_second_normal_derivative epsilon time y).differentiableAt⟩
  · simp only [FieldRegularAt, layer, dx, dy, deriv_const]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  · dsimp [layer]; fun_prop
  · dsimp [layer]; fun_prop
  · dsimp [layer]; fun_prop

theorem actual_family_solves_full_viscous_balances
    {epsilon : Real} (positive : 0 < epsilon) (time x y : Real) :
    (layer epsilon).FullPlanarFlowAt time x y := by
  refine ⟨by norm_num [layer], by dsimp [layer]; positivity,
    actual_fields_are_regular epsilon time x y, ?_, ?_, ?_⟩
  · simp only [Data.fullTangentialResidual, Data.tangentialAcceleration,
      layer, dt, dx, dy, dxx, dyy, deriv_const,
      (velocity_has_actual_time_derivative epsilon time y).deriv,
      (velocity_has_actual_normal_derivative epsilon time y).deriv,
      (velocity_has_actual_second_normal_derivative epsilon time y).deriv]
    field_simp
    ring
  · simp [Data.fullNormalResidual, Data.normalMechanicalResidual,
      Data.normalAcceleration, layer, dt, dx, dy, dxx, dyy]
  · simp [Data.continuityResidual, layer, dx, dy]

theorem wall_and_outer_data_are_independent_of_viscosity (epsilon time x : Real) :
    (layer epsilon).tangential time x 0 = Real.cos time ∧
      (layer epsilon).normal time x 0 = 0 ∧
      (layer epsilon).outerTangential time x = 0 ∧
      (layer epsilon).outerPressure time x = 0 := by
  simp [layer, velocity]

theorem the_actual_flow_is_time_periodic (epsilon time x y : Real) :
    (layer epsilon).tangential (time + 2 * Real.pi) x y =
      (layer epsilon).tangential time x y := by
  have phase : time + 2 * Real.pi - y / epsilon = (time - y / epsilon) + 2 * Real.pi := by ring
  simp [layer, velocity, phase, Real.cos_add_two_pi]

theorem velocity_is_bounded_by_the_actual_decay_envelope (epsilon time y : Real) :
    |velocity epsilon time y| ≤ Real.exp (-y / epsilon) := by
  rw [velocity, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (time - y / epsilon))
    (Real.exp_pos (-y / epsilon)).le

theorem the_actual_outer_boundary_condition_holds
    {epsilon : Real} (positive : 0 < epsilon) (time : Real) :
    Tendsto (velocity epsilon time) atTop (𝓝 0) := by
  have diverges : Tendsto (fun y : Real => -y / epsilon) atTop atBot := by
    simpa [div_eq_mul_inv, mul_comm] using
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (inv_pos.mpr positive))
  apply squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp diverges)
  exact Eventually.of_forall fun y => by
    simpa only [Real.norm_eq_abs] using velocity_is_bounded_by_the_actual_decay_envelope epsilon time y

theorem viscosity_tends_to_zero :
    Tendsto (fun epsilon => (layer epsilon).viscosity) (𝓝[>] 0) (𝓝 0) := by
  simpa [layer] using (tendsto_nhdsWithin_of_tendsto_nhds
    ((tendsto_id.pow 2).div_const 2) :
      Tendsto (fun epsilon : Real => epsilon ^ 2 / 2) (𝓝[>] 0) (𝓝 ((0 : Real) ^ 2 / 2)))

theorem outer_velocity_is_recovered_at_each_positive_point
    (time : Real) {y : Real} (positive : 0 < y) :
    Tendsto (fun epsilon => velocity epsilon time y) (𝓝[>] 0) (𝓝 0) := by
  have diverges : Tendsto (fun epsilon : Real => -y / epsilon) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos positive)
  apply squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp diverges)
  exact Eventually.of_forall fun epsilon => by
    simpa only [Real.norm_eq_abs] using velocity_is_bounded_by_the_actual_decay_envelope epsilon time y

theorem outer_velocity_is_recovered_uniformly_away_from_wall
    (time : Real) {distance : Real} (away : 0 < distance) :
    TendstoUniformlyOn (fun epsilon y => velocity epsilon time y) (fun _ => 0)
      (𝓝[>] 0) (Ici distance) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro tolerance positiveTolerance
  have diverges : Tendsto (fun epsilon : Real => -distance / epsilon) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos away)
  have small := (Real.tendsto_exp_atBot.comp diverges).eventually (gt_mem_nhds positiveTolerance)
  filter_upwards [self_mem_nhdsWithin, small] with epsilon positive bound
  intro y member
  rw [Real.dist_eq, zero_sub, abs_neg]
  apply lt_of_le_of_lt (velocity_is_bounded_by_the_actual_decay_envelope epsilon time y)
  exact lt_of_le_of_lt
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg member) positive.le)) bound

theorem a_moving_interior_point_retains_nonzero_velocity
    {epsilon : Real} (positive : 0 < epsilon) :
    velocity epsilon 1 epsilon = Real.exp (-1) := by
  simp [velocity, neg_div, div_self positive.ne']

theorem no_uniform_outer_limit_on_the_positive_half_line :
    ¬TendstoUniformlyOn (fun epsilon y => velocity epsilon 1 y) (fun _ => 0)
      (𝓝[>] 0) (Ioi 0) := by
  intro uniform
  have close := (Metric.tendstoUniformlyOn_iff.mp uniform) (Real.exp (-1)) (Real.exp_pos _)
  have eventuallyPositive : ∀ᶠ epsilon : Real in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
  obtain ⟨epsilon, positive, estimate⟩ := (eventuallyPositive.and close).exists
  have impossible := estimate epsilon positive
  rw [Real.dist_eq, zero_sub, abs_neg,
    a_moving_interior_point_retains_nonzero_velocity positive, abs_of_pos (Real.exp_pos _)] at impossible
  exact lt_irrefl _ impossible

theorem library_retained_equation_is_exact
    {epsilon : Real} (positive : 0 < epsilon) (time x y : Real) :
    (layer epsilon).retainedTangentialResidual time x y = 0 := by
  rw [(layer epsilon).full_and_retained_residuals_differ_by_actual_discarded_terms,
    (actual_family_solves_full_viscous_balances positive time x y).2.2.2.1]
  simp [layer, dxx, dx]

theorem an_interior_viscous_term_stays_nonzero
    {epsilon : Real} (positive : 0 < epsilon) :
    (layer epsilon).viscosity * dyy (layer epsilon).tangential (1 + Real.pi / 2) 0 epsilon =
      -Real.exp (-1) := by
  simp only [layer, dyy, dy,
    (velocity_has_actual_second_normal_derivative epsilon (1 + Real.pi / 2) epsilon).deriv,
    neg_div, div_self positive.ne']
  have phase : 1 + Real.pi / 2 - 1 = Real.pi / 2 := by ring
  rw [phase, Real.sin_pi_div_two]
  field_simp

theorem library_recognizes_actual_inner_viscous_balance
    {epsilon : Real} (positive : 0 < epsilon) :
    (layer epsilon).NonvacuousControlledReductionAt (1 + Real.pi / 2) 0 epsilon 0 := by
  have active : (layer epsilon).viscosity *
      dyy (layer epsilon).tangential (1 + Real.pi / 2) 0 epsilon ≠ 0 := by
    rw [an_interior_viscous_term_stays_nonzero positive]
    exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  simpa using (layer epsilon).primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
    (actual_family_solves_full_viscous_balances positive (1 + Real.pi / 2) 0 epsilon)
    active (by simp [layer, dxx, dx] : |dxx (layer epsilon).tangential (1 + Real.pi / 2) 0 epsilon| ≤ 0)
    (by simp [layer, dx] : |dx (layer epsilon).pressure (1 + Real.pi / 2) 0 epsilon -
      deriv ((layer epsilon).outerPressure (1 + Real.pi / 2)) 0| ≤ 0)

theorem actual_wall_shear_has_a_vanishing_prefactor
    {epsilon : Real} (positive : 0 < epsilon) (time : Real) :
    (layer epsilon).viscosity * deriv (velocity epsilon time) 0 =
      epsilon / 2 * (Real.sin time - Real.cos time) := by
  rw [(velocity_has_actual_normal_derivative epsilon time 0).deriv]
  simp only [layer, gradient, neg_zero, zero_div, Real.exp_zero, sub_zero, one_mul]
  field_simp

theorem wall_shear_vanishes_while_inner_viscous_acceleration_remains
    (time : Real) :
    Tendsto (fun epsilon => (layer epsilon).viscosity * deriv (velocity epsilon time) 0)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ epsilon : Real, 0 < epsilon →
      (layer epsilon).viscosity * dyy (layer epsilon).tangential (1 + Real.pi / 2) 0 epsilon =
        -Real.exp (-1)) := by
  refine ⟨?_, fun _ positive => an_interior_viscous_term_stays_nonzero positive⟩
  have linear : Tendsto (fun epsilon : Real => epsilon / 2 * (Real.sin time - Real.cos time))
      (𝓝[>] 0) (𝓝 0) := by
    have identity : Tendsto (fun epsilon : Real => epsilon) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (identity.div_const 2).mul_const (Real.sin time - Real.cos time)
  apply linear.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon positive
  exact (actual_wall_shear_has_a_vanishing_prefactor positive time).symm

theorem deleting_time_acceleration_breaks_the_inner_balance
    {epsilon : Real} (positive : 0 < epsilon) :
    (layer epsilon).retainedTangentialResidual (1 + Real.pi / 2) 0 epsilon = 0 ∧
      (layer epsilon).steadyTangentialResidual (1 + Real.pi / 2) 0 epsilon = Real.exp (-1) := by
  have retained := library_retained_equation_is_exact positive (1 + Real.pi / 2) 0 epsilon
  have timeDerivative : dt (layer epsilon).tangential (1 + Real.pi / 2) 0 epsilon = -Real.exp (-1) := by
    rw [dt]
    change deriv (fun time => velocity epsilon time epsilon) (1 + Real.pi / 2) = -Real.exp (-1)
    rw [(velocity_has_actual_time_derivative epsilon (1 + Real.pi / 2) epsilon).deriv]
    have phase : 1 + Real.pi / 2 - 1 = Real.pi / 2 := by ring
    simp [neg_div, div_self positive.ne', phase]
  have split := (layer epsilon).retained_equation_keeps_the_actual_time_acceleration
    (1 + Real.pi / 2) 0 epsilon
  rw [retained, timeDerivative] at split
  change 0 = (layer epsilon).steadyTangentialResidual (1 + Real.pi / 2) 0 epsilon +
    1 * -Real.exp (-1) at split
  exact ⟨retained, by linarith⟩

/-- Exact residuals and fixed boundary forcing still do not assert uniform
convergence across a shrinking layer. No fixed initial data are specified. -/
theorem exact_equations_and_fixed_wall_data_do_not_supply_a_uniform_outer_limit :
    (∀ epsilon : Real, 0 < epsilon → ∀ time x y,
      (layer epsilon).FullPlanarFlowAt time x y ∧
        (layer epsilon).retainedTangentialResidual time x y = 0) ∧
    (∀ epsilon time x, (layer epsilon).tangential time x 0 = Real.cos time ∧
      (layer epsilon).normal time x 0 = 0) ∧
    Tendsto (fun epsilon => (layer epsilon).viscosity) (𝓝[>] 0) (𝓝 0) ∧
    (∀ time y, 0 < y → Tendsto (fun epsilon => velocity epsilon time y) (𝓝[>] 0) (𝓝 0)) ∧
    ¬TendstoUniformlyOn (fun epsilon y => velocity epsilon 1 y) (fun _ => 0)
      (𝓝[>] 0) (Ioi 0) := by
  exact ⟨fun _ positive time x y => ⟨actual_family_solves_full_viscous_balances positive time x y,
      library_retained_equation_is_exact positive time x y⟩,
    fun epsilon time x => ⟨(wall_and_outer_data_are_independent_of_viscosity epsilon time x).1,
      (wall_and_outer_data_are_independent_of_viscosity epsilon time x).2.1⟩,
    viscosity_tends_to_zero, fun time _ positive => outer_velocity_is_recovered_at_each_positive_point time positive,
    no_uniform_outer_limit_on_the_positive_half_line⟩

end
end PhysicsLogicConsumer.ImpermeableLayer
