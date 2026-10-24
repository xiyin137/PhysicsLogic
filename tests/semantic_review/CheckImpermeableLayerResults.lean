import PhysicsLogicConsumer.ImpermeableLayer

open PhysicsLogicConsumer.ImpermeableLayer Filter Set
open scoped Topology

example : (∀ epsilon : Real, 0 < epsilon → ∀ time x y,
    (layer epsilon).FullPlanarFlowAt time x y ∧
      (layer epsilon).retainedTangentialResidual time x y = 0) ∧
    (∀ epsilon time x, (layer epsilon).tangential time x 0 = Real.cos time ∧
      (layer epsilon).normal time x 0 = 0) ∧
    Tendsto (fun epsilon => (layer epsilon).viscosity) (𝓝[>] 0) (𝓝 0) ∧
    (∀ time y, 0 < y → Tendsto (fun epsilon => velocity epsilon time y) (𝓝[>] 0) (𝓝 0)) ∧
    ¬TendstoUniformlyOn (fun epsilon y => velocity epsilon 1 y) (fun _ => 0) (𝓝[>] 0) (Ioi 0) :=
  exact_equations_and_fixed_wall_data_do_not_supply_a_uniform_outer_limit

example : ∀ epsilon time x,
    (layer epsilon).tangential time x 0 = Real.cos time ∧
      (layer epsilon).normal time x 0 = 0 ∧ (layer epsilon).outerTangential time x = 0 ∧
      (layer epsilon).outerPressure time x = 0 :=
  wall_and_outer_data_are_independent_of_viscosity

example : ∀ epsilon time x y,
    (layer epsilon).tangential (time + 2 * Real.pi) x y = (layer epsilon).tangential time x y :=
  the_actual_flow_is_time_periodic

example : ∀ {epsilon : Real}, 0 < epsilon → ∀ time,
    Tendsto (velocity epsilon time) atTop (𝓝 0) :=
  the_actual_outer_boundary_condition_holds

example : ∀ epsilon time y, HasDerivAt (velocity epsilon time) (gradient epsilon time y) y :=
  velocity_has_actual_normal_derivative

example : ∀ epsilon time y, HasDerivAt (deriv (velocity epsilon time))
    (-2 * Real.exp (-y / epsilon) * Real.sin (time - y / epsilon) / epsilon ^ 2) y :=
  velocity_has_actual_second_normal_derivative

example : ∀ {epsilon : Real}, 0 < epsilon →
    (layer epsilon).NonvacuousControlledReductionAt (1 + Real.pi / 2) 0 epsilon 0 :=
  library_recognizes_actual_inner_viscous_balance

example : ∀ {epsilon : Real}, 0 < epsilon →
    (layer epsilon).retainedTangentialResidual (1 + Real.pi / 2) 0 epsilon = 0 ∧
      (layer epsilon).steadyTangentialResidual (1 + Real.pi / 2) 0 epsilon = Real.exp (-1) :=
  deleting_time_acceleration_breaks_the_inner_balance

example : Tendsto (fun epsilon => (layer epsilon).viscosity) (𝓝[>] 0) (𝓝 0) :=
  viscosity_tends_to_zero

example : ∀ time {y : Real}, 0 < y →
    Tendsto (fun epsilon => velocity epsilon time y) (𝓝[>] 0) (𝓝 0) :=
  outer_velocity_is_recovered_at_each_positive_point

example : ∀ time {distance : Real}, 0 < distance →
    TendstoUniformlyOn (fun epsilon y => velocity epsilon time y) (fun _ => 0)
      (𝓝[>] 0) (Ici distance) :=
  outer_velocity_is_recovered_uniformly_away_from_wall

example : ∀ {epsilon : Real}, 0 < epsilon → velocity epsilon 1 epsilon = Real.exp (-1) :=
  a_moving_interior_point_retains_nonzero_velocity

example : ∀ time, Tendsto (fun epsilon => (layer epsilon).viscosity * deriv (velocity epsilon time) 0)
    (𝓝[>] 0) (𝓝 0) ∧
    (∀ epsilon : Real, 0 < epsilon →
      (layer epsilon).viscosity *
        PhysicsLogic.Framework.BoundaryLayerFieldReduction.dyy (layer epsilon).tangential
          (1 + Real.pi / 2) 0 epsilon = -Real.exp (-1)) :=
  wall_shear_vanishes_while_inner_viscous_acceleration_remains

#print axioms exact_equations_and_fixed_wall_data_do_not_supply_a_uniform_outer_limit
