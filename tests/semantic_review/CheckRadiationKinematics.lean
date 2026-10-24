import PhysicsLogic.Papers.Guth1981.RadiationHorizon

open PhysicsLogic.Papers.Guth1981.RadiationHorizon

example : forall (normalization time : Real), 0 < normalization -> 0 < time ->
    HasDerivAt (conformalTime normalization) (scaleFactor normalization time)⁻¹ time :=
  radiation_conformal_time_has_inverse_scale_derivative

example : forall (normalization time : Real), 0 < normalization -> 0 < time ->
    HasDerivAt (scaleFactor normalization) (normalization / (2 * Real.sqrt time)) time /\
      (deriv (scaleFactor normalization) time / scaleFactor normalization time)⁻¹ =
        physicalHorizon normalization time /\ physicalHorizon normalization time = 2 * time :=
  the_radiation_hubble_length_equals_its_particle_horizon

example : forall (normalization emission reception : Real),
    0 < normalization -> 0 < emission -> emission < reception ->
    let position := fun instant : Real => conformalTime normalization reception - instant
    CausalOn position (conformalTime normalization emission) (conformalTime normalization reception) /\
      SignalFrom normalization emission reception (position (conformalTime normalization emission)) /\
      position (conformalTime normalization reception) = 0 :=
  an_explicit_incoming_null_ray_is_causal_and_arrives

example : forall (normalization time reception : Real),
    0 < normalization -> 0 < time -> time < reception ->
    HasDerivAt (fun instant => conformalTime normalization reception - conformalTime normalization instant)
      (-(scaleFactor normalization time)⁻¹) time /\
    scaleFactor normalization time *
      deriv (fun instant => conformalTime normalization reception - conformalTime normalization instant) time = -1 /\
    HasDerivAt (fun instant => scaleFactor normalization instant *
        (conformalTime normalization reception - conformalTime normalization instant))
      (Real.sqrt reception / Real.sqrt time - 2) time /\
    Real.sqrt reception / Real.sqrt time - 2 =
      (deriv (scaleFactor normalization) time / scaleFactor normalization time) *
        (scaleFactor normalization time *
          (conformalTime normalization reception - conformalTime normalization time)) - 1 :=
  the_incoming_null_ray_has_distinct_local_and_proper_distance_rates

#print axioms radiation_conformal_time_has_inverse_scale_derivative
#print axioms the_radiation_hubble_length_equals_its_particle_horizon
#print axioms an_explicit_incoming_null_ray_is_causal_and_arrives
#print axioms the_incoming_null_ray_has_distinct_local_and_proper_distance_rates
