import PhysicsLogicConsumer.PlasmaPhysics

open PhysicsLogicConsumer.PlasmaPhysics PhysicsLogicConsumer.PhaseMixingRecovery
open PhysicsLogic.Framework.ElectrostaticKinetic MeasureTheory Filter
open scoped Topology

example : ∀ (epsilon : Real), 0 < epsilon →
    ∃ turn : Real, 0 < turn ∧
      (∀ elapsed position, (reversedPair turn).NonvacuousVlasovPoissonAt elapsed position) ∧
      (∀ position, |(∫ velocity : Real, afterVelocityReversal turn 0 position velocity) - 1| < epsilon) ∧
      (∀ position velocity, afterVelocityReversal turn turn position velocity =
        phaseSpaceDensity 0 position velocity) ∧
      |(∫ velocity : Real, afterVelocityReversal turn turn 0 velocity) - 1| = 1 / 2 :=
  arbitrarily_small_density_contrast_allows_later_exact_recovery

example : ∀ (turn v : Real),
    freeStreamingAmplitude (2 * Real.pi) (fun w => mode turn (-w)) turn v =
      (velocityProfile v : Complex) := the_library_refocuses_the_velocity_mode
example (turn x v : Real) :
    afterVelocityReversal turn 0 x v = phaseSpaceDensity turn x (-v) :=
  the_operation_reverses_velocity_at_the_switch turn x v
example (turn elapsed x : Real) :
    (reversedPair turn).NonvacuousVlasovPoissonAt elapsed x :=
  the_reversed_pair_is_a_self_consistent_collisionless_solution turn elapsed x
example (turn elapsed x : Real) :
    (∫ v : Real, afterVelocityReversal turn elapsed x v) =
      1 + (1 / 2 : Real) * Real.exp (-Real.pi * (elapsed - turn) ^ 2) *
        Real.cos (2 * Real.pi * x) :=
  the_reversed_readout_is_the_actual_velocity_integral turn elapsed x
example (turn x v : Real) :
    afterVelocityReversal turn turn x v = phaseSpaceDensity 0 x v :=
  forward_evolution_recovers_the_complete_initial_density turn x v
example (time x : Real) :
    |(∫ v : Real, phaseSpaceDensity time x v) - 1| ≤ Real.exp (-Real.pi * time ^ 2) :=
  number_density_contrast_has_a_uniform_gaussian_bound time x
example (time : Real) :
    (∫ v : Real, mode time v) = (Real.exp (-Real.pi * time ^ 2) : Complex) :=
  mode_velocity_integral time
example : ∀ (time : Real), ¬fixedIonProbe.PoissonAt time := fixed_ion_probe_fails_poisson
example :
    (∀ time position, neutralPair.NonvacuousVlasovPoissonAt time position) ∧
    (∫ velocity : Real, phaseSpaceDensity 0 0 velocity) = 3 / 2 ∧
    (∀ position, Tendsto (fun time => ∫ velocity : Real, phaseSpaceDensity time position velocity)
      atTop (nhds 1)) ∧
    (∀ velocity, ¬Tendsto (fun time => mode time velocity) atTop (nhds 0)) ∧
    (∀ time, freeStreamingAmplitude (2 * Real.pi) (mode time) (-time) =
      (fun velocity => (velocityProfile velocity : Complex))) :=
  self_consistent_phase_mixing_is_not_microscopic_decay

#print axioms arbitrarily_small_density_contrast_allows_later_exact_recovery
