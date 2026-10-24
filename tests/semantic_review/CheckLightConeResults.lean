import PhysicsLogicConsumer.LightConePropagation

open PhysicsLogicConsumer.LightConePropagation

example : ∀ (signals : Event → Event → Prop),
    (∀ source target, signals source target → |target.2 - source.2| ≤ target.1 - source.1) →
    ∀ source target, |target.1 - source.1| < |target.2 - source.2| → ¬signals source target :=
  the_library_excludes_spacelike_signals_under_the_explicit_speed_bound

example : (cone light).NonvacuousNoSuperluminalSignalling := the_library_excludes_spacelike_light_signals
example : ∀ (s : Event → Event → Prop) (p q : Event),
    (cone s).causallyReachable p q ↔ 0 ≤ q.1 - p.1 ∧ 0 ≤ interval (q - p) :=
  future_cone_iff_time_orientation_and_interval
example : interval (-1, 0) = 1 ∧ ¬(cone light).causallyReachable (0, 0) (-1, 0) ∧
    (cone light).causallyReachable (-1, 0) (0, 0) := a_nonnegative_interval_does_not_choose_the_future_cone
example : interval (-1, 1) = 0 ∧ ¬light (0, 0) (-1, 1) ∧ light (-1, 1) (0, 0) :=
  a_null_interval_does_not_choose_the_light_signal_direction
example : (cone light).NonvacuousFinitePropagation ∧
    (cone light).NonvacuousSpacelikeExcludesCausalReach := the_light_cone_has_actual_signals_and_spacelike_pairs
example : unrestrictedFuture.NonvacuousFinitePropagation ∧
    ∀ bound : Real, 0 < bound → ∃ p q : Event,
      unrestrictedFuture.signalPossible p q ∧ bound * (q.1 - p.1) < |q.2 - p.2| :=
  relation_respecting_signals_can_have_no_finite_numerical_speed_bound
example : unrestrictedFuture.spacelike (0, 0) (1, 2) ∧
    unrestrictedFuture.signalPossible (0, 0) (1, 2) ∧ ¬unrestrictedFuture.SpacelikeExcludesCausalReach :=
  the_unbounded_signal_relation_violates_metric_causal_exclusion
example : ∀ (b g : Real), g ^ 2 * (1 - b ^ 2) = 1 → ∀ p : Event,
    interval (boost b g p) = interval p := lorentz_boost_preserves_the_interval
example : ∀ (b g : Real), |b| < 1 → 0 < g → ∀ p : Event,
    0 < p.1 → |p.2| ≤ p.1 → 0 < (boost b g p).1 := an_orthochronous_boost_preserves_future_order
example : (∀ p, interval (boost 0 (-1) p) = interval p) ∧
    (0 : Real) < ((1, 0) : Event).1 ∧ (boost 0 (-1) (1, 0)).1 < 0 :=
  interval_preservation_alone_does_not_preserve_future_order
example : |(3 / 5 : Real)| < 1 ∧ (0 : Real) < 5 / 4 ∧
    (5 / 4 : Real) ^ 2 * (1 - (3 / 5 : Real) ^ 2) = 1 ∧
    interval (1, 2) = -3 ∧ (boost (3 / 5) (5 / 4) (1, 2)).1 = -1 / 4 ∧
    interval (5, 3) = 16 ∧ (boost (3 / 5) (5 / 4) (5, 3)).1 = 4 :=
  a_physical_boost_reverses_spacelike_but_not_timelike_order

#print axioms the_library_excludes_spacelike_signals_under_the_explicit_speed_bound
