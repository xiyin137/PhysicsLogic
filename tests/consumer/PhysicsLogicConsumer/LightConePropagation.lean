import PhysicsLogic.Paradigm.CausalLocality
import PhysicsLogic.Philosophy.Covariance
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
An independent 1+1 dimensional Minkowski diagnostic. Coordinates are (ct, x),
in the same length units, so the light-cone slope is one. A signal relation is
an explicit additional physical input, not a consequence of a quadratic form.
This tests selected flat-spacetime geometry, not curved-spacetime global
causality, Bell factorization, or a dynamical construction of signalling devices.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogicConsumer.LightConePropagation

open PhysicsLogic.Paradigm.CausalLocality

abbrev Event := Real × Real

def interval (displacement : Event) : Real :=
  displacement.1 ^ 2 - displacement.2 ^ 2

def boost (beta gamma : Real) (event : Event) : Event :=
  (gamma * (event.1 - beta * event.2), gamma * (event.2 - beta * event.1))

def cone (signals : Event → Event → Prop) : PropagationContext Event where
  spacelike := fun source target => |target.1 - source.1| < |target.2 - source.2|
  causallyReachable := fun source target => |target.2 - source.2| ≤ target.1 - source.1
  signalPossible := signals

def light (source target : Event) : Prop :=
  0 < target.1 - source.1 ∧ |target.2 - source.2| = target.1 - source.1

/-- A countermodel to interpreting an arbitrary reach relation as a fixed
speed bound: all later events can be reached, at unbounded spatial speed. -/
def unrestrictedFuture : PropagationContext Event where
  spacelike := (cone light).spacelike
  causallyReachable := fun source target => source.1 < target.1
  signalPossible := fun source target => source.1 < target.1

theorem future_cone_iff_time_orientation_and_interval
    (signals : Event → Event → Prop) (source target : Event) :
    (cone signals).causallyReachable source target ↔
      0 ≤ target.1 - source.1 ∧ 0 ≤ interval (target - source) := by
  change |target.2 - source.2| ≤ target.1 - source.1 ↔
    0 ≤ target.1 - source.1 ∧
      0 ≤ (target.1 - source.1) ^ 2 - (target.2 - source.2) ^ 2
  constructor
  · intro h
    have nonnegative := (abs_nonneg (target.2 - source.2)).trans h
    have squared := mul_self_le_mul_self (abs_nonneg (target.2 - source.2)) h
    rw [← sq, sq_abs] at squared
    exact ⟨nonnegative, by nlinarith⟩
  · rintro ⟨nonnegative, squared⟩
    have : (target.2 - source.2) ^ 2 ≤ (target.1 - source.1) ^ 2 := by linarith
    exact (sq_le_sq₀ (abs_nonneg _) nonnegative).mp (by simpa using this)

theorem metric_spacelike_separation_excludes_future_reach
    (signals : Event → Event → Prop) : (cone signals).SpacelikeExcludesCausalReach := by
  intro source target spacelike reachable
  exact (not_lt_of_ge (reachable.trans (le_abs_self _))) spacelike

theorem the_light_cone_has_actual_signals_and_spacelike_pairs :
    (cone light).NonvacuousFinitePropagation ∧
      (cone light).NonvacuousSpacelikeExcludesCausalReach := by
  refine ⟨⟨?_, ⟨(0, 0), (1, 1), by norm_num [cone, light]⟩⟩,
    metric_spacelike_separation_excludes_future_reach light,
    ⟨(0, 0), (0, 1), by norm_num [PropagationContext.SpacelikeScopeInhabited,
      PropagationContext.toSignallingContext, SignallingContext.SpacelikeScopeInhabited, cone]⟩⟩
  intro source target signal
  exact signal.2.le

theorem the_library_excludes_spacelike_light_signals :
    (cone light).NonvacuousNoSuperluminalSignalling :=
  nonvacuous_propagation_and_causal_exclusion_forbid_spacelike_signals
    (cone light) the_light_cone_has_actual_signals_and_spacelike_pairs.1
    the_light_cone_has_actual_signals_and_spacelike_pairs.2

theorem calibrated_signal_propagation_is_exactly_the_future_speed_bound
    (signals : Event → Event → Prop) :
    (cone signals).FinitePropagation ↔
      ∀ source target, signals source target →
        |target.2 - source.2| ≤ target.1 - source.1 := Iff.rfl

theorem the_library_excludes_spacelike_signals_under_the_explicit_speed_bound
    (signals : Event → Event → Prop)
    (bounded : ∀ source target, signals source target →
      |target.2 - source.2| ≤ target.1 - source.1)
    (source target : Event)
    (spacelike : |target.1 - source.1| < |target.2 - source.2|) :
    ¬signals source target :=
  finite_propagation_and_causal_exclusion_forbid_spacelike_signals
    (cone signals) bounded (metric_spacelike_separation_excludes_future_reach signals)
    source target spacelike

theorem a_nonnegative_interval_does_not_choose_the_future_cone :
    interval (-1, 0) = 1 ∧ ¬(cone light).causallyReachable (0, 0) (-1, 0) ∧
      (cone light).causallyReachable (-1, 0) (0, 0) := by
  norm_num [interval, cone]
  rfl

theorem a_null_interval_does_not_choose_the_light_signal_direction :
    interval (-1, 1) = 0 ∧ ¬light (0, 0) (-1, 1) ∧ light (-1, 1) (0, 0) := by
  norm_num [interval, light]
  rfl

theorem relation_respecting_signals_can_have_no_finite_numerical_speed_bound :
    unrestrictedFuture.NonvacuousFinitePropagation ∧
      ∀ bound : Real, 0 < bound → ∃ source target : Event,
        unrestrictedFuture.signalPossible source target ∧
          bound * (target.1 - source.1) < |target.2 - source.2| := by
  refine ⟨⟨fun _ _ signal => signal,
    ⟨(0, 0), (1, 0), by norm_num [unrestrictedFuture]⟩⟩, ?_⟩
  intro bound positive
  refine ⟨(0, 0), (1, bound + 1), by norm_num [unrestrictedFuture], ?_⟩
  simp only [sub_zero, mul_one]
  rw [abs_of_pos (by linarith : 0 < bound + 1)]
  linarith

theorem the_unbounded_signal_relation_violates_metric_causal_exclusion :
    unrestrictedFuture.spacelike (0, 0) (1, 2) ∧
      unrestrictedFuture.signalPossible (0, 0) (1, 2) ∧
      ¬unrestrictedFuture.SpacelikeExcludesCausalReach := by
  refine ⟨by norm_num [unrestrictedFuture, cone],
    by norm_num [unrestrictedFuture], ?_⟩
  intro exclusion
  exact exclusion (0, 0) (1, 2) (by norm_num [unrestrictedFuture, cone])
    (by norm_num [unrestrictedFuture])

theorem lorentz_boost_preserves_the_interval (beta gamma : Real)
    (normalized : gamma ^ 2 * (1 - beta ^ 2) = 1) (event : Event) :
    interval (boost beta gamma event) = interval event := by
  have identity : interval (boost beta gamma event) =
      gamma ^ 2 * (1 - beta ^ 2) * interval event := by
    simp only [interval, boost]
    ring
  rw [identity, normalized, one_mul]

theorem an_orthochronous_boost_preserves_future_order (beta gamma : Real)
    (subluminal : |beta| < 1) (oriented : 0 < gamma) (event : Event)
    (future : 0 < event.1) (causal : |event.2| ≤ event.1) :
    0 < (boost beta gamma event).1 := by
  have upper : beta * event.2 ≤ |beta| * |event.2| := by
    simpa only [abs_mul] using le_abs_self (beta * event.2)
  have bounded := mul_le_mul_of_nonneg_left causal (abs_nonneg beta)
  have strict : |beta| * event.1 < event.1 := by nlinarith
  change 0 < gamma * (event.1 - beta * event.2)
  nlinarith

theorem interval_preservation_alone_does_not_preserve_future_order :
    (∀ event, interval (boost 0 (-1) event) = interval event) ∧
      (0 : Real) < ((1, 0) : Event).1 ∧ (boost 0 (-1) (1, 0)).1 < 0 := by
  refine ⟨lorentz_boost_preserves_the_interval 0 (-1) (by norm_num), ?_, ?_⟩
  · norm_num
  · norm_num [boost]

theorem a_physical_boost_reverses_spacelike_but_not_timelike_order :
    |(3 / 5 : Real)| < 1 ∧ (0 : Real) < 5 / 4 ∧
      (5 / 4 : Real) ^ 2 * (1 - (3 / 5 : Real) ^ 2) = 1 ∧
      interval (1, 2) = -3 ∧ (boost (3 / 5) (5 / 4) (1, 2)).1 = -1 / 4 ∧
      interval (5, 3) = 16 ∧ (boost (3 / 5) (5 / 4) (5, 3)).1 = 4 := by
  norm_num [interval, boost]
  exact ⟨rfl, rfl⟩

namespace Redescription

open PhysicsLogic.Philosophy.Covariance

/-!
Two inertial charts share an origin. Events are identified by their (ct,x)
coordinates in the reference chart; this fixes an interpretation, not a
preferred frame of nature. The other chart uses beta=3/5 and gamma=5/4.
The comparison applies the same numerical map either in the changed chart
(passive) or in the unchanged chart (active). Only the fixed-interval constraint
is tested, not covariance of a full dynamical theory or gauge equivalence.
-/

structure Description where
  chart : Bool
  coordinate : Event

def coordinates (chart : Bool) (event : Event) : Event :=
  if chart then boost (3 / 5) (5 / 4) event else event

def decodedEvent (description : Description) : Event :=
  if description.chart then boost (-3 / 5) (5 / 4) description.coordinate
  else description.coordinate

def comparison (targetChart : Bool) : RedescriptionContext Description Unit where
  admissibleReexpression := fun _ => True
  reexpresses := fun _ first second =>
    first.chart = false ∧ second.chart = targetChart ∧
      second.coordinate = boost (3 / 5) (5 / 4) first.coordinate

def intervalCovariance (targetChart : Bool) :
    LawCovarianceContext Description Unit Real where
  toRedescriptionContext := comparison targetChart
  lawSatisfied := fun squaredInterval description =>
    interval description.coordinate = squaredInterval

def eventInterpretation (targetChart : Bool) :
    PhysicalRedescriptionContext Description Unit Event where
  toRedescriptionContext := comparison targetChart
  represents := fun description event =>
    description.coordinate = coordinates description.chart event

theorem decoded_coordinates (chart : Bool) (event : Event) :
    decodedEvent ⟨chart, coordinates chart event⟩ = event := by
  cases chart <;> simp only [decodedEvent, coordinates, Bool.false_eq_true, ↓reduceIte]
  ext <;> simp only [boost] <;> ring

theorem coordinates_decoded_event (description : Description) :
    coordinates description.chart (decodedEvent description) = description.coordinate := by
  rcases description with ⟨chart, coordinate⟩
  cases chart <;> simp only [decodedEvent, coordinates, Bool.false_eq_true, ↓reduceIte]
  ext <;> simp only [boost] <;> ring

theorem represents_iff_decoded_event (targetChart : Bool)
    (description : Description) (event : Event) :
    (eventInterpretation targetChart).represents description event ↔
      decodedEvent description = event := by
  change description.coordinate = coordinates description.chart event ↔ _
  constructor
  · intro represented
    have decoded := congrArg
      (fun value => decodedEvent ⟨description.chart, value⟩) represented
    simpa only [decoded_coordinates] using decoded
  · intro equal
    rw [← equal]
    exact (coordinates_decoded_event description).symm

theorem same_event_iff_equal_decoded_coordinates (targetChart : Bool)
    (first second : Description) :
    (eventInterpretation targetChart).SamePhysicalSituation first second ↔
      decodedEvent first = decodedEvent second :=
  same_physical_situation_iff_equal_decoded_situations
    (eventInterpretation targetChart) decodedEvent
    (represents_iff_decoded_event targetChart) first second

theorem the_fixed_boost_is_nonvacuously_covariant_in_either_chart
    (targetChart : Bool) (squaredInterval : Real) :
    (intervalCovariance targetChart).NonvacuousLawCovariant squaredInterval := by
  constructor
  · intro transformation first second _ relation
    change first.chart = false ∧ second.chart = targetChart ∧
      second.coordinate = boost (3 / 5) (5 / 4) first.coordinate at relation
    change interval first.coordinate = squaredInterval ↔
      interval second.coordinate = squaredInterval
    rw [relation.2.2,
      lorentz_boost_preserves_the_interval (3 / 5) (5 / 4) (by norm_num)]
  · exact ⟨(), ⟨false, (1, 0)⟩, ⟨targetChart, boost (3 / 5) (5 / 4) (1, 0)⟩,
      trivial, rfl, rfl, rfl⟩

theorem changing_the_chart_preserves_the_represented_event :
    (eventInterpretation true).InterpretationBridge := by
  intro transformation first second _ relation
  apply (same_event_iff_equal_decoded_coordinates true first second).mpr
  rcases first with ⟨firstChart, firstCoordinate⟩
  rcases second with ⟨secondChart, secondCoordinate⟩
  rcases relation with ⟨rfl, rfl, rfl⟩
  exact (decoded_coordinates true firstCoordinate).symm

theorem a_passive_boost_describes_the_same_event_with_different_coordinates :
    (eventInterpretation true).SamePhysicalSituation
      ⟨false, (1, 0)⟩ ⟨true, (5 / 4, -3 / 4)⟩ ∧
      ((1, 0) : Event) ≠ (5 / 4, -3 / 4) := by
  refine ⟨interpreted_reexpression_represents_same_physical_situation
    (eventInterpretation true) () _ _ trivial ?_
    changing_the_chart_preserves_the_represented_event, ?_⟩
  · norm_num [eventInterpretation, comparison, boost]
  · norm_num

theorem an_active_boost_preserves_the_future_interval_but_moves_the_event :
    (intervalCovariance false).NonvacuousLawCovariant 1 ∧
      (comparison false).reexpresses ()
        ⟨false, (1, 0)⟩ ⟨false, (5 / 4, -3 / 4)⟩ ∧
      interval (1, 0) = 1 ∧ interval (5 / 4, -3 / 4) = 1 ∧
      (cone light).causallyReachable (0, 0) (1, 0) ∧
      (cone light).causallyReachable (0, 0) (5 / 4, -3 / 4) ∧
      ¬(eventInterpretation false).SamePhysicalSituation
        ⟨false, (1, 0)⟩ ⟨false, (5 / 4, -3 / 4)⟩ := by
  refine ⟨the_fixed_boost_is_nonvacuously_covariant_in_either_chart false 1, ?_⟩
  rw [same_event_iff_equal_decoded_coordinates]
  norm_num [comparison, boost, interval, cone, decodedEvent]
  rfl

theorem the_interpretation_bridge_requires_changing_the_chart
    (targetChart : Bool) :
    (eventInterpretation targetChart).InterpretationBridge ↔ targetChart = true := by
  cases targetChart
  · constructor
    · intro bridge
      have moved := an_active_boost_preserves_the_future_interval_but_moves_the_event
      exact False.elim (moved.2.2.2.2.2.2 (bridge () _ _ trivial moved.2.1))
    · intro impossible
      cases impossible
  · exact ⟨fun _ => rfl, fun _ => changing_the_chart_preserves_the_represented_event⟩

end Redescription

end PhysicsLogicConsumer.LightConePropagation
