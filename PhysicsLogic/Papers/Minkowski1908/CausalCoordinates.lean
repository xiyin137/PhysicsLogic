import PhysicsLogic.Paradigm.CausalLocality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Section III of Minkowski's original Raum und Zeit, separate-print pp. 8-9.
One inertial coordinate system describes events by time and three Euclidean
spatial coordinates. This is a physical interpretation of the selected flat
spacetime relations, not a derivation of spacetime geometry from observations.
Light-signal availability is additional data: a calibrated signal is on the
future null cone, but a null-separated pair need not contain signalling devices.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.Minkowski1908.CausalCoordinates

open PhysicsLogic.Paradigm.CausalLocality

abbrev Space := EuclideanSpace Real (Fin 3)
abbrev Event := Real × Space

def interval (c : Real) (source target : Event) : Real :=
  c ^ 2 * (target.1 - source.1) ^ 2 - dist source.2 target.2 ^ 2

def FutureReach (c : Real) (source target : Event) : Prop :=
  dist source.2 target.2 ≤ c * (target.1 - source.1)

def FutureTimelike (c : Real) (source target : Event) : Prop :=
  dist source.2 target.2 < c * (target.1 - source.1)

def Spacelike (c : Real) (source target : Event) : Prop :=
  c * |target.1 - source.1| < dist source.2 target.2

def FutureNull (c : Real) (source target : Event) : Prop :=
  0 < target.1 - source.1 ∧ dist source.2 target.2 = c * (target.1 - source.1)

/-- A global Minkowski chart and the meaning of the three selected relations.
The implication for signals constrains propagation without asserting devices
or preparation at every geometrically allowed pair. -/
def Calibrates {Point : Type*} (context : PropagationContext Point)
    (coordinates : Point → Event) (c : Real) : Prop :=
  0 < c ∧ Function.Bijective coordinates ∧
    (∀ source target, context.spacelike source target ↔
      Spacelike c (coordinates source) (coordinates target)) ∧
    (∀ source target, context.causallyReachable source target ↔
      FutureReach c (coordinates source) (coordinates target)) ∧
    (∀ source target, context.signalPossible source target →
      FutureNull c (coordinates source) (coordinates target))

theorem future_reach_iff_oriented_nonnegative_interval (c : Real) (positive : 0 < c)
    (source target : Event) :
    FutureReach c source target ↔
      0 ≤ target.1 - source.1 ∧ 0 ≤ interval c source target := by
  unfold FutureReach interval
  constructor
  · intro bound
    have time : 0 ≤ target.1 - source.1 := by
      have := dist_nonneg (x := source.2) (y := target.2)
      nlinarith
    have square := mul_self_le_mul_self dist_nonneg bound
    exact ⟨time, by nlinarith⟩
  · rintro ⟨time, squared⟩
    have nonnegative : 0 ≤ c * (target.1 - source.1) := mul_nonneg positive.le time
    nlinarith [dist_nonneg (x := source.2) (y := target.2)]

theorem spacelike_iff_negative_interval (c : Real) (positive : 0 < c)
    (source target : Event) : Spacelike c source target ↔ interval c source target < 0 := by
  unfold Spacelike interval
  have nonnegative := mul_nonneg positive.le (abs_nonneg (target.1 - source.1))
  have squared : (c * |target.1 - source.1|) ^ 2 = c ^ 2 * (target.1 - source.1) ^ 2 := by
    rw [mul_pow, sq_abs]
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := source.2) (y := target.2)]

theorem future_timelike_iff_oriented_positive_interval (c : Real) (positive : 0 < c)
    (source target : Event) : FutureTimelike c source target ↔
      0 < target.1 - source.1 ∧ 0 < interval c source target := by
  unfold FutureTimelike interval
  constructor
  · intro bound
    have time : 0 < target.1 - source.1 := by
      nlinarith [dist_nonneg (x := source.2) (y := target.2)]
    have square := mul_self_lt_mul_self dist_nonneg bound
    exact ⟨time, by nlinarith⟩
  · rintro ⟨time, squared⟩
    have nonnegative := mul_nonneg positive.le time.le
    nlinarith [dist_nonneg (x := source.2) (y := target.2)]

theorem future_null_iff_oriented_zero_interval (c : Real) (positive : 0 < c)
    (source target : Event) : FutureNull c source target ↔
      0 < target.1 - source.1 ∧ interval c source target = 0 := by
  unfold FutureNull interval
  constructor
  · rintro ⟨future, distance⟩
    exact ⟨future, by rw [distance]; ring⟩
  · rintro ⟨future, zero⟩
    have nonnegative := mul_nonneg positive.le future.le
    exact ⟨future, by nlinarith [dist_nonneg (x := source.2) (y := target.2)]⟩

theorem future_null_has_future_reach (c : Real) (source target : Event)
    (light : FutureNull c source target) : FutureReach c source target := light.2.le

theorem future_timelike_excludes_direct_null_propagation (c : Real) (source target : Event)
    (timelike : FutureTimelike c source target) : ¬FutureNull c source target := by
  intro light
  exact (ne_of_lt timelike) light.2

theorem spacelike_excludes_future_reach (c : Real) (positive : 0 < c)
    (source target : Event) (separated : Spacelike c source target) :
    ¬FutureReach c source target := by
  intro reach
  have upper := mul_le_mul_of_nonneg_left (le_abs_self (target.1 - source.1)) positive.le
  exact (not_lt_of_ge (reach.trans upper)) separated

theorem calibrated_relations_respect_the_geometric_cone {Point : Type*}
    (context : PropagationContext Point) (coordinates : Point → Event) (c : Real)
    (calibrated : Calibrates context coordinates c) :
    context.FinitePropagation ∧ context.SpacelikeExcludesCausalReach := by
  obtain ⟨positive, _chart, separation, reach, light⟩ := calibrated
  constructor
  · intro source target signal
    exact (reach source target).mpr
      (future_null_has_future_reach c _ _ (light source target signal))
  · intro source target separated reachable
    exact spacelike_excludes_future_reach c positive _ _
      ((separation source target).mp separated) ((reach source target).mp reachable)

theorem calibrated_signals_cannot_cross_spacelike_separation {Point : Type*}
    (context : PropagationContext Point) (coordinates : Point → Event) (c : Real)
    (calibrated : Calibrates context coordinates c) : context.NoSuperluminalSignalling := by
  have laws := calibrated_relations_respect_the_geometric_cone context coordinates c calibrated
  exact finite_propagation_and_causal_exclusion_forbid_spacelike_signals context laws.1 laws.2

theorem every_calibrated_signal_has_positive_time_and_the_actual_light_speed {Point : Type*}
    (context : PropagationContext Point) (coordinates : Point → Event) (c : Real)
    (calibrated : Calibrates context coordinates c) (source target : Point)
    (signal : context.signalPossible source target) :
    0 < (coordinates target).1 - (coordinates source).1 ∧
      dist (coordinates source).2 (coordinates target).2 /
        ((coordinates target).1 - (coordinates source).1) = c := by
  have light := calibrated.2.2.2.2 source target signal
  refine ⟨light.1, ?_⟩
  rw [light.2, mul_div_cancel_right₀ _ (ne_of_gt light.1)]

theorem calibrated_causal_reach_is_antisymmetric {Point : Type*}
    (context : PropagationContext Point) (coordinates : Point → Event) (c : Real)
    (calibrated : Calibrates context coordinates c) (source target : Point)
    (forward : context.causallyReachable source target)
    (backward : context.causallyReachable target source) : source = target := by
  have f := (calibrated.2.2.2.1 source target).mp forward
  have b := (calibrated.2.2.2.1 target source).mp backward
  unfold FutureReach at f b
  rw [dist_comm] at b
  have zeroDistance : dist (coordinates source).2 (coordinates target).2 = 0 := by
    nlinarith [dist_nonneg (x := (coordinates source).2) (y := (coordinates target).2)]
  have equalTime : (coordinates source).1 = (coordinates target).1 := by
    have positive := calibrated.1
    nlinarith
  exact calibrated.2.1.1 (Prod.ext equalTime (dist_eq_zero.mp zeroDistance))

theorem a_global_calibration_has_actual_spacelike_pairs {Point : Type*}
    (context : PropagationContext Point) (coordinates : Point → Event) (c : Real)
    (calibrated : Calibrates context coordinates c) :
    ∃ source target, source ≠ target ∧ context.spacelike source target := by
  obtain ⟨source, first⟩ := calibrated.2.1.2 (0, 0)
  obtain ⟨target, second⟩ := calibrated.2.1.2 (0, EuclideanSpace.single 0 1)
  have separated : context.spacelike source target := by
    apply (calibrated.2.2.1 source target).mpr
    rw [first, second]
    norm_num [Spacelike, dist_zero_left]
    change c * (0 : Real) < 1
    simp
  refine ⟨source, target, ?_, separated⟩
  intro equality
  have same := (calibrated.2.2.1 source target).mp separated
  rw [equality] at same
  simp [Spacelike] at same

/-- The ideal geometric light relation is one possible realization, not a
claim that arbitrary physical signalling apparatus is always available. -/
def idealLightGeometry (c : Real) : PropagationContext Event where
  spacelike := Spacelike c
  causallyReachable := FutureReach c
  signalPossible := FutureNull c

theorem ideal_geometry_is_calibrated (c : Real) (positive : 0 < c) :
    Calibrates (idealLightGeometry c) id c :=
  ⟨positive, Function.bijective_id, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ _ signal => signal⟩

theorem ideal_geometry_has_nonvacuous_signal_exclusion (c : Real) (positive : 0 < c) :
    (idealLightGeometry c).NonvacuousFinitePropagation ∧
      (idealLightGeometry c).NonvacuousSpacelikeExcludesCausalReach ∧
      (idealLightGeometry c).NonvacuousNoSuperluminalSignalling := by
  have calibrated := ideal_geometry_is_calibrated c positive
  have laws := calibrated_relations_respect_the_geometric_cone (idealLightGeometry c) id c calibrated
  have finite : (idealLightGeometry c).NonvacuousFinitePropagation := by
    refine ⟨laws.1, ⟨(0, 0), (1, EuclideanSpace.single 0 c), ?_⟩⟩
    norm_num [idealLightGeometry, FutureNull, dist_zero_left, abs_of_pos positive]
    change c = c * (1 : Real)
    ring
  obtain ⟨source, target, _distinct, separated⟩ :=
    a_global_calibration_has_actual_spacelike_pairs (idealLightGeometry c) id c calibrated
  have exclusion : (idealLightGeometry c).NonvacuousSpacelikeExcludesCausalReach :=
    ⟨laws.2, ⟨source, target, separated⟩⟩
  exact ⟨finite, exclusion,
    nonvacuous_propagation_and_causal_exclusion_forbid_spacelike_signals
      (idealLightGeometry c) finite exclusion⟩

theorem calibrated_geometry_does_not_make_every_causal_pair_null :
    Calibrates (idealLightGeometry 1) id 1 ∧
      (idealLightGeometry 1).causallyReachable (0, 0) (1, 0) ∧
      ¬(idealLightGeometry 1).signalPossible (0, 0) (1, 0) := by
  refine ⟨ideal_geometry_is_calibrated 1 (by norm_num), ?_, ?_⟩ <;>
    norm_num [idealLightGeometry, FutureReach, FutureNull]
  · change (0 : Real) ≤ 1
    norm_num
  · change (0 : Real) ≠ 1
    norm_num

theorem strict_interiors_and_null_boundaries_are_jointly_realized :
    FutureTimelike 1 (-1, 0) (0, 0) ∧
      FutureTimelike 1 (0, 0) (1, 0) ∧
      FutureNull 1 (-1, EuclideanSpace.single 0 1) (0, 0) ∧
      FutureNull 1 (0, 0) (1, EuclideanSpace.single 0 1) ∧
      Spacelike 1 (0, EuclideanSpace.single 1 1) (0, 0) := by
  norm_num [FutureTimelike, FutureNull, Spacelike, dist_zero_left, dist_zero_right]
  change (0 : Real) < 1 ∧ (1 : Real) = 1 ∧ (0 : Real) < 1
  norm_num

namespace Diagnostics

/-- A nonempty selected signal relation need not populate the entire null cone. -/
theorem calibrated_light_geometry_does_not_supply_every_null_signal :
    let restricted : PropagationContext Event :=
      { idealLightGeometry 1 with
        signalPossible := fun p q => FutureNull 1 p q ∧ p.1 < 0 }
    Calibrates restricted id 1 ∧ restricted.NonvacuousFinitePropagation ∧
      FutureNull 1 (0, 0) (1, EuclideanSpace.single 0 1) ∧
      ¬restricted.signalPossible (0, 0) (1, EuclideanSpace.single 0 1) := by
  dsimp only
  have calibrated : Calibrates
      { idealLightGeometry 1 with signalPossible := fun p q => FutureNull 1 p q ∧ p.1 < 0 } id 1 :=
    ⟨by norm_num, Function.bijective_id, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ _ signal => signal.1⟩
  refine ⟨calibrated, ⟨(calibrated_relations_respect_the_geometric_cone _ id 1 calibrated).1,
    ⟨(-1, EuclideanSpace.single 0 1), (0, 0), ?_⟩⟩, ?_, ?_⟩
  · norm_num [FutureNull, dist_zero_right]
    rfl
  · norm_num [FutureNull, dist_zero_left]
    rfl
  · simp

/-- Persistence at one spatial location is causal, but it is not direct
vacuum light propagation between the selected events. -/
def stationarySignals : PropagationContext Event where
  spacelike := Spacelike 1
  causallyReachable := FutureReach 1
  signalPossible := fun source target => source.1 < target.1 ∧ source.2 = target.2

theorem causal_signal_exclusion_does_not_identify_vacuum_light :
    stationarySignals.NonvacuousFinitePropagation ∧
      stationarySignals.NonvacuousSpacelikeExcludesCausalReach ∧
      stationarySignals.NoSuperluminalSignalling ∧
      ¬Calibrates stationarySignals id 1 := by
  have finite : stationarySignals.NonvacuousFinitePropagation := by
    refine ⟨?_, ⟨(0, 0), (1, 0), by norm_num [stationarySignals]⟩⟩
    intro source target signal
    change dist source.2 target.2 ≤ 1 * (target.1 - source.1)
    rw [signal.2, dist_self, one_mul]
    exact sub_nonneg.mpr signal.1.le
  have exclusion : stationarySignals.SpacelikeExcludesCausalReach :=
    spacelike_excludes_future_reach 1 (by norm_num)
  obtain ⟨source, target, _distinct, separated⟩ := a_global_calibration_has_actual_spacelike_pairs
    (idealLightGeometry 1) id 1 (ideal_geometry_is_calibrated 1 (by norm_num))
  refine ⟨finite, ⟨exclusion, ⟨source, target, separated⟩⟩,
    finite_propagation_and_causal_exclusion_forbid_spacelike_signals stationarySignals finite.1 exclusion, ?_⟩
  intro calibrated
  have light := calibrated.2.2.2.2 (0, 0) (1, 0) (by norm_num [stationarySignals])
  norm_num [FutureNull] at light

/-- A one-axis projection loses transverse spacetime separation. -/
def axisOnlySignals : PropagationContext Event where
  spacelike := fun source target => |target.1 - source.1| < |target.2 0 - source.2 0|
  causallyReachable := fun source target => |target.2 0 - source.2 0| ≤ target.1 - source.1
  signalPossible := fun source target =>
    0 < target.1 - source.1 ∧ |target.2 0 - source.2 0| = target.1 - source.1

theorem a_longitudinal_cone_misses_actual_transverse_separation :
    axisOnlySignals.NonvacuousFinitePropagation ∧
      axisOnlySignals.NonvacuousSpacelikeExcludesCausalReach ∧
      axisOnlySignals.causallyReachable (0, 0) (0, EuclideanSpace.single 1 1) ∧
      Spacelike 1 (0, 0) (0, EuclideanSpace.single 1 1) ∧
      ¬Calibrates axisOnlySignals id 1 := by
  have missed : axisOnlySignals.causallyReachable (0, 0) (0, EuclideanSpace.single 1 1) := by
    norm_num [axisOnlySignals, EuclideanSpace.single_apply]
    change (0 : Real) ≤ 0
    exact le_rfl
  have transverse : Spacelike 1 (0, 0) (0, EuclideanSpace.single 1 1) := by
    norm_num [Spacelike, dist_zero_left]
    change (0 : Real) < 1
    norm_num
  refine ⟨⟨fun _ _ light => light.2.le,
    ⟨(0, 0), (1, EuclideanSpace.single 0 1), by
      norm_num [axisOnlySignals, EuclideanSpace.single_apply]
      rfl⟩⟩,
    ⟨?_, ⟨(0, 0), (0, EuclideanSpace.single 0 1), ?_⟩⟩, missed, transverse, ?_⟩
  · intro source target separated reach
    exact (not_lt_of_ge (reach.trans (le_abs_self _))) separated
  · change |(0 : Real) - 0| < |(EuclideanSpace.single 0 (1 : Real) : Space) 0 - 0|
    norm_num [EuclideanSpace.single_apply]
    change (0 : Real) < 1
    norm_num
  · intro calibrated
    exact spacelike_excludes_future_reach 1 (by norm_num) _ _ transverse
      ((calibrated.2.2.2.1 _ _).mp missed)

end Diagnostics

end PhysicsLogic.Papers.Minkowski1908.CausalCoordinates
