import PhysicsLogic.Paradigm.EquivalencePrinciples
import Mathlib.Tactic

/-!
Independent diagnostics for two local experimental invariance clauses.
The dimensionless readout 1 + a f^2 + b p separates orientation sensitivity
from environmental position sensitivity. f and p range from zero to one;
f labels a repeatable laboratory configuration, not a coordinate component.
These are synthetic response models, not measured nuclear frequencies,
gravitational redshifts, or complete dynamical theories obeying WEP.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogicConsumer.LocalInvariance

open PhysicsLogic.Paradigm.EquivalencePrinciples

def response (orientation position : Real) :
    LocalNongravitationalExperimentContext Unit Real Real Real where
  nongravitationalExperiment := fun _ => True
  localAt := fun _ place => 0 <= place /\ place <= 1
  freelyFallingFrameAt := fun frame place =>
    (0 <= frame /\ frame <= 1) /\ (0 <= place /\ place <= 1)
  relativelyUniformAt := fun first second place =>
    (0 <= first /\ first <= 1) /\ (0 <= second /\ second <= 1) /\
      (0 <= place /\ place <= 1)
  experimentResult := fun _ frame place => 1 + orientation * frame ^ 2 + position * place

theorem lorentz_invariance_iff_no_orientation_sensitivity (a b : Real) :
    (response a b).LocalLorentzInvariance <-> a = 0 := by
  constructor
  · intro invariant
    have equal := invariant () 0 0 1 trivial (by norm_num [response])
      (by norm_num [response]) (by norm_num [response]) (by norm_num [response])
    norm_num [response] at equal
    linarith
  · rintro rfl _ _ _ _ _ _ _ _ _
    simp [response]

theorem position_invariance_iff_no_position_sensitivity (a b : Real) :
    (response a b).LocalPositionInvariance <-> b = 0 := by
  constructor
  · intro invariant
    have equal := invariant () 0 1 0 trivial (by norm_num [response])
      (by norm_num [response]) (by norm_num [response]) (by norm_num [response])
    norm_num [response] at equal
    linarith
  · rintro rfl _ _ _ _ _ _ _ _ _
    simp [response]

theorem the_response_has_both_comparison_scopes (a b : Real) :
    (response a b).LocalLorentzComparisonScope /\
      (response a b).LocalPositionComparisonScope := by
  constructor
  · exact ⟨(), 0, 0, 1, by norm_num, trivial, by norm_num [response],
      by norm_num [response], by norm_num [response], by norm_num [response]⟩
  · exact ⟨(), 0, 1, 0, by norm_num, trivial, by norm_num [response],
      by norm_num [response], by norm_num [response], by norm_num [response]⟩

theorem both_nonvacuous_clauses_iff_both_sensitivities_vanish (a b : Real) :
    ((response a b).NonvacuousLocalLorentzInvariance /\
      (response a b).NonvacuousLocalPositionInvariance) <-> a = 0 /\ b = 0 := by
  constructor
  · intro both
    exact ⟨(lorentz_invariance_iff_no_orientation_sensitivity a b).mp both.1.1,
      (position_invariance_iff_no_position_sensitivity a b).mp both.2.1⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨(lorentz_invariance_iff_no_orientation_sensitivity a b).mpr ha,
      (the_response_has_both_comparison_scopes a b).1⟩,
      ⟨(position_invariance_iff_no_position_sensitivity a b).mpr hb,
      (the_response_has_both_comparison_scopes a b).2⟩⟩

theorem position_invariance_does_not_supply_lorentz_invariance :
    (response 1 0).NonvacuousLocalPositionInvariance /\
      (response 1 0).LocalLorentzComparisonScope /\
      (response 1 0).experimentResult () 0 0 = 1 /\
      (response 1 0).experimentResult () 1 0 = 2 /\
      Not (response 1 0).LocalLorentzInvariance := by
  refine ⟨⟨(position_invariance_iff_no_position_sensitivity 1 0).mpr rfl,
    (the_response_has_both_comparison_scopes 1 0).2⟩,
    (the_response_has_both_comparison_scopes 1 0).1,
    by norm_num [response], by norm_num [response], ?_⟩
  intro invariant
  have := (lorentz_invariance_iff_no_orientation_sensitivity 1 0).mp invariant
  norm_num at this

theorem lorentz_invariance_does_not_supply_position_invariance :
    (response 0 1).NonvacuousLocalLorentzInvariance /\
      (response 0 1).LocalPositionComparisonScope /\
      (response 0 1).experimentResult () 0 0 = 1 /\
      (response 0 1).experimentResult () 0 1 = 2 /\
      Not (response 0 1).LocalPositionInvariance := by
  refine ⟨⟨(lorentz_invariance_iff_no_orientation_sensitivity 0 1).mpr rfl,
    (the_response_has_both_comparison_scopes 0 1).1⟩,
    (the_response_has_both_comparison_scopes 0 1).2,
    by norm_num [response], by norm_num [response], ?_⟩
  intro invariant
  have := (position_invariance_iff_no_position_sensitivity 0 1).mp invariant
  norm_num at this

theorem the_library_transfers_the_calibrated_response :
    (response 0 0).experimentResult () 0 0 =
      (response 0 0).experimentResult () 1 1 :=
  local_lorentz_and_position_invariance_transfer_between_available_frames
    (response 0 0)
    ((lorentz_invariance_iff_no_orientation_sensitivity 0 0).mpr rfl)
    ((position_invariance_iff_no_position_sensitivity 0 0).mpr rfl)
    () 0 1 0 1 trivial (by norm_num [response]) (by norm_num [response])
    (by norm_num [response]) (by norm_num [response]) (by norm_num [response])
    (by norm_num [response])

/-- Two disconnected families of laboratory configurations. The first is
available at places 0 and 1; the second only at place 2. -/
def disconnected :
    LocalNongravitationalExperimentContext Unit (Bool × Bool) (Fin 3) Real where
  nongravitationalExperiment := fun _ => True
  localAt := fun _ _ => True
  freelyFallingFrameAt := fun frame place => frame.1 = decide (place = 2)
  relativelyUniformAt := fun first second _ => first.1 = second.1
  experimentResult := fun _ _ place => if place = 2 then 2 else 1

theorem disconnected_scopes_satisfy_both_nonvacuous_clauses :
    disconnected.NonvacuousLocalLorentzInvariance /\
      disconnected.NonvacuousLocalPositionInvariance := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro _ _ _ _ _ _ _ _ _
    rfl
  · exact ⟨(), 0, (false, false), (false, true), by decide,
      trivial, trivial, rfl, rfl, rfl⟩
  · intro experiment first second frame _ _ _ firstAvailable secondAvailable
    have same : decide (first = 2) = decide (second = 2) :=
      firstAvailable.symm.trans secondAvailable
    by_cases firstAtTwo : first = 2 <;> by_cases secondAtTwo : second = 2 <;>
      simp_all [disconnected]
  · exact ⟨(), 0, 1, (false, false), by decide, trivial, trivial, trivial, rfl, rfl⟩

theorem scoped_invariances_do_not_compare_disconnected_laboratories :
    disconnected.NonvacuousLocalLorentzInvariance /\
      disconnected.NonvacuousLocalPositionInvariance /\
      disconnected.freelyFallingFrameAt (false, false) 0 /\
      disconnected.freelyFallingFrameAt (true, false) 2 /\
      Not (disconnected.freelyFallingFrameAt (true, false) 0) /\
      disconnected.experimentResult () (false, false) 0 = 1 /\
      disconnected.experimentResult () (true, false) 2 = 2 /\
      disconnected.experimentResult () (false, false) 0 ≠
        disconnected.experimentResult () (true, false) 2 := by
  refine ⟨disconnected_scopes_satisfy_both_nonvacuous_clauses.1,
    disconnected_scopes_satisfy_both_nonvacuous_clauses.2, ?_⟩
  norm_num [disconnected, show (0 : Fin 3) ≠ 2 from by decide]

/-- Each location has a laboratory, but no configuration is repeatable across
the two locations. Occupancy does not supply a matched position comparison. -/
def unmatched :
    LocalNongravitationalExperimentContext Unit Bool Bool Real where
  nongravitationalExperiment := fun _ => True
  localAt := fun _ _ => True
  freelyFallingFrameAt := fun frame place => frame = place
  relativelyUniformAt := fun first second _ => first = second
  experimentResult := fun _ _ place => if place then 2 else 1

theorem occupied_locations_need_not_supply_a_matched_position_comparison :
    unmatched.LocalPositionInvariance /\
      (forall place, exists frame, unmatched.freelyFallingFrameAt frame place) /\
      Not unmatched.LocalPositionComparisonScope /\
      Not unmatched.NonvacuousLocalPositionInvariance /\
      unmatched.experimentResult () false false = 1 /\
      unmatched.experimentResult () true true = 2 := by
  have noComparison : Not unmatched.LocalPositionComparisonScope := by
    rintro ⟨experiment, first, second, frame, different, _, _, _, atFirst, atSecond⟩
    exact different (atFirst.symm.trans atSecond)
  refine ⟨?_, (fun place => ⟨place, rfl⟩), noComparison,
    (fun nonvacuous => noComparison nonvacuous.2), rfl, rfl⟩
  intro experiment first second frame _ _ _ atFirst atSecond
  have same : first = second := atFirst.symm.trans atSecond
  rw [same]

end PhysicsLogicConsumer.LocalInvariance
