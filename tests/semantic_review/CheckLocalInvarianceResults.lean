import PhysicsLogicConsumer.LocalInvariance

set_option autoImplicit false
noncomputable section
open PhysicsLogicConsumer.LocalInvariance

example : forall a b : Real,
    (response a b).LocalLorentzInvariance <-> a = 0 :=
  lorentz_invariance_iff_no_orientation_sensitivity
example : forall a b : Real,
    (response a b).LocalPositionInvariance <-> b = 0 :=
  position_invariance_iff_no_position_sensitivity
example : forall a b : Real,
    (response a b).LocalLorentzComparisonScope /\ (response a b).LocalPositionComparisonScope :=
  the_response_has_both_comparison_scopes
example : forall a b : Real,
    ((response a b).NonvacuousLocalLorentzInvariance /\
      (response a b).NonvacuousLocalPositionInvariance) <-> a = 0 /\ b = 0 :=
  both_nonvacuous_clauses_iff_both_sensitivities_vanish

example : (response 1 0).NonvacuousLocalPositionInvariance /\
    (response 1 0).LocalLorentzComparisonScope /\
    (response 1 0).experimentResult () 0 0 = 1 /\
    (response 1 0).experimentResult () 1 0 = 2 /\
    Not (response 1 0).LocalLorentzInvariance :=
  position_invariance_does_not_supply_lorentz_invariance
example : (response 0 1).NonvacuousLocalLorentzInvariance /\
    (response 0 1).LocalPositionComparisonScope /\
    (response 0 1).experimentResult () 0 0 = 1 /\
    (response 0 1).experimentResult () 0 1 = 2 /\
    Not (response 0 1).LocalPositionInvariance :=
  lorentz_invariance_does_not_supply_position_invariance

example : (response 0 0).experimentResult () 0 0 = (response 0 0).experimentResult () 1 1 :=
  the_library_transfers_the_calibrated_response
example : disconnected.NonvacuousLocalLorentzInvariance /\
    disconnected.NonvacuousLocalPositionInvariance :=
  disconnected_scopes_satisfy_both_nonvacuous_clauses
example : disconnected.NonvacuousLocalLorentzInvariance /\
    disconnected.NonvacuousLocalPositionInvariance /\
    disconnected.freelyFallingFrameAt (false, false) 0 /\
    disconnected.freelyFallingFrameAt (true, false) 2 /\
    Not (disconnected.freelyFallingFrameAt (true, false) 0) /\
    disconnected.experimentResult () (false, false) 0 = 1 /\
    disconnected.experimentResult () (true, false) 2 = 2 /\
    disconnected.experimentResult () (false, false) 0 ≠
      disconnected.experimentResult () (true, false) 2 :=
  scoped_invariances_do_not_compare_disconnected_laboratories

#print axioms both_nonvacuous_clauses_iff_both_sensitivities_vanish
example : unmatched.LocalPositionInvariance /\
    (forall place, exists frame, unmatched.freelyFallingFrameAt frame place) /\
    Not unmatched.LocalPositionComparisonScope /\
    Not unmatched.NonvacuousLocalPositionInvariance /\
    unmatched.experimentResult () false false = 1 /\
    unmatched.experimentResult () true true = 2 :=
  occupied_locations_need_not_supply_a_matched_position_comparison

#print axioms scoped_invariances_do_not_compare_disconnected_laboratories
