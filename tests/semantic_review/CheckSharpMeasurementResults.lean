import PhysicsLogicConsumer.StatePositivity

open PhysicsLogicConsumer.StatePositivity.SharpMeasurement
open scoped Matrix

example : zYesᴴ = zYes ∧ zYes * zYes = zYes ∧
    xYesᴴ = xYes ∧ xYes * xYes = xYes := both_effects_are_sharp

example : availability.NonvacuousAvailableSectorAt () ()
    (fun effect => effect = zYes ∨ effect = xYes) :=
  both_measurements_are_individually_available

example : availability.NonvacuousAvailableSectorAt () ()
    (fun effect => effect = zYes ∨ effect = xYes) ↔
      BinaryMeasurementAt zYes ∧ BinaryMeasurementAt xYes :=
  individual_access_iff_two_positive_binary_measurements

example : ¬JointMeasurementAt zYes xYes := the_two_sharp_measurements_have_no_exact_joint

example : availability.NonvacuousAvailableSectorAt () ()
    (fun effect => effect = zYes ∨ effect = xYes) ∧ ¬JointMeasurementAt zYes xYes :=
  individual_availability_does_not_supply_a_joint_measurement

example : JointMeasurementAt zYes zYes := repeating_one_sharp_measurement_admits_a_joint

example : JointMeasurementAt
    ((1 / 2 : Real) • zYes + (1 / 4 : Real) • (1 : Effect))
    ((1 / 2 : Real) • xYes + (1 / 4 : Real) • (1 : Effect)) :=
  half_strength_unsharp_measurements_admit_a_joint

#print axioms individual_availability_does_not_supply_a_joint_measurement
#print axioms individual_access_iff_two_positive_binary_measurements
#print axioms half_strength_unsharp_measurements_admit_a_joint
