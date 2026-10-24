import PhysicsLogic.Framework.CriticalCollapseScaling

/-!
An independent consumer of the shared threshold-mass interface. Its nonexact
curve, threshold five, and positive Schwarzschild mass/horizon readouts are
constructed here. They are algebraic exterior data, not a simulated or proved
Cauchy evolution of either the Einstein-scalar or Einstein-fluid system.
No paper module, source-map statement, or production diagnostic is imported.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.CriticalCollapse

open Filter Topology PhysicsLogic.Framework

noncomputable section

def curve : CriticalThresholdMassCurve where
  massAtGap := fun gap => 2 * |gap| ^ (1 / 2 : Real) * (1 + gap / (1 + |gap|))
  familyCoefficient := 2
  exponent := 1 / 2

theorem the_clients_relative_correction_is_positive_and_bounded
    (gap : Real) (positive : 0 < gap) :
    0 < gap / (1 + |gap|) /\ gap / (1 + |gap|) < 1 := by
  have denominator : 0 < 1 + |gap| := by positivity
  refine ⟨div_pos positive denominator, (div_lt_one denominator).mpr ?_⟩
  rw [abs_of_pos positive]
  linarith

theorem the_clients_masses_are_strictly_positive
    (gap : Real) (positive : 0 < gap) : 0 < curve.massAtGap gap := by
  have correction := the_clients_relative_correction_is_positive_and_bounded gap positive
  have power := Real.rpow_pos_of_pos (abs_pos.mpr positive.ne') (1 / 2 : Real)
  change 0 < 2 * |gap| ^ (1 / 2 : Real) * (1 + gap / (1 + |gap|))
  positivity

theorem the_client_has_one_relative_error_bound : curve.ControlledRelativeFit := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  intro gap positive _small
  have correction := the_clients_relative_correction_is_positive_and_bounded gap positive
  have scale : 0 ≤ 2 * |gap| ^ (1 / 2 : Real) := by positivity
  calc
    |curve.massAtGap gap - curve.fittedMass gap| =
        |(2 * |gap| ^ (1 / 2 : Real)) * (gap / (1 + |gap|))| := by
      congr 1
      dsimp [curve, CriticalThresholdMassCurve.fittedMass]
      ring
    _ = (2 * |gap| ^ (1 / 2 : Real)) * (gap / (1 + |gap|)) :=
      abs_of_nonneg (mul_nonneg scale correction.1.le)
    _ ≤ (2 * |gap| ^ (1 / 2 : Real)) * 1 :=
      mul_le_mul_of_nonneg_left correction.2.le scale
    _ = 1 * |curve.fittedMass gap| := by
      change (2 * |gap| ^ (1 / 2 : Real)) * 1 = 1 * |2 * |gap| ^ (1 / 2 : Real)|
      rw [abs_of_nonneg scale]
      ring

theorem the_client_is_not_an_exact_power_law : curve.massAtGap 1 ≠ curve.fittedMass 1 := by
  norm_num [curve, CriticalThresholdMassCurve.fittedMass]
  exact (by norm_num : (3 : Real) ≠ 2)

theorem the_library_derives_the_clients_actual_mass_limit : curve.VanishesAtThreshold :=
  curve.controlled_relative_fit_forces_zero_threshold_mass
    (by norm_num [curve]) the_client_has_one_relative_error_bound

theorem the_library_excludes_a_positive_mass_floor : ¬curve.HasPositiveMassFloor :=
  curve.vanishing_mass_excludes_a_positive_mass_floor the_library_derives_the_clients_actual_mass_limit

structure ExteriorReadout where
  initialParameter : Real
  mass : Real

def horizonRadius (exterior : ExteriorReadout) : Real := 2 * exterior.mass

def schwarzschildFactor (exterior : ExteriorReadout) (radius : Real) : Real :=
  1 - 2 * exterior.mass / radius

def HasPositiveHorizon (exterior : ExteriorReadout) : Prop :=
  0 < exterior.mass /\ 0 < horizonRadius exterior /\
    schwarzschildFactor exterior (horizonRadius exterior) = 0

theorem a_positive_mass_has_the_actual_schwarzschild_horizon
    (exterior : ExteriorReadout) (positive : 0 < exterior.mass) : HasPositiveHorizon exterior := by
  refine ⟨positive, by dsimp [horizonRadius]; positivity, ?_⟩
  have nonzero : 2 * exterior.mass ≠ 0 := ne_of_gt (by positivity)
  simp [schwarzschildFactor, horizonRadius, nonzero]

def family : CriticalCollapseMassFamily Real ExteriorReadout Real where
  curve := curve
  criticalValue := 5
  parameterValue := id
  evolutionAt := fun exterior parameter =>
    exterior.initialParameter = parameter /\ exterior.mass = curve.massAtGap (parameter - 5)
  aboveThreshold := fun parameter => 5 < parameter
  formsBlackHole := HasPositiveHorizon
  blackHoleMassAt := fun exterior mass => exterior.mass = mass
  massValue := id
  apparentHorizonRadius := horizonRadius

theorem the_clients_exteriors_realize_the_mass_and_horizon_interface :
    family.NearThresholdRealization := by
  refine ⟨2, by norm_num, ?_⟩
  intro gap positive _small
  refine ⟨5 + gap, ⟨5 + gap, curve.massAtGap gap⟩, curve.massAtGap gap,
    rfl, ?_, ?_, ?_, rfl, rfl, rfl, the_clients_masses_are_strictly_positive gap positive⟩
  · change (5 + gap : Real) = 5 + gap /\ curve.massAtGap gap = curve.massAtGap (5 + gap - 5)
    constructor
    · rfl
    · congr 1
      ring
  · change (5 : Real) < 5 + gap
    linarith
  · exact a_positive_mass_has_the_actual_schwarzschild_horizon _
      (the_clients_masses_are_strictly_positive gap positive)

theorem the_library_certifies_the_nonvacuous_mass_family : family.NonvacuousThresholdMassScalingAt :=
  family.controlled_scaling_and_realization_give_nonvacuous_threshold_masses
    (by norm_num [family, curve]) (by norm_num [family, curve])
    the_client_has_one_relative_error_bound the_clients_exteriors_realize_the_mass_and_horizon_interface

theorem the_library_supplies_arbitrarily_small_positive_horizon_masses : family.ArbitrarilySmallBlackHoles :=
  family.physical_family_and_mass_limit_give_arbitrarily_small_black_holes
    the_clients_exteriors_realize_the_mass_and_horizon_interface
    the_library_derives_the_clients_actual_mass_limit

def absoluteToleranceCurve : CriticalThresholdMassCurve where
  massAtGap := fun gap => |gap| ^ (1 / 2 : Real) + 1
  familyCoefficient := 1
  exponent := 1 / 2

theorem a_fixed_absolute_tolerance_fits_every_positive_gap :
    absoluteToleranceCurve.AbsoluteFitOn (Set.Ioi 0) (fun _ => 1) := by
  intro gap _positive
  simp [absoluteToleranceCurve, CriticalThresholdMassCurve.fittedMass]

theorem the_library_rejects_the_fixed_tolerance_zero_mass_inference :
    ¬absoluteToleranceCurve.VanishesAtThreshold := by
  let profile : CriticalThresholdMassCurve :=
    { massAtGap := fun gap => |gap| ^ (1 / 2 : Real), familyCoefficient := 1, exponent := 1 / 2 }
  have power := profile.positive_power_profile_tends_to_zero (by norm_num [profile])
  have limit : Tendsto absoluteToleranceCurve.massAtGap
      CriticalThresholdMassCurve.positiveGapApproach (nhds 1) := by
    simpa [profile, CriticalThresholdMassCurve.fittedMass, absoluteToleranceCurve] using power.add_const 1
  intro zeroLimit
  haveI : CriticalThresholdMassCurve.positiveGapApproach.NeBot := by
    unfold CriticalThresholdMassCurve.positiveGapApproach
    infer_instance
  exact (by norm_num : (0 : Real) ≠ 1) (tendsto_nhds_unique zeroLimit limit)

end
end PhysicsLogicConsumer.CriticalCollapse
