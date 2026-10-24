import PhysicsLogic.Framework.IncompressibleVelocityCorrelation
import PhysicsLogic.Framework.CoarseGrainedScaling
import PhysicsLogic.Framework.LinearResponseTransport
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Independent selected-mode tests of the radial and Fourier correlation APIs.
The two-dimensional sign ensemble is constructed here, not imported from a
paper or library witness. Neither it nor the radial profile is asserted to
realize Navier-Stokes dynamics, high-Reynolds turbulence, or an RG fixed point.
The source operators being tested are Kolmogorov 1941 (12) and Forster,
Nelson, and Stephen 1977 (3.5); their physical regimes remain distinct.

The separate boundary-layer tests construct an actual exponentially decaying
viscous shear mode, an outer-pressure calibration mismatch, and a retained
curvature-pressure balance. They test Prandtl 1904 and Blasius 1908's local
operators, not a complete external-flow boundary problem or a solution limit.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.FluidCorrelations

open PhysicsLogic.Framework
open IncompressibleVelocityCorrelationContext

noncomputable section

abbrev Tensor := Matrix (Fin 2) (Fin 2) Real

def weight (_sample : Fin 2) : Real := 1 / 2
def polarization (component : Fin 2) : Real := if component = 0 then 1 else 2
def wave (component : Fin 2) : Real := if component = 0 then 2 else -1

def sampleVelocity (sample component : Fin 2) : Real :=
  (if sample = 0 then 1 else -1) * polarization component

def covariance : Tensor := fun first second =>
  ∑ sample : Fin 2, weight sample * sampleVelocity sample first * sampleVelocity sample second

theorem ensemble_is_normalized_and_centered :
    (∑ sample : Fin 2, weight sample) = 1 ∧
      (∀ sample, 0 ≤ weight sample) ∧
      ∀ component, (∑ sample : Fin 2, weight sample * sampleVelocity sample component) = 0 := by
  refine ⟨by norm_num [weight, Fin.sum_univ_two]; rfl,
    by intro sample; norm_num [weight], ?_⟩
  intro component
  norm_num [weight, sampleVelocity, Fin.sum_univ_two]

theorem covariance_is_the_actual_outer_product :
    covariance = Matrix.vecMulVec polarization polarization := by
  ext first second
  norm_num [covariance, weight, sampleVelocity, Fin.sum_univ_two, Matrix.vecMulVec]
  ring

theorem every_sample_is_transverse :
    ∀ sample, (∑ component : Fin 2, wave component * sampleVelocity sample component) = 0 := by
  intro sample
  by_cases zero : sample = 0 <;>
    norm_num [wave, sampleVelocity, polarization, Fin.sum_univ_two, zero]

theorem actual_covariance_is_positive_semidefinite : covariance.PosSemidef := by
  rw [covariance_is_the_actual_outer_product]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star polarization

theorem covariance_has_nonzero_cross_correlation : covariance 0 1 = 2 := by
  rw [covariance_is_the_actual_outer_product]
  norm_num [Matrix.vecMulVec, polarization]

def modeContext : IncompressibleVelocityCorrelationContext
    Unit Tensor (Fin 2 -> Real) Unit where
  selectedSystem := ()
  selectedCorrelation := covariance
  selectedDirection := wave
  selectedRegime := ()
  realization := .fourier 2 id id
  validity.validAt := fun _ _ => (∑ sample : Fin 2, weight sample) = 1
  incompressibilityHoldsAt := fun _ _ =>
    ∀ sample, (∑ component : Fin 2, wave component * sampleVelocity sample component) = 0
  correlationSelectedAt := fun selected _ _ => selected = covariance
  directionAdmissibleAt := fun selected _ _ => selected = wave
  sourceRepresentationAppliesAt := fun branch selected direction _ _ =>
    branch = .infraredFourierSolenoidalProjector ∧ selected = covariance ∧ direction = wave
  sourceTransverseCalculationCompletedAt := fun branch selected direction _ _ =>
    branch = .infraredFourierSolenoidalProjector ∧ selected = covariance ∧ direction = wave ∧
      ∀ sample, (∑ component : Fin 2, direction component * sampleVelocity sample component) = 0

theorem independent_two_dimensional_mode_is_nonvacuous :
    modeContext.NonvacuousIncompressibleVelocityCorrelationAt := by
  apply modeContext.selected_setup_transversality_and_calculation_realize_nonvacuous_incompressible_correlation
  · refine ⟨ensemble_is_normalized_and_centered.1, every_sample_is_transverse,
      rfl, rfl, ⟨rfl, ⟨?_, actual_covariance_is_positive_semidefinite⟩,
        rfl, rfl, rfl⟩, ?_, ⟨(0 : Fin 2), (1 : Fin 2), ?_⟩⟩
    · norm_num [modeContext, IncompressibleVelocityCorrelationData.AdmissibleAt,
        wave, Fin.sum_univ_two]
      change (0 : Real) < 4 + 1
      norm_num
    · norm_num [directionSquaredMagnitudeValueAt, modeContext,
        IncompressibleVelocityCorrelationData.squaredMagnitude, wave, Fin.sum_univ_two]
      change (0 : Real) < 4 + 1
      norm_num
    · change covariance 0 1 ≠ 0
      rw [covariance_has_nonzero_cross_correlation]
      norm_num
  · change ∀ component : Fin 2, (∑ first : Fin 2, wave first * covariance first component) = 0
    intro component
    rw [covariance_is_the_actual_outer_product]
    norm_num [Fin.sum_univ_two, wave, polarization, Matrix.vecMulVec]
  · exact ⟨rfl, rfl, rfl, every_sample_is_transverse⟩

theorem library_extracts_the_actual_two_dimensional_contraction :
    ∀ component : Fin 2, (∑ first : Fin 2, wave first * covariance first component) = 0 :=
  modeContext.nonvacuous_fourier_correlation_annihilates_the_actual_wave_vector
    2 id id rfl independent_two_dimensional_mode_is_nonvacuous

def wrongDirection : IncompressibleVelocityCorrelationContext
    Unit Tensor (Fin 2 -> Real) Unit :=
  { modeContext with selectedDirection := fun component => if component = 0 then 1 else 0 }

theorem a_changed_wave_vector_rejects_the_same_covariance :
    covariance.PosSemidef ∧
      ¬wrongDirection.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨actual_covariance_is_positive_semidefinite, ?_⟩
  intro realized
  have actual := wrongDirection.nonvacuous_fourier_correlation_annihilates_the_actual_wave_vector
    2 id id rfl realized (0 : Fin 2)
  change (∑ first : Fin 2, (if first = 0 then (1 : Real) else 0) * covariance first 0) = 0 at actual
  rw [covariance_is_the_actual_outer_product] at actual
  norm_num [Fin.sum_univ_two, Matrix.vecMulVec, polarization] at actual

def negativeCovariance : IncompressibleVelocityCorrelationContext
    Unit Tensor (Fin 2 -> Real) Unit := { modeContext with selectedCorrelation := -covariance }

theorem a_transverse_negative_matrix_rejects_covariance_semantics :
    negativeCovariance.SelectedIncompressibleVelocityTransversalityAt ∧
      ¬negativeCovariance.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨?_, ?_⟩
  · change ∀ component : Fin 2, (∑ first : Fin 2, wave first * (-covariance) first component) = 0
    intro component
    simpa only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using
      library_extracts_the_actual_two_dimensional_contraction component
  · intro realized
    have positive := negativeCovariance
      |>.nonvacuous_incompressible_velocity_correlation_has_positive_semidefinite_tensor realized
    have diagonal := positive.diag_nonneg (i := (0 : Fin 2))
    change 0 ≤ -covariance 0 0 at diagonal
    rw [covariance_is_the_actual_outer_product] at diagonal
    norm_num [Matrix.vecMulVec, polarization] at diagonal

def longitudinalProfile (radius : Real) : Real := radius ^ 2
def transverseProfile (radius : Real) : Real := 2 * radius ^ 2

theorem radial_profile_calculation (radius : Real) :
    radius * deriv longitudinalProfile radius =
      2 * (transverseProfile radius - longitudinalProfile radius) := by
  have derivative : deriv longitudinalProfile radius = 2 * radius := by
    change deriv (fun value : Real => value ^ 2) radius = 2 * radius
    simpa using ((hasDerivAt_id radius).pow 2).deriv
  rw [derivative]
  dsimp [transverseProfile, longitudinalProfile]
  ring

def radialContext : IncompressibleVelocityCorrelationContext Unit Unit Real Unit where
  selectedSystem := ()
  selectedCorrelation := ()
  selectedDirection := 3
  selectedRegime := ()
  realization := .radial id (fun _ => longitudinalProfile) (fun _ => transverseProfile)
  validity.validAt := fun _ _ => (0 : Real) < 3
  incompressibilityHoldsAt := fun _ _ =>
    ∀ radius, radius * deriv longitudinalProfile radius =
      2 * (transverseProfile radius - longitudinalProfile radius)
  correlationSelectedAt := fun _ _ _ => longitudinalProfile 3 ≠ 0
  directionAdmissibleAt := fun radius _ _ => radius = 3
  sourceRepresentationAppliesAt := fun branch _ radius _ _ =>
    branch = .localRadialIncrementDifferential ∧ radius = 3
  sourceTransverseCalculationCompletedAt := fun branch _ radius _ _ =>
    branch = .localRadialIncrementDifferential ∧
      radius * deriv longitudinalProfile radius =
        2 * (transverseProfile radius - longitudinalProfile radius)

theorem independent_radial_profile_is_nonvacuous :
    radialContext.NonvacuousIncompressibleVelocityCorrelationAt := by
  apply radialContext.selected_setup_transversality_and_calculation_realize_nonvacuous_incompressible_correlation
  · refine ⟨by norm_num [radialContext], radial_profile_calculation,
      by norm_num [radialContext, longitudinalProfile], rfl,
      ⟨rfl, ⟨by change (0 : Real) < 3; norm_num,
        differentiableAt_pow (𝕜 := Real) (x := (3 : Real)) 2,
        by change (0 : Real) ≤ 3 ^ 2; norm_num,
        by change (0 : Real) ≤ 2 * 3 ^ 2; norm_num⟩, rfl, rfl⟩,
      ?_, ⟨(0 : Fin 3), (0 : Fin 3), ?_⟩⟩
    · change 0 < (3 : Real) ^ 2
      norm_num
    · change longitudinalProfile 3 ≠ 0
      norm_num [longitudinalProfile]
  · change ∀ component : Fin 3,
      (if component = 0 then (3 : Real) * deriv longitudinalProfile 3 -
        2 * (transverseProfile 3 - longitudinalProfile 3) else 0) = 0
    intro component
    rw [radial_profile_calculation]
    simp
  · exact ⟨rfl, radial_profile_calculation 3⟩

theorem library_extracts_the_actual_radial_derivative :
    HasDerivAt longitudinalProfile 6 3 := by
  have actual := radialContext.nonvacuous_radial_correlation_has_an_actual_derivative
    id (fun _ => longitudinalProfile) (fun _ => transverseProfile) rfl
    independent_radial_profile_is_nonvacuous
  convert actual using 1 <;> norm_num [radialContext, longitudinalProfile, transverseProfile]
  change (6 : Real) = 2 * 9 / 3
  norm_num

namespace BoundaryLayerReuse

open PhysicsLogic.Framework.BoundaryLayerFieldReduction

def heatVelocity : ScalarField :=
  fun time _x y => Real.exp (-time) * Real.sin (10 * y)

def diffusionFlow (outerSlope : Real) : Data where
  density := 1
  viscosity := 1 / 100
  tangential := heatVelocity
  normal := fun _time _x _y => 0
  pressure := fun _time _x _y => 0
  outerPressure := fun _time x => outerSlope * x
  outerTangential := fun _time _x => 0

def probeY : Real := Real.pi / 20

theorem heat_velocity_has_actual_partials :
    dt heatVelocity = (fun time _x y => -Real.exp (-time) * Real.sin (10 * y)) ∧
      dx heatVelocity = 0 ∧
        dy heatVelocity = (fun time _x y => 10 * Real.exp (-time) * Real.cos (10 * y)) ∧
          dxx heatVelocity = 0 ∧
            dyy heatVelocity = (fun time _x y => -100 * Real.exp (-time) * Real.sin (10 * y)) := by
  have ux : dx heatVelocity = 0 := by
    funext time x y
    simp [dx, heatVelocity]
  have uy : dy heatVelocity = (fun time _x y => 10 * Real.exp (-time) * Real.cos (10 * y)) := by
    funext time x y
    convert (((hasDerivAt_id' y).const_mul 10).sin.const_mul (Real.exp (-time))).deriv using 1
    ring
  refine ⟨?_, ux, uy, ?_, ?_⟩
  · funext time x y
    convert (((hasDerivAt_id' time).neg.exp).mul_const (Real.sin (10 * y))).deriv using 1
    simp only [Pi.neg_apply]
    ring
  · rw [dxx, ux]
    funext time x y
    simp [dx]
  · rw [dyy, uy]
    funext time x y
    convert (((hasDerivAt_id' y).const_mul 10).cos.const_mul (10 * Real.exp (-time))).deriv using 1
    ring

theorem actual_diffusion_solves_both_momentum_equations_and_continuity
    (outerSlope time x y : Real) :
    (diffusionFlow outerSlope).FullPlanarFlowAt time x y := by
  obtain ⟨ut, ux, uy, uxx, uyy⟩ := heat_velocity_has_actual_partials
  refine ⟨by norm_num [diffusionFlow], by norm_num [diffusionFlow], ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change FieldRegularAt heatVelocity time x y
      unfold FieldRegularAt
      rw [ux, uy]
      dsimp [heatVelocity]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · simp only [FieldRegularAt, diffusionFlow, dx, dy, deriv_const]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · dsimp [diffusionFlow]
      fun_prop
    · dsimp [diffusionFlow]
      fun_prop
    · dsimp [diffusionFlow]
      fun_prop
  · change (1 : Real) *
      (dt heatVelocity time x y + heatVelocity time x y * dx heatVelocity time x y +
        0 * dy heatVelocity time x y) + dx (fun _ _ _ => 0) time x y -
          (1 / 100) * (dxx heatVelocity time x y + dyy heatVelocity time x y) = 0
    rw [ut, ux, uxx, uyy]
    simp only [dx, deriv_const, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    ring
  · simp [Data.fullNormalResidual, Data.normalMechanicalResidual, Data.normalAcceleration,
      diffusionFlow, dt, dx, dy, dxx, dyy]
  · change dx heatVelocity time x y + dy (fun _ _ _ => 0) time x y = 0
    rw [ux]
    simp [dy]

theorem actual_diffusion_has_a_stationary_no_slip_wall (outerSlope time x : Real) :
    (diffusionFlow outerSlope).tangential time x 0 = 0 ∧
      (diffusionFlow outerSlope).normal time x 0 = 0 := by
  simp [diffusionFlow, heatVelocity]

theorem actual_probe_has_nonzero_velocity_and_viscous_acceleration (outerSlope : Real) :
    heatVelocity 0 2 probeY = 1 ∧ dt heatVelocity 0 2 probeY = -1 ∧
      (diffusionFlow outerSlope).viscosity * dyy heatVelocity 0 2 probeY = -1 := by
  obtain ⟨ut, ux, uy, uxx, uyy⟩ := heat_velocity_has_actual_partials
  have angle : 10 * probeY = Real.pi / 2 := by unfold probeY; ring
  rw [ut, uyy]
  change Real.exp (-0) * Real.sin (10 * probeY) = 1 ∧
    -Real.exp (-0) * Real.sin (10 * probeY) = -1 ∧
      (1 / 100 : Real) * (-100 * Real.exp (-0) * Real.sin (10 * probeY)) = -1
  simp only [angle, neg_zero, Real.exp_zero, Real.sin_pi_div_two]
  norm_num

theorem outer_pressure_derivative (outerSlope time x : Real) :
    deriv ((diffusionFlow outerSlope).outerPressure time) x = outerSlope := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul outerSlope).deriv

theorem actual_discarded_term_inputs (outerSlope : Real) :
    (diffusionFlow outerSlope).fullTangentialResidual 0 2 probeY = 0 ∧
      |dxx (diffusionFlow outerSlope).tangential 0 2 probeY| ≤ 0 ∧
        |dx (diffusionFlow outerSlope).pressure 0 2 probeY -
          deriv ((diffusionFlow outerSlope).outerPressure 0) 2| ≤ |outerSlope| := by
  refine ⟨(actual_diffusion_solves_both_momentum_equations_and_continuity outerSlope 0 2 probeY).2.2.2.1,
    ?_, ?_⟩
  · change |dxx heatVelocity 0 2 probeY| ≤ 0
    rw [heat_velocity_has_actual_partials.2.2.2.1]
    norm_num
  · rw [outer_pressure_derivative]
    simp [diffusionFlow, dx]

theorem library_recognizes_nonzero_local_diffusion (outerSlope : Real) :
    (diffusionFlow outerSlope).NonvacuousControlledReductionAt 0 2 probeY |outerSlope| := by
  have inputs := actual_discarded_term_inputs outerSlope
  have active : (diffusionFlow outerSlope).viscosity *
      dyy (diffusionFlow outerSlope).tangential 0 2 probeY ≠ 0 := by
    change (diffusionFlow outerSlope).viscosity * dyy heatVelocity 0 2 probeY ≠ 0
    rw [(actual_probe_has_nonzero_velocity_and_viscous_acceleration outerSlope).2.2]
    norm_num
  simpa using (diffusionFlow outerSlope).primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
    (actual_diffusion_solves_both_momentum_equations_and_continuity outerSlope 0 2 probeY)
    active inputs.2.1 inputs.2.2

theorem library_computes_actual_discarded_term_residual (outerSlope : Real) :
    (diffusionFlow outerSlope).retainedTangentialResidual 0 2 probeY = outerSlope := by
  have full := (actual_discarded_term_inputs outerSlope).1
  have streamwise : dxx (diffusionFlow outerSlope).tangential 0 2 probeY = 0 := by
    change dxx heatVelocity 0 2 probeY = 0
    rw [heat_velocity_has_actual_partials.2.2.2.1]
    rfl
  have pressure : dx (diffusionFlow outerSlope).pressure 0 2 probeY = 0 := by
    simp [diffusionFlow, dx]
  rw [(diffusionFlow outerSlope).full_and_retained_residuals_differ_by_actual_discarded_terms,
    full, streamwise, outer_pressure_derivative, pressure]
  ring

theorem library_retains_the_actual_unsteady_acceleration :
    (diffusionFlow 0).steadyTangentialResidual 0 2 probeY = 1 := by
  have split := (diffusionFlow 0).retained_equation_keeps_the_actual_time_acceleration 0 2 probeY
  calc
    (diffusionFlow 0).steadyTangentialResidual 0 2 probeY =
        (diffusionFlow 0).retainedTangentialResidual 0 2 probeY -
          (diffusionFlow 0).density * dt (diffusionFlow 0).tangential 0 2 probeY := by linarith
    _ = 1 := by
      rw [library_computes_actual_discarded_term_residual]
      change (0 : Real) - 1 * dt heatVelocity 0 2 probeY = 1
      rw [(actual_probe_has_nonzero_velocity_and_viscous_acceleration 0).2.1]
      norm_num [diffusionFlow]

theorem library_source_order_budget_retains_the_outer_calibration_error (outerSlope : Real) :
    |(diffusionFlow outerSlope).retainedTangentialResidual 0 2 probeY| ≤ |outerSlope| := by
  have point : probeY ∈ Set.Icc (0 : Real) (1 / 5) := by
    constructor
    · exact div_nonneg Real.pi_pos.le (by norm_num)
    · dsimp [probeY]
      nlinarith [Real.pi_lt_four]
  have full := (actual_discarded_term_inputs outerSlope).1
  have streamwise := (actual_discarded_term_inputs outerSlope).2.1
  have estimate := (diffusionFlow outerSlope).source_order_and_longitudinal_control_bound_the_retained_equation
    (epsilon := (1 / 5 : Real)) (viscosityScale := (1 / 4 : Real))
    (streamwiseBound := 0) (mixedBound := 0) (edgeError := |outerSlope|)
    (by norm_num) point (by norm_num) (by norm_num [diffusionFlow]) full streamwise (le_refl 0)
    (by
      intro z hz
      simp only [diffusionFlow, dx, deriv_const]
      fun_prop)
    (by intro z hz; simp [diffusionFlow, dx, dy])
    (by rw [outer_pressure_derivative]; simp [diffusionFlow, dx])
  simpa using estimate

theorem a_small_calibration_error_does_not_make_the_reduced_equation_exact :
    (diffusionFlow (1 / 50)).NonvacuousControlledReductionAt 0 2 probeY (1 / 50) ∧
      (diffusionFlow (1 / 50)).retainedTangentialResidual 0 2 probeY ≠ 0 := by
  refine ⟨by simpa using library_recognizes_nonzero_local_diffusion (1 / 50), ?_⟩
  rw [library_computes_actual_discarded_term_residual]
  norm_num

theorem library_vanishing_boundary_calibration_forces_vanishing_actual_residuals :
    Filter.Tendsto
      (fun slope : Real => (diffusionFlow slope).retainedTangentialResidual 0 2 probeY)
      (nhds 0) (nhds 0) := by
  apply vanishing_discarded_term_budgets_force_vanishing_residuals diffusionFlow
    (fun _ => 0) (fun _ => 2) (fun _ => probeY) (fun _ => 0) (fun slope => |slope|)
  · exact Filter.Eventually.of_forall actual_discarded_term_inputs
  · simpa using continuous_abs.tendsto (0 : Real)

theorem library_recovers_the_outer_acceleration_form_under_its_actual_euler_input :
    (diffusionFlow 0).retainedTangentialResidual 0 2 probeY =
      (diffusionFlow 0).outerAccelerationResidual 0 2 probeY := by
  apply (diffusionFlow 0).outer_euler_input_equates_the_two_retained_momentum_forms
  refine ⟨by dsimp [diffusionFlow]; fun_prop,
    by dsimp [diffusionFlow]; fun_prop, by dsimp [diffusionFlow]; fun_prop, ?_⟩
  simp [Data.outerAcceleration, diffusionFlow]

theorem inner_equation_balance_does_not_license_the_outer_euler_input :
    (diffusionFlow (1 / 50)).FullPlanarFlowAt 0 2 probeY ∧
      ¬(diffusionFlow (1 / 50)).OuterEulerPressureAt 0 2 := by
  refine ⟨actual_diffusion_solves_both_momentum_equations_and_continuity (1 / 50) 0 2 probeY, ?_⟩
  intro outer
  have equation := outer.2.2.2
  rw [outer_pressure_derivative] at equation
  norm_num [Data.outerAcceleration, diffusionFlow] at equation

def curvedPressureData (thickness : Real) : Data where
  density := 1
  viscosity := 1 / 100
  tangential := fun _time _x _y => 1
  normal := fun _time _x _y => 0
  pressure := fun _time _x y => -y
  outerPressure := fun _time _x => -thickness
  outerTangential := fun _time _x => 1

theorem actual_curvature_balance_and_zero_normal_mechanical_remainder
    (thickness time x y : Real) :
    (curvedPressureData thickness).CurvatureResolvedNormalBalanceAt
        (fun _time _x _y => 1) time x y ∧
      (curvedPressureData thickness).normalMechanicalResidual time x y = 0 := by
  have mechanical : (curvedPressureData thickness).normalMechanicalResidual time x y = 0 := by
    simp [Data.normalMechanicalResidual, Data.normalAcceleration,
      curvedPressureData, dt, dx, dy, dxx, dyy]
  have gradient : dy (curvedPressureData thickness).pressure time x y = -1 := by
    exact (hasDerivAt_id' y).neg.deriv
  refine ⟨?_, mechanical⟩
  unfold Data.CurvatureResolvedNormalBalanceAt Data.fullNormalResidual
  rw [mechanical, gradient]
  norm_num [curvedPressureData]

theorem library_keeps_curvature_pressure_variation_at_first_order
    {thickness y : Real} (nonnegative : 0 ≤ thickness) (point : y ∈ Set.Icc 0 thickness) :
    |(curvedPressureData thickness).pressure 0 0 y -
      (curvedPressureData thickness).pressure 0 0 thickness| ≤ thickness := by
  have estimate := (curvedPressureData thickness).source_normal_balance_bounds_pressure_variation_across_the_layer
    (fun _time _x _y => 1) nonnegative point (by norm_num : (0 : Real) ≤ 1) (le_refl (0 : Real))
    (by intro z hz; dsimp [curvedPressureData]; fun_prop)
    (fun z hz => (actual_curvature_balance_and_zero_normal_mechanical_remainder thickness 0 0 z).1)
    (by intro z hz; norm_num [curvedPressureData])
    (by
      intro z hz
      rw [(actual_curvature_balance_and_zero_normal_mechanical_remainder thickness 0 0 z).2]
      simp)
  simpa using estimate

theorem the_curved_pressure_estimate_cannot_be_replaced_by_the_planar_second_order_estimate
    {thickness : Real} (positive : 0 < thickness) (small : thickness < 1) :
    |(curvedPressureData thickness).pressure 0 0 0 -
        (curvedPressureData thickness).pressure 0 0 thickness| ≤ thickness ∧
      ¬|(curvedPressureData thickness).pressure 0 0 0 -
        (curvedPressureData thickness).pressure 0 0 thickness| ≤ thickness ^ 2 := by
  refine ⟨library_keeps_curvature_pressure_variation_at_first_order positive.le ⟨le_rfl, positive.le⟩, ?_⟩
  simp only [curvedPressureData, neg_zero, zero_sub, neg_neg, abs_of_pos positive]
  nlinarith

end BoundaryLayerReuse

/-!
An exact Couette-Poiseuille channel has density 3, dynamic viscosity 2,
height 2, upper-wall speed 1, and pressure gradient -2. Each wall uses
distance into the fluid and velocity relative to that wall. The unequal
tractions are computed from one common laboratory-frame velocity field.
-/
namespace ChannelWallReuse

open MeasureTheory BoundaryLayerFieldReduction

def velocity (height : Real) : Real := 3 * height / 2 - height ^ 2 / 2

def flow : BoundaryLayerFieldReduction.Data where
  density := 3
  viscosity := 2
  tangential := fun _time _x height => velocity height
  normal := fun _time _x _height => 0
  pressure := fun _time x _height => -2 * x
  outerPressure := fun _time x => -2 * x
  outerTangential := fun _time _x => 1

def lowerWall : PlanarWallTraction.Data where
  dynamicViscosity := flow.viscosity
  width := 3
  length := 4
  tangential := fun x height => flow.tangential 0 x height
  normal := fun _x _height => 0

def upperWall : PlanarWallTraction.Data where
  dynamicViscosity := flow.viscosity
  width := 3
  length := 4
  tangential := fun x height => flow.tangential 0 x (2 - height) - 1
  normal := fun _x _height => 0

def pressureDrivingForce : Real :=
  (flow.pressure 0 0 0 - flow.pressure 0 4 0) * 2 * 3

theorem velocity_has_its_actual_derivative (height : Real) :
    HasDerivAt velocity (3 / 2 - height) height := by
  convert (((hasDerivAt_id' height).const_mul 3).div_const 2).sub
    (((hasDerivAt_id' height).pow 2).div_const 2) using 1
  ring

theorem upper_wall_frame_has_its_actual_derivative (height : Real) :
    HasDerivAt (fun distance => velocity (2 - distance) - 1) (1 / 2 - height) height := by
  convert ((velocity_has_its_actual_derivative (2 - height)).comp height
    ((hasDerivAt_const height (2 : Real)).sub (hasDerivAt_id' height))).sub_const 1 using 1
  ring

theorem actual_velocity_partials :
    dt flow.tangential = 0 ∧ dx flow.tangential = 0 ∧
      dy flow.tangential = (fun _time _x height => 3 / 2 - height) ∧
        dxx flow.tangential = 0 ∧ dyy flow.tangential = (fun _time _x _height => -1) := by
  have ux : dx flow.tangential = 0 := by funext time x height; simp [dx, flow]
  have uy : dy flow.tangential = (fun _time _x height => 3 / 2 - height) := by
    funext time x height
    exact (velocity_has_its_actual_derivative height).deriv
  refine ⟨?_, ux, uy, ?_, ?_⟩
  · funext time x height
    simp [dt, flow]
  · rw [dxx, ux]
    funext time x height
    simp [dx]
  · rw [dyy, uy]
    funext time x height
    simpa only [dy, Pi.sub_apply, zero_sub] using
      ((hasDerivAt_const height (3 / 2 : Real)).sub (hasDerivAt_id' height)).deriv

theorem the_common_channel_solves_full_momentum_and_continuity (time x height : Real) :
    flow.FullPlanarFlowAt time x height := by
  obtain ⟨ut, ux, uy, uxx, uyy⟩ := actual_velocity_partials
  have pressureGradient : dx flow.pressure time x height = -2 := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-2 : Real)).deriv
  refine ⟨by norm_num [flow], by norm_num [flow], ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold FieldRegularAt
      rw [ux, uy]
      dsimp [flow, velocity]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · simp only [FieldRegularAt, flow, dx, dy, deriv_const]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · dsimp [flow]
      fun_prop
    · dsimp [flow]
      fun_prop
    · dsimp [flow]
      fun_prop
  · unfold BoundaryLayerFieldReduction.Data.fullTangentialResidual
      BoundaryLayerFieldReduction.Data.tangentialAcceleration
    rw [ut, ux, uxx, uyy, pressureGradient]
    norm_num [flow]
  · simp [BoundaryLayerFieldReduction.Data.fullNormalResidual,
      BoundaryLayerFieldReduction.Data.normalMechanicalResidual,
      BoundaryLayerFieldReduction.Data.normalAcceleration, flow, dt, dx, dy, dxx, dyy]
  · unfold BoundaryLayerFieldReduction.Data.continuityResidual
    rw [ux]
    simp [flow, dy]

theorem the_laboratory_walls_have_distinct_prescribed_velocities (time x : Real) :
    flow.tangential time x 0 = 0 ∧ flow.tangential time x 2 = 1 ∧
      flow.normal time x 0 = 0 ∧ flow.normal time x 2 = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> norm_num [flow, velocity] <;> rfl

theorem the_lower_wall_is_regular_and_adherent : lowerWall.PhysicalWallAt := by
  refine ⟨by norm_num [lowerWall, flow], by norm_num [lowerWall], by norm_num [lowerWall], ?_, ?_⟩
  · intro x positive
    constructor <;> norm_num [lowerWall, flow, velocity] <;> rfl
  · intro x positive inside
    exact ⟨(velocity_has_its_actual_derivative 0).differentiableAt.differentiableWithinAt,
      differentiableAt_const (0 : Real)⟩

theorem the_upper_wall_rest_frame_is_regular_and_adherent : upperWall.PhysicalWallAt := by
  refine ⟨by norm_num [upperWall, flow], by norm_num [upperWall], by norm_num [upperWall], ?_, ?_⟩
  · intro x positive
    constructor <;> norm_num [upperWall, flow, velocity] <;> rfl
  · intro x positive inside
    exact ⟨(upper_wall_frame_has_its_actual_derivative 0).differentiableAt.differentiableWithinAt,
      differentiableAt_const (0 : Real)⟩

theorem actual_lower_wall_gradient (x : Real) : lowerWall.wallNormalTangentialDerivative x = 3 / 2 := by
  simpa only [sub_zero] using (velocity_has_its_actual_derivative 0).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Ici (0 : Real)) 0 (by simp))

theorem actual_upper_wall_gradient (x : Real) : upperWall.wallNormalTangentialDerivative x = 1 / 2 := by
  simpa only [sub_zero] using (upper_wall_frame_has_its_actual_derivative 0).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Ici (0 : Real)) 0 (by simp))

theorem actual_wall_tractions (x : Real) : lowerWall.traction x = 3 ∧ upperWall.traction x = 1 := by
  simp only [PlanarWallTraction.Data.traction, actual_lower_wall_gradient, actual_upper_wall_gradient]
  constructor <;>
    norm_num [PlanarWallTraction.Data.wallTangentialNormalDerivative, lowerWall, upperWall, flow] <;> rfl

theorem library_retains_the_same_dynamic_viscosity_and_wall_gradient (x : Real) (positive : 0 < x) :
    lowerWall.traction x = 3 ∧ upperWall.traction x = 1 := by
  rw [lowerWall.actual_wall_traction_is_viscosity_times_the_one_sided_velocity_gradient
      the_lower_wall_is_regular_and_adherent x positive,
    upperWall.actual_wall_traction_is_viscosity_times_the_one_sided_velocity_gradient
      the_upper_wall_rest_frame_is_regular_and_adherent x positive,
    actual_lower_wall_gradient, actual_upper_wall_gradient]
  constructor <;> norm_num [lowerWall, upperWall, flow] <;> rfl

theorem the_actual_integrated_wall_forces_are_unequal : lowerWall.oneFaceDrag = 36 ∧ upperWall.oneFaceDrag = 12 := by
  have lower : lowerWall.traction = fun _ => (3 : Real) := funext (fun x => (actual_wall_tractions x).1)
  have upper : upperWall.traction = fun _ => (1 : Real) := funext (fun x => (actual_wall_tractions x).2)
  simp only [PlanarWallTraction.Data.oneFaceDrag, lower, upper, intervalIntegral.integral_const]
  norm_num [lowerWall, upperWall]

theorem both_actual_wall_forces_are_nonvacuous :
    lowerWall.NonvacuousWallDragAt ∧ upperWall.NonvacuousWallDragAt := by
  have lower : lowerWall.traction = fun _ => (3 : Real) := funext (fun x => (actual_wall_tractions x).1)
  have upper : upperWall.traction = fun _ => (1 : Real) := funext (fun x => (actual_wall_tractions x).2)
  constructor
  · refine ⟨the_lower_wall_is_regular_and_adherent, ?_, ?_, ?_, ?_⟩
    · rw [lower]
      exact intervalIntegrable_const
    · intro x positive inside
      rw [(actual_wall_tractions x).1]
      norm_num
    · rw [the_actual_integrated_wall_forces_are_unequal.1]
      norm_num
    · rw [lowerWall.equal_face_loading_justifies_doubling, the_actual_integrated_wall_forces_are_unequal.1]
      norm_num
  · refine ⟨the_upper_wall_rest_frame_is_regular_and_adherent, ?_, ?_, ?_, ?_⟩
    · rw [upper]
      exact intervalIntegrable_const
    · intro x positive inside
      rw [(actual_wall_tractions x).2]
      norm_num
    · rw [the_actual_integrated_wall_forces_are_unequal.2]
      norm_num
    · rw [upperWall.equal_face_loading_justifies_doubling, the_actual_integrated_wall_forces_are_unequal.2]
      norm_num

theorem actual_channel_wall_force_balances_pressure_drive :
    lowerWall.pairedFaceDrag upperWall = pressureDrivingForce ∧ pressureDrivingForce = 48 := by
  rw [PlanarWallTraction.Data.pairedFaceDrag, the_actual_integrated_wall_forces_are_unequal.1,
    the_actual_integrated_wall_forces_are_unequal.2]
  change (36 : Real) + 12 = (-2 * 0 - -2 * 4) * 2 * 3 ∧
    (-2 * 0 - -2 * 4) * 2 * 3 = (48 : Real)
  constructor <;> norm_num

theorem library_rejects_doubling_the_lower_wall_load :
    lowerWall.pairedFaceDrag upperWall ≠ lowerWall.symmetricTwoFaceDrag := by
  intro doubled
  have equal := (lowerWall.doubling_requires_the_same_force_on_the_other_face upperWall).mp doubled
  rw [the_actual_integrated_wall_forces_are_unequal.1, the_actual_integrated_wall_forces_are_unequal.2] at equal
  norm_num at equal

theorem library_distinguishes_one_wall_from_two_identical_walls :
    lowerWall.oneFaceDrag ≠ lowerWall.symmetricTwoFaceDrag :=
  lowerWall.positive_drag_on_one_face_is_not_the_two_face_drag both_actual_wall_forces_are_nonvacuous.1

theorem the_independent_channel_retains_actual_dynamics_and_force_balance :
    (∀ time x height, flow.FullPlanarFlowAt time x height) ∧
      (∀ time x, flow.tangential time x 0 = 0 ∧ flow.tangential time x 2 = 1) ∧
        lowerWall.NonvacuousWallDragAt ∧ upperWall.NonvacuousWallDragAt ∧
          lowerWall.pairedFaceDrag upperWall = pressureDrivingForce ∧ pressureDrivingForce = 48 ∧
            lowerWall.pairedFaceDrag upperWall ≠ lowerWall.symmetricTwoFaceDrag :=
  ⟨the_common_channel_solves_full_momentum_and_continuity,
    fun time x => ⟨(the_laboratory_walls_have_distinct_prescribed_velocities time x).1,
      (the_laboratory_walls_have_distinct_prescribed_velocities time x).2.1⟩,
    both_actual_wall_forces_are_nonvacuous.1, both_actual_wall_forces_are_nonvacuous.2,
    actual_channel_wall_force_balances_pressure_drive.1, actual_channel_wall_force_balances_pressure_drive.2,
    library_rejects_doubling_the_lower_wall_load⟩

end ChannelWallReuse

/-!
A separate Gaussian transverse component uses noise D=3, viscosity nu=2,
and a length factor 3. Additive spectral calibration offsets test supplied
residual budgets, not an estimate of interacting-fluid RG truncation error.
The composed domain is tested independently of the equality calculation.
-/

namespace ScaleTransportReuse

open PhysicsLogic.Framework.ObservableScaleTransport

def spectrum (query : Real × Real) : Real :=
  6 * query.1 ^ 2 / (query.2 ^ 2 + 4 * query.1 ^ 4)

def shell : Data (Real × Real) where
  domain := fun query => (0 < query.1 ∧ query.1 ≤ 1 / 3) ∧ |query.2| ≤ 1
  argument := fun query => (3 * query.1, 9 * query.2)
  prefactor := 9

def originalReadout (query : Real × Real) : Real := spectrum query + 11 / 40

def intermediateReadout (query : Real × Real) : Real := spectrum query + 1 / 40

theorem independently_computed_spectrum_scales_diffusively
    (query : Real × Real) (positiveWaveNumber : 0 < query.1) :
    spectrum query = 9 * spectrum (3 * query.1, 9 * query.2) := by
  have denominator : query.2 ^ 2 + 4 * query.1 ^ 4 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne'
  have scaledDenominator : (9 * query.2) ^ 2 + 4 * (3 * query.1) ^ 4 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne'
  simp only [spectrum]
  field_simp
  ring

theorem one_shell_has_an_actual_spectral_comparison :
    shell.NonvacuousExactAgreementAt spectrum spectrum := by
  refine ⟨⟨(1 / 12, 0), by norm_num [shell]⟩, ?_⟩
  intro query domain
  exact independently_computed_spectrum_scales_diffusively query domain.1.1

theorem two_shells_have_a_common_nonzero_wave_number :
    (shell.followedBy shell).domain (1 / 12, 0) := by
  norm_num [Data.followedBy, shell]

theorem the_library_composes_the_actual_gaussian_spectrum :
    (shell.followedBy shell).NonvacuousExactAgreementAt spectrum spectrum :=
  Data.exact_agreements_compose_on_an_inhabited_transformed_domain
    shell shell spectrum spectrum spectrum one_shell_has_an_actual_spectral_comparison
    one_shell_has_an_actual_spectral_comparison
    ⟨(1 / 12, 0), two_shells_have_a_common_nonzero_wave_number⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_composed_spectrum_has_the_actual_ninefold_wave_and_eighty_onefold_time_maps :
    (shell.followedBy shell).argument (1 / 12, 1 / 18) = (3 / 4, 9 / 2) ∧
      spectrum (1 / 12, 0) = 81 * spectrum (3 / 4, 0) ∧
      spectrum (1 / 12, 0) = 216 := by
  have comparison := the_library_composes_the_actual_gaussian_spectrum.2
    (1 / 12, 0) two_shells_have_a_common_nonzero_wave_number
  refine ⟨by norm_num [Data.followedBy, shell], ?_, by norm_num [spectrum]⟩
  norm_num [Data.followedBy, shell] at comparison
  exact comparison

theorem the_library_identifies_the_exact_comparison_as_zero_residual :
    (shell.followedBy shell).NonvacuousResidualBoundAt spectrum spectrum 0 :=
  Data.exact_agreement_has_zero_residual _ _ _
    the_library_composes_the_actual_gaussian_spectrum

set_option backward.isDefEq.respectTransparency false in
theorem first_readout_has_a_one_twentieth_residual :
    shell.NonvacuousResidualBoundAt originalReadout intermediateReadout (1 / 20) := by
  refine ⟨by norm_num, one_shell_has_an_actual_spectral_comparison.1, ?_⟩
  intro query domain
  have scaling := one_shell_has_an_actual_spectral_comparison.2 query domain
  have residual : originalReadout query - shell.prefactor *
      intermediateReadout (shell.argument query) = 1 / 20 := by
    simp only [originalReadout, intermediateReadout]
    rw [scaling]
    simp only [shell]
    ring
  rw [residual]
  norm_num

set_option backward.isDefEq.respectTransparency false in
theorem second_readout_has_a_one_fortieth_residual :
    shell.NonvacuousResidualBoundAt intermediateReadout spectrum (1 / 40) := by
  refine ⟨by norm_num, one_shell_has_an_actual_spectral_comparison.1, ?_⟩
  intro query domain
  have scaling := one_shell_has_an_actual_spectral_comparison.2 query domain
  have residual : intermediateReadout query - shell.prefactor *
      spectrum (shell.argument query) = 1 / 40 := by
    simp only [intermediateReadout]
    rw [scaling]
    ring
  rw [residual]
  norm_num

set_option backward.isDefEq.respectTransparency false in
theorem the_library_amplifies_the_intermediate_readout_error :
    (shell.followedBy shell).NonvacuousResidualBoundAt originalReadout spectrum (11 / 40) := by
  have composed := Data.residual_bounds_compose_with_the_first_readout_amplification
    shell shell originalReadout intermediateReadout spectrum (1 / 20) (1 / 40)
    first_readout_has_a_one_twentieth_residual second_readout_has_a_one_fortieth_residual
    ⟨(1 / 12, 0), two_shells_have_a_common_nonzero_wave_number⟩
  norm_num [shell] at composed ⊢
  exact composed

theorem the_library_bounds_the_original_spectral_query :
    |originalReadout (1 / 12, 0) - 9 * 9 *
      spectrum (shell.argument (shell.argument (1 / 12, 0)))| ≤ 11 / 40 :=
  Data.composed_residual_controls_each_admissible_original_query
    shell shell originalReadout spectrum (11 / 40)
    the_library_amplifies_the_intermediate_readout_error (1 / 12, 0)
    two_shells_have_a_common_nonzero_wave_number.1
    two_shells_have_a_common_nonzero_wave_number.2

set_option backward.isDefEq.respectTransparency false in
theorem simply_adding_the_two_residuals_is_not_a_valid_original_query_bound :
    (shell.followedBy shell).NonvacuousResidualBoundAt originalReadout spectrum (11 / 40) ∧
      ¬|originalReadout (1 / 12, 0) - 81 * spectrum (3 / 4, 0)| ≤
        (1 / 20 : Real) + 1 / 40 := by
  refine ⟨the_library_amplifies_the_intermediate_readout_error, ?_⟩
  norm_num [originalReadout, spectrum]

theorem individually_valid_shells_do_not_authorize_every_original_query :
    shell.NonvacuousExactAgreementAt spectrum spectrum ∧
      shell.domain (1 / 4, 0) ∧
        ¬(shell.followedBy shell).domain (1 / 4, 0) := by
  refine ⟨one_shell_has_an_actual_spectral_comparison, ?_, ?_⟩
  · norm_num [shell]
  · norm_num [Data.followedBy, shell]

end ScaleTransportReuse

end

namespace ViscosityTransportReuse

open PhysicsLogic.Framework.ObservableScaleTransport

noncomputable section


/-- Constant susceptibility 3; viscosity, frequency, and wave number remain
actual readout arguments. This is a response-family test, not a fluid RG solution. -/
def spectralReadout (viscosity : Real) (query : Real × Real) : Real :=
  6 * viscosity * query.1 ^ 2 / (query.2 ^ 2 + viscosity ^ 2 * query.1 ^ 4)

def firstShell : Data (Real × Real) where
  domain := fun query => 0 < query.1 ∧ query.1 < 1 / 2 ∧ |query.2| < 1 / 2
  argument := fun query => (2 * query.1, 2 * query.2)
  prefactor := 2

def secondShell : Data (Real × Real) where
  domain := fun query => 0 < query.1 ∧ query.1 < 1 / 3 ∧ |query.2| < 1 / 3
  argument := fun query => (3 * query.1, 3 * query.2)
  prefactor := 3

theorem a_positive_viscosity_has_no_real_axis_response_pole
    (viscosity : Real) (query : Real × Real) (viscosityPositive : 0 < viscosity)
    (wavePositive : 0 < query.1) :
    query.2 ^ 2 + viscosity ^ 2 * query.1 ^ 4 ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (pow_pos viscosityPositive 2)
    (pow_pos wavePositive 4))).ne'

theorem the_first_readout_updates_the_viscosity :
    firstShell.NonvacuousExactAgreementAt (spectralReadout 4) (spectralReadout 2) := by
  refine ⟨⟨(1 / 12, 0), by norm_num [firstShell]⟩, ?_⟩
  intro query domain
  have wavePositive : 0 < query.1 := domain.1
  have sourceFinite := a_positive_viscosity_has_no_real_axis_response_pole 4 query (by norm_num) wavePositive
  have targetFinite := a_positive_viscosity_has_no_real_axis_response_pole 2
    (2 * query.1, 2 * query.2) (by norm_num) (by dsimp; positivity)
  dsimp [firstShell, spectralReadout] at sourceFinite targetFinite ⊢
  field_simp
  ring

theorem the_second_readout_starts_from_the_updated_viscosity :
    secondShell.NonvacuousExactAgreementAt (spectralReadout 2) (spectralReadout (2 / 3)) := by
  refine ⟨⟨(1 / 12, 0), by norm_num [secondShell]⟩, ?_⟩
  intro query domain
  have wavePositive : 0 < query.1 := domain.1
  have sourceFinite := a_positive_viscosity_has_no_real_axis_response_pole 2 query (by norm_num) wavePositive
  have targetFinite := a_positive_viscosity_has_no_real_axis_response_pole (2 / 3)
    (3 * query.1, 3 * query.2) (by norm_num) (by dsimp; positivity)
  dsimp [secondShell, spectralReadout] at sourceFinite targetFinite ⊢
  field_simp

theorem both_updated_readouts_have_a_common_physical_query :
    (firstShell.followedBy secondShell).domain (1 / 12, 0) := by
  norm_num [Data.followedBy, firstShell, secondShell]

theorem the_library_composes_the_two_viscosity_dependent_spectra :
    (firstShell.followedBy secondShell).NonvacuousExactAgreementAt
      (spectralReadout 4) (spectralReadout (2 / 3)) :=
  Data.exact_agreements_compose_on_an_inhabited_transformed_domain firstShell secondShell
    (spectralReadout 4) (spectralReadout 2) (spectralReadout (2 / 3))
    the_first_readout_updates_the_viscosity the_second_readout_starts_from_the_updated_viscosity
    ⟨(1 / 12, 0), both_updated_readouts_have_a_common_physical_query⟩

theorem the_library_retains_zero_residual_for_the_coupled_readout :
    (firstShell.followedBy secondShell).NonvacuousResidualBoundAt
      (spectralReadout 4) (spectralReadout (2 / 3)) 0 :=
  Data.exact_agreement_has_zero_residual _ _ _
    the_library_composes_the_two_viscosity_dependent_spectra

set_option backward.isDefEq.respectTransparency false in
theorem the_updated_response_chain_has_nonzero_computed_values :
    spectralReadout 4 (1 / 12, 0) = 216 ∧
      spectralReadout 2 (1 / 6, 0) = 108 ∧
      spectralReadout (2 / 3) (1 / 2, 0) = 36 ∧
      spectralReadout 4 (1 / 12, 0) = 6 * spectralReadout (2 / 3) (1 / 2, 0) := by
  have composed := the_library_composes_the_two_viscosity_dependent_spectra.2 (1 / 12, 0)
    both_updated_readouts_have_a_common_physical_query
  norm_num [spectralReadout, Data.followedBy, firstShell, secondShell] at composed ⊢

set_option backward.isDefEq.respectTransparency false in
theorem resetting_the_intermediate_viscosity_changes_the_original_spectrum :
    (firstShell.followedBy secondShell).NonvacuousExactAgreementAt
      (spectralReadout 4) (spectralReadout (2 / 3)) ∧
      spectralReadout 4 (1 / 12, 0) ≠ 6 * spectralReadout (4 / 3) (1 / 2, 0) := by
  refine ⟨the_library_composes_the_two_viscosity_dependent_spectra, ?_⟩
  norm_num [spectralReadout]

end
end ViscosityTransportReuse

namespace RetardedResponseReuse

open PhysicsLogic.Framework MeasureTheory Filter

noncomputable section

/-- Independent regular relaxation channel with decay rate 2. It is not a
thermal-state construction or an interacting fluid solution. -/
def kernel (delay : Real) : Complex := Complex.exp (-(2 : Complex) * delay)

def pastForce (time : Real) : Complex := Complex.exp (time : Complex)

def changedFutureForce (time : Real) : Complex := if 0 < time then 7 else pastForce time

theorem the_selected_past_force_has_a_nonzero_computed_response :
    RetardedLinearResponse.NonvacuousConvolutionAt kernel pastForce 0 ∧
      RetardedLinearResponse.convolution kernel pastForce 0 = 1 / 3 := by
  have integrand : (fun sourceTime : Real => pastForce sourceTime * kernel (0 - sourceTime)) =
      (fun sourceTime : Real => Complex.exp (3 * sourceTime)) := by
    funext sourceTime
    simp only [pastForce, kernel, ← Complex.exp_add, zero_sub, Complex.ofReal_neg]
    congr 1
    ring
  have value : RetardedLinearResponse.convolution kernel pastForce 0 = 1 / 3 := by
    unfold RetardedLinearResponse.convolution
    rw [integrand, integral_exp_mul_complex_Iic (by norm_num : 0 < (3 : Complex).re)]
    norm_num
  refine ⟨⟨?_, ?_⟩, value⟩
  · unfold RetardedLinearResponse.IntegrableConvolutionAt
    rw [integrand]
    exact integrableOn_exp_mul_complex_Iic (by norm_num : 0 < (3 : Complex).re) 0
  · rw [value]
    norm_num

theorem the_library_preserves_response_under_future_force_changes :
    RetardedLinearResponse.NonvacuousConvolutionAt kernel changedFutureForce 0 ∧
      RetardedLinearResponse.convolution kernel changedFutureForce 0 = 1 / 3 := by
  have agreement : RetardedLinearResponse.PastAgreementAt pastForce changedFutureForce 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with time past
    simp [changedFutureForce, not_lt_of_ge (Set.mem_Iic.mp past)]
  exact ⟨RetardedLinearResponse.past_equivalence_preserves_integrability_and_nonvacuous_response
    kernel pastForce changedFutureForce 0 agreement the_selected_past_force_has_a_nonzero_computed_response.1,
    (RetardedLinearResponse.almost_everywhere_past_agreement_preserves_the_causal_readout
      kernel pastForce changedFutureForce 0 agreement).symm.trans
        the_selected_past_force_has_a_nonzero_computed_response.2⟩

theorem the_library_differentiates_the_actual_force_amplitude :
    HasDerivAt (fun amplitude : Real => RetardedLinearResponse.convolution kernel
      (fun time => amplitude • pastForce time) 0) (1 / 3) 0 := by
  have derivative := RetardedLinearResponse.the_convolution_coefficient_is_an_actual_probe_derivative
    kernel pastForce 0
  rwa [the_selected_past_force_has_a_nonzero_computed_response.2] at derivative

set_option backward.isDefEq.respectTransparency false in
theorem opposing_nonzero_past_forces_can_cancel_the_readout :
    RetardedLinearResponse.NonvacuousConvolutionAt kernel pastForce 0 ∧
      RetardedLinearResponse.NonvacuousConvolutionAt kernel (fun time => -pastForce time) 0 ∧
      RetardedLinearResponse.convolution kernel (fun time => pastForce time + -pastForce time) 0 = 0 := by
  have first := the_selected_past_force_has_a_nonzero_computed_response
  have secondIntegrable : RetardedLinearResponse.IntegrableConvolutionAt kernel (fun time => -pastForce time) 0 := by
    unfold RetardedLinearResponse.IntegrableConvolutionAt
    simp only [neg_mul]
    exact first.1.1.neg
  have secondValue : RetardedLinearResponse.convolution kernel (fun time => -pastForce time) 0 = -(1 / 3 : Complex) := by
    simpa only [neg_one_smul, first.2] using
      RetardedLinearResponse.convolution_respects_probe_amplitude kernel pastForce (-1) 0
  refine ⟨first.1, ⟨secondIntegrable, ?_⟩, ?_⟩
  · rw [secondValue]
    norm_num
  · rw [RetardedLinearResponse.integrable_force_histories_superpose_their_responses
      kernel pastForce (fun time => -pastForce time) 0 first.1.1 secondIntegrable, first.2, secondValue]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem the_regular_kernel_has_the_computed_frequency_response (frequency : Real) :
    RetardedLinearResponse.IntegrableFrequencyResponseAt kernel frequency ∧
      RetardedLinearResponse.frequencyResponse kernel frequency = 1 / (2 - Complex.I * frequency) := by
  have negative : (Complex.I * (frequency : Complex) - 2).re < 0 := by simp
  have integrand : (fun delay : Real => Complex.exp (Complex.I * (frequency : Complex) * delay) * kernel delay) =
      (fun delay : Real => Complex.exp ((Complex.I * (frequency : Complex) - 2) * delay)) := by
    funext delay
    rw [kernel, ← Complex.exp_add]
    congr 1
    ring
  constructor
  · unfold RetardedLinearResponse.IntegrableFrequencyResponseAt
    rw [integrand]
    exact integrableOn_exp_mul_complex_Ioi negative 0
  · unfold RetardedLinearResponse.frequencyResponse
    rw [integrand, integral_exp_mul_complex_Ioi negative]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div]
    rw [← inv_neg]
    congr 1
    ring

theorem the_library_identifies_a_nonzero_static_response :
    RetardedLinearResponse.NonvacuousFrequencyResponseAt kernel 0 ∧
      RetardedLinearResponse.frequencyResponse kernel 0 = 1 / 2 := by
  have integral : (∫ delay in Set.Ioi (0 : Real), kernel delay) = 1 / 2 := by
    unfold kernel
    rw [integral_exp_mul_complex_Ioi (by norm_num : (-(2 : Complex)).re < 0)]
    norm_num
  exact ⟨RetardedLinearResponse.a_nonzero_integrable_kernel_integral_realizes_the_static_response
    kernel (integrableOn_exp_mul_complex_Ioi (by norm_num : (-(2 : Complex)).re < 0) 0)
    (by rw [integral]; norm_num),
    (RetardedLinearResponse.the_zero_frequency_response_is_the_positive_time_kernel_integral kernel).trans integral⟩

set_option backward.isDefEq.respectTransparency false in
theorem finite_frequency_response_is_not_its_static_value :
    RetardedLinearResponse.frequencyResponse kernel 3 = (2 : Complex) / 13 + (3 / 13 : Complex) * Complex.I ∧
      RetardedLinearResponse.frequencyResponse kernel 3 ≠ RetardedLinearResponse.frequencyResponse kernel 0 := by
  have values := the_regular_kernel_has_the_computed_frequency_response 3
  rw [values.2, the_library_identifies_a_nonzero_static_response.2]
  constructor
  · apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · intro equal
    have imaginary := congrArg Complex.im equal
    norm_num [Complex.div_im, Complex.normSq_apply] at imaginary

set_option backward.isDefEq.respectTransparency false in
theorem the_finite_impulse_has_a_nonzero_computed_readout :
    RetardedLinearResponse.NonvacuousImpulseResponseAt kernel 4 1 3 ∧
      RetardedLinearResponse.impulseResponse kernel 4 1 3 = (4 : Real) • Complex.exp (-4) := by
  have value : RetardedLinearResponse.impulseResponse kernel 4 1 3 =
      (4 : Real) • Complex.exp (-4) := by
    norm_num [RetardedLinearResponse.impulseResponse,
      RetardedLinearResponse.the_dirac_probe_evaluates_the_past_response_kernel, kernel]
  refine ⟨⟨by norm_num, ?_⟩, value⟩
  rw [value]
  exact smul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

theorem the_library_derives_temporal_response_and_probe_detectability :
    (RetardedLinearResponse.impulseCausalityContext kernel 4 1).RetardedResponseAt () () () () () ∧
      RetardedLinearResponse.impulseResponse kernel 4 1 3 ≠
        RetardedLinearResponse.impulseResponse kernel 0 1 3 := by
  exact ⟨RetardedLinearResponse.a_nonvacuous_impulse_readout_realizes_retarded_response
    kernel 4 1 3 the_finite_impulse_has_a_nonzero_computed_readout.1,
    (RetardedLinearResponse.an_active_impulse_is_detectable_against_the_absent_probe
      kernel 4 1 3 the_finite_impulse_has_a_nonzero_computed_readout.1).1⟩

set_option backward.isDefEq.respectTransparency false in
theorem the_library_differentiates_the_impulse_amplitude :
    HasDerivAt (fun amplitude : Real => RetardedLinearResponse.impulseResponse kernel amplitude 1 3)
      (Complex.exp (-4)) 0 := by
  have derivative := RetardedLinearResponse.the_impulse_response_coefficient_is_an_actual_amplitude_derivative
    kernel 1 3
  norm_num [RetardedLinearResponse.the_dirac_probe_evaluates_the_past_response_kernel, kernel] at derivative
  exact derivative

def pointHeightForce (time : Real) : Complex := if time = 1 then 4 else 0

theorem a_point_height_does_not_reproduce_the_impulse_response :
    pointHeightForce 1 = 4 ∧ RetardedLinearResponse.convolution kernel pointHeightForce 3 = 0 ∧
      RetardedLinearResponse.impulseResponse kernel 4 1 3 ≠ 0 := by
  refine ⟨by simp [pointHeightForce], ?_, the_finite_impulse_has_a_nonzero_computed_readout.1.2⟩
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae ((volume : Measure Real).ae_ne 1)] with time nonzero
  simp [pointHeightForce, nonzero]

theorem future_impulses_have_no_earlier_response :
    RetardedLinearResponse.impulseResponse kernel 4 3 1 = 0 := by
  norm_num [RetardedLinearResponse.impulseResponse,
    RetardedLinearResponse.the_dirac_probe_evaluates_the_past_response_kernel]

end
end RetardedResponseReuse


/-!
Blasius original pp. 7-8 require both tangential adherence and impermeability.
This independent steady suction layer solves the full and reduced planar
equations, has zero tangential wall velocity and a constant outer stream,
but has nonzero normal wall flow. It is a constructed boundary-condition
control, not a solution of the impermeable flat-plate problem.
-/
namespace SuctionLayerReuse

open BoundaryLayerFieldReduction Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

def velocity (height : Real) : Real := 7 * (1 - Real.exp (-2 * height))

def flow : BoundaryLayerFieldReduction.Data where
  density := 5
  viscosity := 3
  tangential := fun _time _x height => velocity height
  normal := fun _time _x _height => -6 / 5
  pressure := fun _time _x _height => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => 7

theorem the_suction_profile_has_its_actual_first_derivative (height : Real) :
    HasDerivAt velocity (14 * Real.exp (-2 * height)) height := by
  have exponential := ((hasDerivAt_id height).const_mul (-2)).exp
  convert ((hasDerivAt_const height (1 : Real)).sub exponential).const_mul 7 using 1
  simp only [mul_one, id_eq]
  ring

theorem actual_first_derivative (height : Real) :
    deriv velocity height = 14 * Real.exp (-2 * height) :=
  (the_suction_profile_has_its_actual_first_derivative height).deriv

theorem the_suction_profile_has_its_actual_second_derivative (height : Real) :
    HasDerivAt (deriv velocity) (-28 * Real.exp (-2 * height)) height := by
  rw [show deriv velocity = fun point => 14 * Real.exp (-2 * point) from funext actual_first_derivative]
  convert (((hasDerivAt_id height).const_mul (-2)).exp).const_mul 14 using 1
  simp only [mul_one, id_eq]
  ring

theorem actual_second_derivative (height : Real) :
    deriv (deriv velocity) height = -28 * Real.exp (-2 * height) :=
  (the_suction_profile_has_its_actual_second_derivative height).deriv

theorem the_suction_velocity_has_computed_partials (time x height : Real) :
    dt flow.tangential time x height = 0 ∧ dx flow.tangential time x height = 0 ∧
      dxx flow.tangential time x height = 0 ∧
      dy flow.tangential time x height = 14 * Real.exp (-2 * height) ∧
      dyy flow.tangential time x height = -28 * Real.exp (-2 * height) := by
  exact ⟨by simp [flow, dt], by simp [flow, dx], by simp [flow, dxx, dx],
    actual_first_derivative height, actual_second_derivative height⟩

theorem the_suction_fields_have_actual_second_order_regularity (time x height : Real) :
    flow.RegularAt time x height := by
  simp only [BoundaryLayerFieldReduction.Data.RegularAt, FieldRegularAt,
    flow, dx, dy, deriv_const]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | exact (the_suction_profile_has_its_actual_first_derivative height).differentiableAt
    | exact (the_suction_profile_has_its_actual_second_derivative height).differentiableAt
    | fun_prop

theorem the_suction_layer_solves_both_full_momentum_equations_and_continuity
    (time x height : Real) : flow.FullPlanarFlowAt time x height := by
  refine ⟨by norm_num [flow], by norm_num [flow],
    the_suction_fields_have_actual_second_order_regularity time x height, ?_, ?_, ?_⟩
  · obtain ⟨timeDerivative, streamDerivative, streamSecond, normalDerivative, normalSecond⟩ :=
      the_suction_velocity_has_computed_partials time x height
    unfold BoundaryLayerFieldReduction.Data.fullTangentialResidual
      BoundaryLayerFieldReduction.Data.tangentialAcceleration
    rw [timeDerivative, streamDerivative, streamSecond, normalDerivative, normalSecond]
    simp [flow, dx]
    ring
  · simp [BoundaryLayerFieldReduction.Data.fullNormalResidual,
      BoundaryLayerFieldReduction.Data.normalMechanicalResidual,
      BoundaryLayerFieldReduction.Data.normalAcceleration, flow, dt, dx, dy, dxx, dyy]
  · simp [BoundaryLayerFieldReduction.Data.continuityResidual, flow, dx, dy]

theorem the_library_recovers_the_exact_retained_suction_equation (time x height : Real) :
    flow.retainedTangentialResidual time x height = 0 := by
  have actual := flow.full_and_retained_residuals_differ_by_actual_discarded_terms time x height
  rw [(the_suction_layer_solves_both_full_momentum_equations_and_continuity time x height).2.2.2.1] at actual
  simpa [flow, dxx, dx] using actual

theorem the_library_retains_nonzero_viscous_suction_balance (time x height : Real) :
    flow.NonvacuousControlledReductionAt time x height 0 := by
  have diffusion : flow.viscosity * dyy flow.tangential time x height ≠ 0 := by
    simp only [flow, dyy, dy, actual_second_derivative]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))
  have controlled := flow.primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
    (streamwiseBound := 0) (pressureError := 0)
    (the_suction_layer_solves_both_full_momentum_equations_and_continuity time x height)
    diffusion (by simp [flow, dxx, dx]) (by simp [flow, dx])
  simpa using controlled

theorem the_suction_profile_matches_the_constant_outer_stream (time x : Real) :
    Tendsto (flow.tangential time x) atTop (nhds 7) := by
  have decay : Tendsto (fun height : Real => Real.exp (-2 * height)) atTop (nhds 0) := by
    have scale : Tendsto (fun height : Real => 2 * height) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : Real) < 2)
    simpa only [neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp scale
  simpa only [sub_zero, mul_one] using
    ((tendsto_const_nhds : Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1)).sub decay).const_mul 7

theorem the_actual_wall_is_tangentially_adherent_but_permeable (time x : Real) :
    flow.tangential time x 0 = 0 ∧ flow.normal time x 0 = -6 / 5 ∧
      flow.normal time x 0 ≠ 0 := by
  norm_num [flow, velocity]

theorem the_actual_suction_profile_is_not_source_self_similar :
    flow.tangential 0 4 2 ≠ flow.tangential 0 1 1 := by
  norm_num [flow, velocity]

theorem exact_dynamics_and_outer_matching_do_not_supply_the_impermeable_similarity_problem :
    (∀ time x height, flow.NonvacuousControlledReductionAt time x height 0) ∧
      (∀ time x, flow.tangential time x 0 = 0 ∧
        Tendsto (flow.tangential time x) atTop (nhds 7)) ∧
      flow.normal 0 1 0 ≠ 0 ∧ flow.tangential 0 4 2 ≠ flow.tangential 0 1 1 :=
  ⟨the_library_retains_nonzero_viscous_suction_balance,
    fun time x => ⟨(the_actual_wall_is_tangentially_adherent_but_permeable time x).1,
      the_suction_profile_matches_the_constant_outer_stream time x⟩,
    (the_actual_wall_is_tangentially_adherent_but_permeable 0 1).2.2,
    the_actual_suction_profile_is_not_source_self_similar⟩

end

end SuctionLayerReuse

end PhysicsLogicConsumer.FluidCorrelations
