import PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Physical Boundary-Layer Limit Diagnostic

Prandtl's original pp. 486-488 distinguish small viscosity, thin layers and
retained flow patterns. This independently constructed, nondimensional
steady suction family tests the limit distinction using actual fields.
It is not Prandtl's impermeable flat plate or separated-wake solution:
the normal velocity at the wall is explicitly negative, not zero.
That normal boundary datum varies with epsilon; no fixed-data inviscid-limit
theorem is asserted.
The source's separated-flow-pattern transfer remains a separate input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.Prandtl1904.SingularLayerLimit

open PhysicsLogic.Framework.BoundaryLayerFieldReduction
open Filter Set
open scoped Topology

noncomputable section

def profile (speed epsilon y : Real) : Real :=
  speed * (1 - Real.exp (-y / epsilon))

def suctionLayer (speed epsilon : Real) : Data where
  density := 1
  viscosity := epsilon ^ 2
  tangential := fun _ _ y => profile speed epsilon y
  normal := fun _ _ _ => -epsilon
  pressure := fun _ _ _ => 0
  outerPressure := fun _ _ => 0
  outerTangential := fun _ _ => speed

theorem profile_has_actual_normal_derivative (speed epsilon y : Real) :
    HasDerivAt (profile speed epsilon)
      (speed * Real.exp (-y / epsilon) / epsilon) y := by
  have exponential := (((hasDerivAt_id' y).neg.div_const epsilon).exp)
  convert ((hasDerivAt_const y (1 : Real)).sub exponential).const_mul speed using 1
  dsimp [profile]
  ring

theorem profile_has_actual_second_normal_derivative (speed epsilon y : Real) :
    HasDerivAt (deriv (profile speed epsilon))
      (-speed * Real.exp (-y / epsilon) / epsilon ^ 2) y := by
  have formula : deriv (profile speed epsilon) =
      fun y => speed * Real.exp (-y / epsilon) / epsilon :=
    funext fun y => (profile_has_actual_normal_derivative speed epsilon y).deriv
  rw [formula]
  convert ((((hasDerivAt_id' y).neg.div_const epsilon).exp).const_mul speed).div_const epsilon using 1
  dsimp
  ring

theorem suction_layer_has_genuine_field_derivatives (speed epsilon time x y : Real) :
    (suctionLayer speed epsilon).RegularAt time x y := by
  have first := profile_has_actual_normal_derivative speed epsilon y
  have second := profile_has_actual_second_normal_derivative speed epsilon y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [FieldRegularAt, suctionLayer, dx, dy, deriv_const]
    exact ⟨by fun_prop, by fun_prop, first.differentiableAt, by fun_prop, second.differentiableAt⟩
  · simp only [FieldRegularAt, suctionLayer, dx, dy, deriv_const]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  · dsimp [suctionLayer]; fun_prop
  · dsimp [suctionLayer]; fun_prop
  · dsimp [suctionLayer]; fun_prop

theorem suction_layer_solves_full_steady_viscous_balances
    (speed : Real) {epsilon : Real} (positive : 0 < epsilon) (time x y : Real) :
    (suctionLayer speed epsilon).FullPlanarFlowAt time x y := by
  refine ⟨by norm_num [suctionLayer], by simpa [suctionLayer] using sq_pos_of_pos positive,
    suction_layer_has_genuine_field_derivatives speed epsilon time x y, ?_, ?_, ?_⟩
  · simp only [Data.fullTangentialResidual, Data.tangentialAcceleration,
      suctionLayer, dt, dx, dy, dxx, dyy, deriv_const,
      (profile_has_actual_normal_derivative speed epsilon y).deriv,
      (profile_has_actual_second_normal_derivative speed epsilon y).deriv]
    field_simp
    ring
  · simp [Data.fullNormalResidual, Data.normalMechanicalResidual, Data.normalAcceleration,
      suctionLayer, dt, dx, dy, dxx, dyy]
  · simp [Data.continuityResidual, suctionLayer, dx, dy]

theorem actual_profile_is_bounded_and_tangentially_wall_matched
    {speed epsilon : Real} (speedPositive : 0 < speed) (positive : 0 < epsilon)
    {y : Real} (nonnegative : 0 ≤ y) :
    0 ≤ profile speed epsilon y ∧ profile speed epsilon y < speed ∧
      profile speed epsilon 0 = 0 := by
  have exponential := Real.exp_pos (-y / epsilon)
  have upper : Real.exp (-y / epsilon) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonnegative) positive.le)
  refine ⟨mul_nonneg speedPositive.le (sub_nonneg.mpr upper), ?_, ?_⟩
  · dsimp [profile]
    nlinarith
  · simp [profile]

theorem shrinking_viscosity_and_normal_velocity (speed : Real) :
    Tendsto (fun epsilon => (suctionLayer speed epsilon).viscosity) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun epsilon => (suctionLayer speed epsilon).normal 0 0 0) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · simpa [suctionLayer] using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.pow 2) : Tendsto (fun epsilon : Real => epsilon ^ 2) (𝓝[>] 0) (𝓝 ((0 : Real) ^ 2)))
  · simpa [suctionLayer] using (tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id.neg : Tendsto (fun epsilon : Real => -epsilon) (𝓝[>] 0) (𝓝 (- (0 : Real))))

theorem shrinking_layer_recovers_outer_velocity_at_each_positive_point
    (speed : Real) {y : Real} (positive : 0 < y) :
    Tendsto (fun epsilon => profile speed epsilon y) (𝓝[>] 0) (𝓝 speed) := by
  have diverges : Tendsto (fun epsilon : Real => -y / epsilon) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos positive)
  have constant : Tendsto (fun _ : Real => (1 : Real)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  simpa [profile] using (constant.sub (Real.tendsto_exp_atBot.comp diverges)).const_mul speed

theorem actual_velocity_defect_bound_away_from_wall
    {speed epsilon distance y : Real} (speedPositive : 0 < speed)
    (positive : 0 < epsilon) (away : distance ≤ y) :
    |profile speed epsilon y - speed| ≤ speed * Real.exp (-distance / epsilon) := by
  have identity : profile speed epsilon y - speed = - (speed * Real.exp (-y / epsilon)) := by
    unfold profile; ring
  rw [identity, abs_neg, abs_of_pos (mul_pos speedPositive (Real.exp_pos _))]
  apply mul_le_mul_of_nonneg_left _ speedPositive.le
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg away) positive.le)

theorem shrinking_layer_recovers_outer_velocity_uniformly_away_from_wall
    {speed distance : Real} (speedPositive : 0 < speed) (away : 0 < distance) :
    TendstoUniformlyOn (profile speed) (fun _ => speed) (𝓝[>] 0) (Ici distance) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro tolerance positiveTolerance
  have diverges : Tendsto (fun epsilon : Real => -distance / epsilon) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos away)
  have vanishes := (Real.tendsto_exp_atBot.comp diverges).const_mul speed
  have small := vanishes.eventually (gt_mem_nhds (by simpa using positiveTolerance))
  filter_upwards [self_mem_nhdsWithin, small] with epsilon positive bound
  intro y member
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (actual_velocity_defect_bound_away_from_wall speedPositive positive member) bound

theorem moving_layer_coordinate_retains_a_nonzero_velocity_defect
    (speed : Real) {epsilon : Real} (positive : 0 < epsilon) :
    profile speed epsilon epsilon = speed * (1 - Real.exp (-1)) := by
  simp [profile, neg_div, div_self (ne_of_gt positive)]

theorem shrinking_layer_does_not_converge_uniformly_on_the_positive_half_line
    {speed : Real} (positive : 0 < speed) :
    ¬TendstoUniformlyOn (profile speed) (fun _ => speed) (𝓝[>] 0) (Ioi 0) := by
  intro uniform
  have defectPositive : 0 < speed * Real.exp (-1) := mul_pos positive (Real.exp_pos _)
  have close := (Metric.tendstoUniformlyOn_iff.mp uniform)
    (speed * Real.exp (-1)) defectPositive
  have eventuallyPositive : ∀ᶠ epsilon : Real in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
  obtain ⟨epsilon, epsilonPositive, estimate⟩ := (eventuallyPositive.and close).exists
  have impossible := estimate epsilon epsilonPositive
  rw [Real.dist_eq, abs_sub_comm,
    moving_layer_coordinate_retains_a_nonzero_velocity_defect speed epsilonPositive] at impossible
  have identity : speed * (1 - Real.exp (-1)) - speed = -(speed * Real.exp (-1)) := by ring
  rw [identity, abs_neg, abs_of_pos defectPositive] at impossible
  exact lt_irrefl _ impossible

theorem actual_wall_shear_and_inner_diffusion_have_different_scales
    (speed : Real) {epsilon : Real} (positive : 0 < epsilon) :
    (suctionLayer speed epsilon).viscosity * deriv (profile speed epsilon) 0 = speed * epsilon ∧
      (suctionLayer speed epsilon).viscosity * deriv (deriv (profile speed epsilon)) epsilon =
        -speed * Real.exp (-1) ∧
      (suctionLayer speed epsilon).normal 0 0 0 ≠ 0 := by
  rw [(profile_has_actual_normal_derivative speed epsilon 0).deriv,
    (profile_has_actual_second_normal_derivative speed epsilon epsilon).deriv]
  simp only [suctionLayer, neg_zero, zero_div, Real.exp_zero, mul_one,
    neg_div, div_self (ne_of_gt positive)]
  refine ⟨?_, ?_, neg_ne_zero.mpr (ne_of_gt positive)⟩ <;> field_simp

theorem actual_wall_shear_tends_to_zero (speed : Real) :
    Tendsto (fun epsilon => (suctionLayer speed epsilon).viscosity *
      deriv (profile speed epsilon) 0) (𝓝[>] 0) (𝓝 0) := by
  have linear : Tendsto (fun epsilon : Real => speed * epsilon) (𝓝[>] 0) (𝓝 0) := by
    have identity : Tendsto (fun epsilon : Real => epsilon) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using identity.const_mul speed
  apply linear.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon positive
  exact (actual_wall_shear_and_inner_diffusion_have_different_scales speed positive).1.symm

/-- This is a physical limit diagnostic, not the source's separated-wake claim. -/
def ShrinkingPhysicalLayerFamily (speed : Real) : Prop :=
  0 < speed ∧
    Tendsto (fun epsilon => (suctionLayer speed epsilon).viscosity) (𝓝[>] 0) (𝓝 0) ∧
    (∀ epsilon : Real, 0 < epsilon → ∀ time x y,
      (suctionLayer speed epsilon).FullPlanarFlowAt time x y) ∧
    (∀ y : Real, 0 < y → Tendsto (fun epsilon => profile speed epsilon y) (𝓝[>] 0) (𝓝 speed)) ∧
    (∀ epsilon : Real, 0 < epsilon → profile speed epsilon epsilon = speed * (1 - Real.exp (-1)))

theorem actual_suction_family_has_a_shrinking_physical_layer
    {speed : Real} (speedPositive : 0 < speed) :
    ShrinkingPhysicalLayerFamily speed :=
  ⟨speedPositive, (shrinking_viscosity_and_normal_velocity speed).1,
    fun _ positive => suction_layer_solves_full_steady_viscous_balances speed positive,
    fun _ positive => shrinking_layer_recovers_outer_velocity_at_each_positive_point speed positive,
    fun _ positive => moving_layer_coordinate_retains_a_nonzero_velocity_defect speed positive⟩

end
end PhysicsLogic.Papers.Prandtl1904.SingularLayerLimit
