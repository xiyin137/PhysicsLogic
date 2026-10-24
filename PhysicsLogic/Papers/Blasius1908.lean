import PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction
import PhysicsLogic.Paradigm.EffectiveTheory
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Blasius 1908

This module parses Heinrich Blasius's original *Grenzschichten in
Fluessigkeiten mit kleiner Reibung*. Blasius imports Prandtl's small-friction
program, repeats the thin-boundary-layer reduction, and then develops separate
steady and unsteady calculations. The famous flat-plate profile is only one
part of the paper.

The selected flat-plate ansatz gives actual stream-function velocities,
continuity, the exact momentum-to-profile reduction, and equivalent physical
boundary conditions. Ansatz selection and the reduced field equations remain
explicit inputs; equation covariance does not select a particular solution.
The earlier thin-layer reduction, series recurrences, asymptotic matching,
numerical constants, and separation calculations retain their own premises.
The checked deductions preserve the paper's
scope: truncated separation calculations are qualitative, the reduced
equations cover only the onset of separation, measured pressure data are not
supplied, and the accelerated-start correction appraises rather than proves
the accuracy of the other truncations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Blasius1908

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.TheoryModel

universe u

/-!
Original pp. 7-8: exact kinematics and the momentum-to-profile reduction
within the selected similarity ansatz. Scaling covariance of an equation
does not assert that every solution has this form. Positivity, one-sided
profile regularity, and the physical field equations remain explicit inputs.
-/
namespace FlatPlateSimilarityGeometry

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

noncomputable section

structure Data where
  density : Real
  viscosity : Real
  speed : Real
  profile : Real -> Real

namespace Data

theorem coefficient_over_root_has_derivative (coefficient x : Real) (positive : 0 < x) :
    HasDerivAt (fun x => coefficient / (2 * Real.sqrt x))
      (-(coefficient / (2 * Real.sqrt x)) / (2 * x)) x := by
  have rootPositive := Real.sqrt_pos.2 positive
  have rootSquare := Real.sq_sqrt positive.le
  have actual := (hasDerivAt_const x coefficient).div
    ((Real.hasDerivAt_sqrt positive.ne').const_mul 2) (by positivity)
  convert actual using 1
  field_simp
  rw [rootSquare]
  ring

def PhysicalParameters (data : Data) : Prop :=
  0 < data.density /\ 0 < data.viscosity /\ 0 < data.speed

def first (data : Data) : Real -> Real := derivWithin data.profile (Ici 0)
def second (data : Data) : Real -> Real := derivWithin data.first (Ici 0)
def third (data : Data) : Real -> Real := derivWithin data.second (Ici 0)

def ProfileRegular (data : Data) : Prop :=
  forall eta, 0 <= eta ->
    DifferentiableWithinAt Real data.profile (Ici 0) eta /\
      DifferentiableWithinAt Real data.first (Ici 0) eta /\
        DifferentiableWithinAt Real data.second (Ici 0) eta

def amplitude (data : Data) : Real := Real.sqrt (data.viscosity * data.speed / data.density)
def waveNumber (data : Data) : Real := Real.sqrt (data.density * data.speed / data.viscosity)
def scale (data : Data) (x : Real) : Real := data.waveNumber / (2 * Real.sqrt x)
def eta (data : Data) (x y : Real) : Real := data.scale x * y
def stream (data : Data) (x y : Real) : Real :=
  data.amplitude * Real.sqrt x * data.profile (data.eta x y)
def tangential (data : Data) (x y : Real) : Real := data.speed / 2 * data.first (data.eta x y)
def normal (data : Data) (x y : Real) : Real :=
  data.amplitude / (2 * Real.sqrt x) *
    (data.eta x y * data.first (data.eta x y) - data.profile (data.eta x y))

def fields (data : Data) : PhysicsLogic.Framework.BoundaryLayerFieldReduction.Data where
  density := data.density
  viscosity := data.viscosity
  tangential := fun _ => data.tangential
  normal := fun _ => data.normal
  pressure := fun _ _ _ => 0
  outerPressure := fun _ _ => 0
  outerTangential := fun _ _ => data.speed

theorem physical_scales_are_positive (data : Data) (physical : data.PhysicalParameters) :
    0 < data.amplitude /\ 0 < data.waveNumber := by
  rcases physical with ⟨rho, mu, speed⟩
  constructor <;> dsimp [amplitude, waveNumber] <;> positivity

theorem physical_scales_retain_the_same_fluid (data : Data) (physical : data.PhysicalParameters) :
    data.amplitude ^ 2 = data.viscosity * data.speed / data.density /\
      data.waveNumber ^ 2 = data.density * data.speed / data.viscosity /\
        data.amplitude * data.waveNumber = data.speed := by
  obtain ⟨rho, mu, speed⟩ := physical
  have a : data.amplitude ^ 2 = data.viscosity * data.speed / data.density := by
    apply Real.sq_sqrt
    positivity
  have b : data.waveNumber ^ 2 = data.density * data.speed / data.viscosity := by
    apply Real.sq_sqrt
    positivity
  refine ⟨a, b, ?_⟩
  have product : (data.amplitude * data.waveNumber) ^ 2 = data.speed ^ 2 := by
    rw [mul_pow, a, b]
    field_simp
  have positive := mul_pos (data.physical_scales_are_positive ⟨rho, mu, speed⟩).1
    (data.physical_scales_are_positive ⟨rho, mu, speed⟩).2
  nlinarith

theorem scale_positive (data : Data) (physical : data.PhysicalParameters)
    (x : Real) (downstream : 0 < x) : 0 < data.scale x := by
  have wave := (data.physical_scales_are_positive physical).2
  unfold scale
  positivity

theorem interior_profile_derivatives (data : Data) (regular : data.ProfileRegular)
    (eta : Real) (positive : 0 < eta) :
    HasDerivAt data.profile (data.first eta) eta /\
      HasDerivAt data.first (data.second eta) eta /\
        HasDerivAt data.second (data.third eta) eta := by
  obtain ⟨first, second, third⟩ := regular eta positive.le
  have neighborhood : Ici (0 : Real) ∈ nhds eta := Ici_mem_nhds positive
  exact ⟨first.hasDerivWithinAt.hasDerivAt neighborhood,
    second.hasDerivWithinAt.hasDerivAt neighborhood,
    third.hasDerivWithinAt.hasDerivAt neighborhood⟩

theorem scale_has_actual_streamwise_derivative (data : Data) (x : Real) (positive : 0 < x) :
    HasDerivAt data.scale (-data.scale x / (2 * x)) x := by
  exact coefficient_over_root_has_derivative data.waveNumber x positive

theorem transverse_coordinate_has_actual_derivative (data : Data) (x y : Real) :
    HasDerivAt (data.eta x) (data.scale x) y := by
  simpa only [eta, mul_one] using (hasDerivAt_id y).const_mul (data.scale x)

theorem streamwise_coordinate_has_actual_derivative (data : Data) (x y : Real)
    (positive : 0 < x) :
    HasDerivAt (fun x => data.eta x y) (-data.eta x y / (2 * x)) x := by
  convert (data.scale_has_actual_streamwise_derivative x positive).mul_const y using 1
  dsimp [eta]
  ring

theorem scale_squared_uses_the_actual_streamwise_distance (data : Data)
    (x : Real) (positive : 0 < x) : data.scale x ^ 2 = data.waveNumber ^ 2 / (4 * x) := by
  unfold scale
  rw [div_pow, mul_pow, Real.sq_sqrt positive.le]
  norm_num

theorem stream_amplitude_and_coordinate_scale_fix_the_velocity (data : Data)
    (physical : data.PhysicalParameters) (x : Real) (positive : 0 < x) :
    data.amplitude * Real.sqrt x * data.scale x = data.speed / 2 := by
  have rootPositive := Real.sqrt_pos.2 positive
  have product := (data.physical_scales_retain_the_same_fluid physical).2.2
  unfold scale
  field_simp
  nlinarith [product]

theorem stream_transverse_derivative_is_the_actual_tangential_velocity (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (data.stream x) (data.tangential x y) y := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  have profile := (data.interior_profile_derivatives regular (data.eta x y) positive).1
  have actual := (profile.comp y (data.transverse_coordinate_has_actual_derivative x y)).const_mul
    (data.amplitude * Real.sqrt x)
  convert actual using 1
  dsimp [tangential]
  calc
    _ = (data.amplitude * Real.sqrt x * data.scale x) * data.first (data.eta x y) := by
      rw [data.stream_amplitude_and_coordinate_scale_fix_the_velocity physical x downstream]
    _ = _ := by ring

theorem actual_tangential_streamwise_derivative (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (fun x => data.tangential x y)
      (-data.speed * data.eta x y * data.second (data.eta x y) / (4 * x)) x := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  have first := (data.interior_profile_derivatives regular (data.eta x y) positive).2.1
  convert (first.comp x (data.streamwise_coordinate_has_actual_derivative x y downstream)).const_mul
    (data.speed / 2) using 1
  ring

theorem actual_tangential_transverse_derivative (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (data.tangential x)
      (data.speed / 2 * data.second (data.eta x y) * data.scale x) y := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  have first := (data.interior_profile_derivatives regular (data.eta x y) positive).2.1
  convert (first.comp y (data.transverse_coordinate_has_actual_derivative x y)).const_mul
    (data.speed / 2) using 1
  ring

theorem stream_streamwise_derivative_is_minus_the_actual_normal_velocity (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (fun x => data.stream x y) (-data.normal x y) x := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  have profile := (data.interior_profile_derivatives regular (data.eta x y) positive).1
  have actual := ((Real.hasDerivAt_sqrt downstream.ne').const_mul data.amplitude).mul
    (profile.comp x (data.streamwise_coordinate_has_actual_derivative x y downstream))
  convert actual using 1
  have rootPositive := Real.sqrt_pos.2 downstream
  have rootSquare := Real.sq_sqrt downstream.le
  dsimp [normal]
  field_simp
  rw [rootSquare]
  ring

theorem actual_normal_transverse_derivative (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (data.normal x)
      (data.amplitude / (2 * Real.sqrt x) * data.eta x y *
        data.second (data.eta x y) * data.scale x) y := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  obtain ⟨profile, first, _⟩ := data.interior_profile_derivatives regular (data.eta x y) positive
  have coordinate := data.transverse_coordinate_has_actual_derivative x y
  have actual := ((coordinate.mul (first.comp y coordinate)).sub (profile.comp y coordinate)).const_mul
    (data.amplitude / (2 * Real.sqrt x))
  convert actual using 1
  dsimp only [Function.comp_def]
  ring

theorem actual_normal_streamwise_derivative (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (fun x => data.normal x y)
      (data.amplitude / (2 * Real.sqrt x) / (2 * x) *
        (data.profile (data.eta x y) - data.eta x y * data.first (data.eta x y) -
          data.eta x y ^ 2 * data.second (data.eta x y))) x := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  obtain ⟨profile, first, _⟩ := data.interior_profile_derivatives regular (data.eta x y) positive
  have coordinate := data.streamwise_coordinate_has_actual_derivative x y downstream
  have prefactor := coefficient_over_root_has_derivative data.amplitude x downstream
  have actual := prefactor.mul ((coordinate.mul (first.comp x coordinate)).sub (profile.comp x coordinate))
  convert actual using 1
  dsimp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply]
  ring

theorem normal_prefactor_and_coordinate_scale_use_the_same_speed (data : Data)
    (physical : data.PhysicalParameters) (x : Real) (downstream : 0 < x) :
    data.amplitude / (2 * Real.sqrt x) * data.scale x = data.speed / (4 * x) := by
  have rootPositive := Real.sqrt_pos.2 downstream
  have rootSquare := Real.sq_sqrt downstream.le
  have product := (data.physical_scales_retain_the_same_fluid physical).2.2
  unfold scale
  field_simp
  rw [rootSquare]
  nlinarith [product]

theorem viscosity_and_coordinate_scale_retain_the_momentum_coefficient (data : Data)
    (physical : data.PhysicalParameters) (x : Real) (downstream : 0 < x) :
    data.viscosity * data.scale x ^ 2 = data.density * data.speed / (4 * x) := by
  rw [data.scale_squared_uses_the_actual_streamwise_distance x downstream,
    (data.physical_scales_retain_the_same_fluid physical).2.1]
  have mu := physical.2.1
  field_simp

theorem the_actual_similarity_fields_are_incompressible (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    data.fields.continuityResidual 0 x y = 0 := by
  change deriv (fun x => data.tangential x y) x + deriv (data.normal x) y = 0
  rw [(data.actual_tangential_streamwise_derivative physical regular x y downstream above).deriv,
    (data.actual_normal_transverse_derivative physical regular x y downstream above).deriv]
  have coefficient := data.normal_prefactor_and_coordinate_scale_use_the_same_speed physical x downstream
  calc
    _ = -data.speed * data.eta x y * data.second (data.eta x y) / (4 * x) +
        (data.amplitude / (2 * Real.sqrt x) * data.scale x) *
          data.eta x y * data.second (data.eta x y) := by ring
    _ = 0 := by rw [coefficient]; ring

theorem actual_tangential_second_transverse_derivative (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (fun y => deriv (data.tangential x) y)
      (data.speed / 2 * data.third (data.eta x y) * data.scale x ^ 2) y := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  have second := (data.interior_profile_derivatives regular (data.eta x y) positive).2.2
  have actual := ((second.comp y (data.transverse_coordinate_has_actual_derivative x y)).const_mul
    (data.speed / 2)).mul_const (data.scale x)
  have same : (fun z => deriv (data.tangential x) z) =ᶠ[nhds y]
      (fun z => data.speed / 2 * data.second (data.eta x z) * data.scale x) := by
    filter_upwards [Ioi_mem_nhds above] with z hz
    exact (data.actual_tangential_transverse_derivative physical regular x z downstream hz).deriv
  convert actual.congr_of_eventuallyEq same using 1
  ring

theorem actual_normal_second_transverse_derivative (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    HasDerivAt (fun y => deriv (data.normal x) y)
      (data.amplitude / (2 * Real.sqrt x) * data.scale x ^ 2 *
        (data.second (data.eta x y) + data.eta x y * data.third (data.eta x y))) y := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  have second := (data.interior_profile_derivatives regular (data.eta x y) positive).2.2
  have coordinate := data.transverse_coordinate_has_actual_derivative x y
  have actual := (((coordinate.const_mul (data.amplitude / (2 * Real.sqrt x))).mul
    (second.comp y coordinate)).mul_const (data.scale x))
  have same : (fun z => deriv (data.normal x) z) =ᶠ[nhds y]
      (fun z => data.amplitude / (2 * Real.sqrt x) * data.eta x z *
        data.second (data.eta x z) * data.scale x) := by
    filter_upwards [Ioi_mem_nhds above] with z hz
    exact (data.actual_normal_transverse_derivative physical regular x z downstream hz).deriv
  convert actual.congr_of_eventuallyEq same using 1
  dsimp only [Function.comp_def]
  ring

theorem actual_similarity_fields_have_the_required_interior_regularity (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    data.fields.RegularAt 0 x y := by
  have positive := mul_pos (data.scale_positive physical x downstream) above
  obtain ⟨profile, first, second⟩ := data.interior_profile_derivatives regular (data.eta x y) positive
  have coordinate := data.streamwise_coordinate_has_actual_derivative x y downstream
  have profileX := (profile.comp x coordinate).differentiableAt
  have firstX := (first.comp x coordinate).differentiableAt
  have secondX := (second.comp x coordinate).differentiableAt
  have coordinateX := coordinate.differentiableAt
  have prefactor := (coefficient_over_root_has_derivative data.amplitude x downstream).differentiableAt
  have ux : DifferentiableAt Real
      (fun z => -data.speed * data.eta z y * data.second (data.eta z y) / (4 * z)) x := by
    fun_prop (disch := positivity)
  have vx : DifferentiableAt Real
      (fun z => data.amplitude / (2 * Real.sqrt z) / (2 * z) *
        (data.profile (data.eta z y) - data.eta z y * data.first (data.eta z y) -
          data.eta z y ^ 2 * data.second (data.eta z y))) x := by
    fun_prop (disch := positivity)
  have sameU : (fun z => deriv (fun x => data.tangential x y) z) =ᶠ[nhds x]
      (fun z => -data.speed * data.eta z y * data.second (data.eta z y) / (4 * z)) := by
    filter_upwards [Ioi_mem_nhds downstream] with z hz
    exact (data.actual_tangential_streamwise_derivative physical regular z y hz above).deriv
  have sameV : (fun z => deriv (fun x => data.normal x y) z) =ᶠ[nhds x]
      (fun z => data.amplitude / (2 * Real.sqrt z) / (2 * z) *
        (data.profile (data.eta z y) - data.eta z y * data.first (data.eta z y) -
          data.eta z y ^ 2 * data.second (data.eta z y))) := by
    filter_upwards [Ioi_mem_nhds downstream] with z hz
    exact (data.actual_normal_streamwise_derivative physical regular z y hz above).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨differentiableAt_const _,
      (data.actual_tangential_streamwise_derivative physical regular x y downstream above).differentiableAt,
      (data.actual_tangential_transverse_derivative physical regular x y downstream above).differentiableAt,
      (sameU.differentiableAt_iff).mpr ux,
      (data.actual_tangential_second_transverse_derivative physical regular x y downstream above).differentiableAt⟩
  · exact ⟨differentiableAt_const _,
      (data.actual_normal_streamwise_derivative physical regular x y downstream above).differentiableAt,
      (data.actual_normal_transverse_derivative physical regular x y downstream above).differentiableAt,
      (sameV.differentiableAt_iff).mpr vx,
      (data.actual_normal_second_transverse_derivative physical regular x y downstream above).differentiableAt⟩
  all_goals exact differentiableAt_const _

theorem actual_momentum_residual_is_the_original_profile_equation (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    data.fields.retainedTangentialResidual 0 x y =
      -(data.density * data.speed ^ 2 / (8 * x)) *
        (data.profile (data.eta x y) * data.second (data.eta x y) + data.third (data.eta x y)) := by
  change data.density * (deriv (fun _ : Real => data.tangential x y) 0 +
      data.tangential x y * deriv (fun x => data.tangential x y) x +
        data.normal x y * deriv (data.tangential x) y) + deriv (fun _ : Real => (0 : Real)) x -
          data.viscosity * deriv (fun y => deriv (data.tangential x) y) y = _
  rw [deriv_const, deriv_const,
    (data.actual_tangential_streamwise_derivative physical regular x y downstream above).deriv,
    (data.actual_tangential_transverse_derivative physical regular x y downstream above).deriv,
    (data.actual_tangential_second_transverse_derivative physical regular x y downstream above).deriv]
  dsimp only [tangential, normal]
  calc
    _ = data.density *
        (-data.speed ^ 2 / (8 * x) * data.eta x y * data.first (data.eta x y) * data.second (data.eta x y) +
          data.speed / 2 * (data.amplitude / (2 * Real.sqrt x) * data.scale x) *
            (data.eta x y * data.first (data.eta x y) - data.profile (data.eta x y)) * data.second (data.eta x y)) -
        data.speed / 2 * (data.viscosity * data.scale x ^ 2) * data.third (data.eta x y) := by ring
    _ = _ := by
      rw [data.normal_prefactor_and_coordinate_scale_use_the_same_speed physical x downstream,
        data.viscosity_and_coordinate_scale_retain_the_momentum_coefficient physical x downstream]
      ring

theorem the_retained_momentum_equation_is_equivalent_to_the_profile_ode (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (x y : Real) (downstream : 0 < x) (above : 0 < y) :
    data.fields.retainedTangentialResidual 0 x y = 0 ↔
      data.profile (data.eta x y) * data.second (data.eta x y) = -data.third (data.eta x y) := by
  rw [data.actual_momentum_residual_is_the_original_profile_equation physical regular x y downstream above]
  have coefficient : 0 < data.density * data.speed ^ 2 / (8 * x) := by
    obtain ⟨rho, mu, speed⟩ := physical
    positivity
  rw [mul_eq_zero, or_iff_right (neg_ne_zero.mpr coefficient.ne')]
  constructor <;> intro equation <;> linarith

theorem wall_adherence_is_equivalent_to_the_two_profile_wall_values (data : Data)
    (physical : data.PhysicalParameters) (x : Real) (downstream : 0 < x) :
    (data.tangential x 0 = 0 /\ data.normal x 0 = 0) ↔
      (data.profile 0 = 0 /\ data.first 0 = 0) := by
  have speed : 0 < data.speed / 2 := by have h := physical.2.2; positivity
  have amplitude : 0 < data.amplitude / (2 * Real.sqrt x) := by
    have h := (data.physical_scales_are_positive physical).1
    positivity
  constructor
  · rintro ⟨u, v⟩
    have hu : data.speed / 2 * data.first 0 = 0 := by simpa [tangential, eta] using u
    have hv : data.amplitude / (2 * Real.sqrt x) * (-data.profile 0) = 0 := by
      simpa [normal, eta] using v
    exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left amplitude.ne'),
      (mul_eq_zero.mp hu).resolve_left speed.ne'⟩
  · rintro ⟨profile, first⟩
    simp [tangential, normal, eta, profile, first]

theorem outer_velocity_matching_is_equivalent_to_the_original_profile_normalization (data : Data)
    (physical : data.PhysicalParameters) (x : Real) (downstream : 0 < x) :
    Tendsto (data.tangential x) atTop (nhds data.speed) ↔
      Tendsto data.first atTop (nhds 2) := by
  have scale := data.scale_positive physical x downstream
  have speed := physical.2.2
  constructor
  · intro matching
    have stretch : Tendsto (fun eta : Real => (data.scale x)⁻¹ * eta) atTop atTop :=
      tendsto_id.const_mul_atTop (inv_pos.mpr scale)
    have value := (matching.comp stretch).const_mul (2 / data.speed)
    have coordinate (eta : Real) : data.eta x ((data.scale x)⁻¹ * eta) = eta := by
      dsimp [Data.eta]
      field_simp
    convert value using 1
    · funext eta
      dsimp [tangential, Function.comp_def]
      rw [coordinate]
      field_simp
    · congr 1
      field_simp
  · intro matching
    have stretch : Tendsto (data.eta x) atTop atTop :=
      tendsto_id.const_mul_atTop scale
    convert (matching.comp stretch).const_mul (data.speed / 2) using 1
    simp

theorem the_similarity_coordinate_is_unchanged_by_the_source_scaling (data : Data)
    (lambda x y : Real) (dilation : 0 < lambda) (downstream : 0 < x) :
    data.eta (lambda ^ 2 * x) (lambda * y) = data.eta x y := by
  have root : Real.sqrt (lambda ^ 2 * x) = lambda * Real.sqrt x := by
    rw [Real.sqrt_mul (sq_nonneg lambda), Real.sqrt_sq_eq_abs, abs_of_pos dilation]
  have rootPositive := Real.sqrt_pos.2 downstream
  dsimp [eta, scale]
  rw [root]
  field_simp

theorem the_selected_ansatz_has_the_actual_similarity_weights (data : Data)
    (lambda x y : Real) (dilation : 0 < lambda) (downstream : 0 < x) :
    data.tangential (lambda ^ 2 * x) (lambda * y) = data.tangential x y /\
      data.stream (lambda ^ 2 * x) (lambda * y) = lambda * data.stream x y /\
        lambda * data.normal (lambda ^ 2 * x) (lambda * y) = data.normal x y := by
  have coordinate := data.the_similarity_coordinate_is_unchanged_by_the_source_scaling lambda x y dilation downstream
  have root : Real.sqrt (lambda ^ 2 * x) = lambda * Real.sqrt x := by
    rw [Real.sqrt_mul (sq_nonneg lambda), Real.sqrt_sq_eq_abs, abs_of_pos dilation]
  have rootPositive := Real.sqrt_pos.2 downstream
  refine ⟨?_, ?_, ?_⟩
  · simp only [tangential, coordinate]
  · simp only [stream, coordinate, root]
    ring
  · simp only [normal, coordinate, root]
    field_simp

def InteriorProfileEquation (data : Data) : Prop :=
  forall eta, 0 < eta -> data.profile eta * data.second eta = -data.third eta

def InteriorMomentumEquation (data : Data) : Prop :=
  forall x y, 0 < x -> 0 < y -> data.fields.retainedTangentialResidual 0 x y = 0

theorem the_whole_interior_flow_and_profile_equations_are_equivalent (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular) :
    data.InteriorMomentumEquation ↔ data.InteriorProfileEquation := by
  constructor
  · intro momentum eta positive
    have scale := data.scale_positive physical 1 (by norm_num)
    have above : 0 < eta / data.scale 1 := div_pos positive scale
    have coordinate : data.eta 1 (eta / data.scale 1) = eta := by
      dsimp [Data.eta]
      field_simp
    have equation := (data.the_retained_momentum_equation_is_equivalent_to_the_profile_ode
      physical regular 1 (eta / data.scale 1) (by norm_num) above).mp
        (momentum 1 (eta / data.scale 1) (by norm_num) above)
    simpa only [coordinate] using equation
  · intro profile x y downstream above
    exact (data.the_retained_momentum_equation_is_equivalent_to_the_profile_ode
      physical regular x y downstream above).mpr
        (profile (data.eta x y) (mul_pos (data.scale_positive physical x downstream) above))

theorem the_interior_ode_extends_to_the_actual_one_sided_wall_derivative (data : Data)
    (regular : data.ProfileRegular) (equation : data.InteriorProfileEquation) :
    data.profile 0 * data.second 0 = -data.third 0 := by
  have wall := regular 0 (by norm_num)
  have secondContinuous : ContinuousWithinAt data.second (Ioi 0) 0 :=
    wall.2.2.continuousWithinAt.mono Ioi_subset_Ici_self
  have profileContinuous : ContinuousWithinAt data.profile (Ioi 0) 0 :=
    wall.1.continuousWithinAt.mono Ioi_subset_Ici_self
  have differentiated : DifferentiableOn Real data.second (Ioi 0) := by
    intro eta positive
    exact (data.interior_profile_derivatives regular eta positive).2.2.differentiableAt.differentiableWithinAt
  have limitingEquation : Tendsto (fun eta => -(data.profile eta * data.second eta))
      (nhdsWithin 0 (Ioi 0)) (nhds (-(data.profile 0 * data.second 0))) :=
    (profileContinuous.mul secondContinuous).neg
  have same : (fun eta => deriv data.second eta) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun eta => -(data.profile eta * data.second eta)) := by
    filter_upwards [self_mem_nhdsWithin] with eta positive
    rw [(data.interior_profile_derivatives regular eta positive).2.2.deriv]
    linarith [equation eta positive]
  have derivativeLimit : Tendsto (fun eta => deriv data.second eta)
      (nhdsWithin 0 (Ioi 0)) (nhds (-(data.profile 0 * data.second 0))) :=
    limitingEquation.congr' same.symm
  have actual := hasDerivWithinAt_Ici_of_tendsto_deriv differentiated secondContinuous
    self_mem_nhdsWithin derivativeLimit
  have value := actual.derivWithin (uniqueDiffWithinAt_Ici (0 : Real))
  change data.profile 0 * data.second 0 = -derivWithin data.second (Ici 0) 0
  rw [value]
  ring

theorem the_actual_momentum_equation_gives_the_full_original_profile_equation (data : Data)
    (physical : data.PhysicalParameters) (regular : data.ProfileRegular)
    (momentum : data.InteriorMomentumEquation) :
    forall eta, 0 <= eta -> data.profile eta * data.second eta = -data.third eta := by
  have interior := (data.the_whole_interior_flow_and_profile_equations_are_equivalent physical regular).mp momentum
  intro eta nonnegative
  rcases eq_or_lt_of_le nonnegative with atWall | positive
  · subst eta
    exact data.the_interior_ode_extends_to_the_actual_one_sided_wall_derivative regular interior
  · exact interior eta positive

end Data
end
end FlatPlateSimilarityGeometry

structure Blasius1908Types where
  Fluid : Type u
  Body : Type u
  Flow : Type u
  Region : Type u
  Boundary : Type u
  Layer : Type u
  Equation : Type u
  PressureProfile : Type u
  VelocityProfile : Type u
  Friction : Type u
  Thickness : Type u
  Expansion : Type u
  Approximation : Type u
  Constant : Type u
  DragValue : Type u
  Location : Type u
  TimeValue : Type u
  Distance : Type u
  Resistance : Type u
  Figure : Type u
  Description : Type u
  Observable : Type u
  Value : Type u
  Accuracy : Type u
  Component : Type u
  Activity : Type u
  Organization : Type u
  Phenomenon : Type u
  Regime : Type u

/--
Selected real-valued content of Blasius's original p. 15 flat-plate drag
calculation. The readout keeps the bounded profile constant, local wall
stress, one-face integral, and rounded two-face drag formula paper-local.
-/
structure FlatPlateDragFormulaReadout where
  profileConstantValue : Real
  viscosityValue : Real
  densityValue : Real
  freeStreamSpeedValue : Real
  plateWidthValue : Real
  plateLengthValue : Real
  wallStressValueAt : Real -> Real
  oneFaceDragValue : Real
  reportedTwoSidedDragValue : Real

namespace FlatPlateDragFormulaReadout

/-- Positive physical domain for the p. 15 square-root and plate-drag
formulas. The wall coordinate is quantified separately because the local
stress diverges at the idealized leading edge. -/
def FormulaDomainAt (readout : FlatPlateDragFormulaReadout) : Prop :=
  0 < readout.profileConstantValue /\
    0 < readout.viscosityValue /\
      0 < readout.densityValue /\
        0 < readout.freeStreamSpeedValue /\
          0 < readout.plateWidthValue /\
            0 < readout.plateLengthValue

/-- Original p. 15: the matched profile calculation brackets Blasius's
dimensionless constant between 1.326 and 1.327. -/
def ProfileConstantBoundAt (readout : FlatPlateDragFormulaReadout) : Prop :=
  (1326 : Real) / 1000 <= readout.profileConstantValue /\
    readout.profileConstantValue <= (1327 : Real) / 1000

/--
Original p. 15: at positive distance x from the leading edge, the wall stress
is `(alpha / 4) * sqrt(k rho ubar^3) / sqrt(x)`.
-/
def WallStressFormulaAt (readout : FlatPlateDragFormulaReadout) : Prop :=
  forall coordinate, 0 < coordinate ->
    readout.wallStressValueAt coordinate =
      readout.profileConstantValue / 4 *
        Real.sqrt
          (readout.viscosityValue * readout.densityValue *
            readout.freeStreamSpeedValue ^ 3) /
          Real.sqrt coordinate

/--
Original p. 15: integrating the wall stress over one plate face gives
`(alpha / 2) * b * sqrt(k rho l ubar^3)`.
-/
def OneFaceIntegratedDragFormulaAt
    (readout : FlatPlateDragFormulaReadout) : Prop :=
  readout.oneFaceDragValue =
    readout.profileConstantValue / 2 * readout.plateWidthValue *
      Real.sqrt
        (readout.viscosityValue * readout.densityValue *
          readout.plateLengthValue * readout.freeStreamSpeedValue ^ 3)

/--
Original p. 15: after doubling for water on both sides of the plate, Blasius
prints the rounded coefficient 1.327.
-/
def ReportedTwoSidedDragFormulaAt
    (readout : FlatPlateDragFormulaReadout) : Prop :=
  readout.reportedTwoSidedDragValue =
    (1327 : Real) / 1000 * readout.plateWidthValue *
      Real.sqrt
        (readout.viscosityValue * readout.densityValue *
          readout.plateLengthValue * readout.freeStreamSpeedValue ^ 3)

/-- The p. 15 source chain is retained before the named drag output is used. -/
def SourceFormulaAt (readout : FlatPlateDragFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ProfileConstantBoundAt /\
      readout.WallStressFormulaAt /\
        readout.OneFaceIntegratedDragFormulaAt /\
          readout.ReportedTwoSidedDragFormulaAt

/-- Doubling the one-face integral gives the exact alpha-based two-face
coefficient before Blasius rounds it to 1.327. -/
theorem one_face_integral_doubles_to_exact_alpha_drag
    (readout : FlatPlateDragFormulaReadout)
    (oneFace : readout.OneFaceIntegratedDragFormulaAt) :
    2 * readout.oneFaceDragValue =
      readout.profileConstantValue * readout.plateWidthValue *
        Real.sqrt
          (readout.viscosityValue * readout.densityValue *
            readout.plateLengthValue * readout.freeStreamSpeedValue ^ 3) := by
  rw [oneFace]
  ring

/-- The printed rounded coefficient is an upper bound for the exact
alpha-based two-face value under Blasius's stated bracket. -/
theorem rounded_two_sided_drag_bounds_exact_alpha_drag
    (readout : FlatPlateDragFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (bound : readout.ProfileConstantBoundAt)
    (oneFace : readout.OneFaceIntegratedDragFormulaAt)
    (reported : readout.ReportedTwoSidedDragFormulaAt) :
    2 * readout.oneFaceDragValue <= readout.reportedTwoSidedDragValue := by
  rcases domain with
    ⟨_constantPositive, viscosityPositive, densityPositive, speedPositive,
      widthPositive, lengthPositive⟩
  have speedCubedPositive :
      0 < readout.freeStreamSpeedValue ^ 3 :=
    pow_pos speedPositive 3
  have radicandPositive :
      0 <
        readout.viscosityValue * readout.densityValue *
          readout.plateLengthValue * readout.freeStreamSpeedValue ^ 3 := by
    exact
      mul_pos
        (mul_pos (mul_pos viscosityPositive densityPositive) lengthPositive)
        speedCubedPositive
  have rootPositive :
      0 <
        Real.sqrt
          (readout.viscosityValue * readout.densityValue *
            readout.plateLengthValue * readout.freeStreamSpeedValue ^ 3) :=
    Real.sqrt_pos.2 radicandPositive
  have scaleNonnegative :
      0 <=
        readout.plateWidthValue *
          Real.sqrt
            (readout.viscosityValue * readout.densityValue *
              readout.plateLengthValue * readout.freeStreamSpeedValue ^ 3) :=
    le_of_lt (mul_pos widthPositive rootPositive)
  have coefficientBound :
      readout.profileConstantValue *
          (readout.plateWidthValue *
            Real.sqrt
              (readout.viscosityValue * readout.densityValue *
                readout.plateLengthValue *
                  readout.freeStreamSpeedValue ^ 3)) <=
        (1327 : Real) / 1000 *
          (readout.plateWidthValue *
            Real.sqrt
              (readout.viscosityValue * readout.densityValue *
                readout.plateLengthValue *
                  readout.freeStreamSpeedValue ^ 3)) :=
    mul_le_mul_of_nonneg_right bound.2 scaleNonnegative
  calc
    2 * readout.oneFaceDragValue =
        readout.profileConstantValue * readout.plateWidthValue *
          Real.sqrt
            (readout.viscosityValue * readout.densityValue *
              readout.plateLengthValue *
                readout.freeStreamSpeedValue ^ 3) :=
      readout.one_face_integral_doubles_to_exact_alpha_drag oneFace
    _ = readout.profileConstantValue *
          (readout.plateWidthValue *
            Real.sqrt
              (readout.viscosityValue * readout.densityValue *
                readout.plateLengthValue *
                  readout.freeStreamSpeedValue ^ 3)) := by ring
    _ <= (1327 : Real) / 1000 *
          (readout.plateWidthValue *
            Real.sqrt
              (readout.viscosityValue * readout.densityValue *
                readout.plateLengthValue *
                  readout.freeStreamSpeedValue ^ 3)) :=
      coefficientBound
    _ = (1327 : Real) / 1000 * readout.plateWidthValue *
          Real.sqrt
            (readout.viscosityValue * readout.densityValue *
              readout.plateLengthValue *
                readout.freeStreamSpeedValue ^ 3) := by ring
    _ = readout.reportedTwoSidedDragValue := by
      symm
      exact reported

namespace Countermodels

def NamedFlatPlateDragCalculationAt
    (readout : FlatPlateDragFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedFlatPlateDragCalculation :
    FlatPlateDragFormulaReadout where
  profileConstantValue := 1
  viscosityValue := 1
  densityValue := 1
  freeStreamSpeedValue := 1
  plateWidthValue := 1
  plateLengthValue := 1
  wallStressValueAt := fun _coordinate => 1
  oneFaceDragValue := 1
  reportedTwoSidedDragValue := 1

/-- A named drag calculation need not retain the coefficient bracket, wall
stress, one-face integral, or rounded two-face formula. -/
theorem named_flat_plate_drag_calculation_does_not_supply_source_formulas :
    NamedFlatPlateDragCalculationAt wrongNamedFlatPlateDragCalculation /\
      ¬wrongNamedFlatPlateDragCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedFlatPlateDragCalculationAt, FormulaDomainAt,
      wrongNamedFlatPlateDragCalculation]
  intro sourceFormula
  have bound := sourceFormula.2.1
  norm_num [ProfileConstantBoundAt, wrongNamedFlatPlateDragCalculation]
    at bound

end Countermodels

end FlatPlateDragFormulaReadout

inductive BlasiusTheory where
  | incompressibleViscousHydrodynamics
deriving DecidableEq, Repr

inductive BlasiusModel where
  | thinBoundaryLayerMechanics
  | completePotentialBodyFlow
deriving DecidableEq, Repr

inductive BlasiusWorld where
  | representedLowFrictionFluid
deriving DecidableEq, Repr

/-- Blasius's imported-program order-counting derivation. -/
inductive BlasiusBoundaryLayerDerivation where
  | importedPrandtlProgramOrderCounting

inductive BlasiusStatusClaim where
  | thinLayerReduction
  | flatPlateDragLaw
  | qualitativeSeparationOnset
  | quantitativeCylinderSeparationAngle
  | developedSeparatedWake
  | convergenceOfEverySeries
  | suppliedMeasuredPressure
deriving DecidableEq, Repr

inductive BlasiusModelClaim where
  | smallFrictionProgram
  | thinLayerReduction
  | separationMechanism
  | flatPlateSimilarity
  | flatPlateDrag
  | steadySeparation
  | impulsiveSeparation
  | acceleratedSeparation
  | cylinderApplications
  | qualifiedScope
deriving DecidableEq, Repr

/-!
Paper-local data and proposition-valued relation families. No field stores a
proof of an imported calculation or a desired conclusion.
-/
structure BlasiusFramework (T : Blasius1908Types) where
  selectedFluid : T.Fluid

  arbitraryBody : T.Body
  flatPlate : T.Body
  circularCylinder : T.Body

  fullViscousFlow : T.Flow
  outerPotentialFlow : T.Flow
  boundaryLayerFlow : T.Flow
  flatPlateFlow : T.Flow
  steadyBodyFlow : T.Flow
  impulsiveStartFlow : T.Flow
  acceleratedStartFlow : T.Flow
  developedSeparatedFlow : T.Flow

  freeFluidRegion : T.Region
  wallLayerRegion : T.Region
  developedWakeRegion : T.Region

  solidBoundary : T.Boundary
  plateBoundary : T.Boundary
  cylinderBoundary : T.Boundary
  transitionLayer : T.Layer

  fullViscousMomentumEquation : T.Equation
  incompressibilityEquation : T.Equation
  reducedBoundaryMomentumEquation : T.Equation
  reducedContinuityEquation : T.Equation
  flatPlateProfileEquation : T.Equation

  outerPressureProfile : T.PressureProfile
  flatPlatePressureProfile : T.PressureProfile
  measuredPressureProfile : T.PressureProfile
  wallVelocityProfile : T.VelocityProfile
  outerVelocityProfile : T.VelocityProfile
  scaledNormalVelocityProfile : T.VelocityProfile
  flatPlateSimilarityProfile : T.VelocityProfile
  flatPlateSimilarityValue : ℝ -> ℝ
  boundaryLayerTangentialVelocityValue : ℝ -> ℝ -> ℝ
  boundaryLayerNormalVelocityValue : ℝ -> ℝ -> ℝ
  outerTangentialVelocityValue : ℝ -> ℝ
  outerPressureValueAt : T.PressureProfile -> ℝ -> ℝ
  unsteadyBoundaryFieldData : BoundaryLayerFieldReduction.Data
  unsteadyBoundaryFieldDomain : Set (Real × Real × Real)
  boundaryFieldSnapshotTimeValue : Real
  separationLocationCoordinateValueAt : T.Location -> ℝ
  selectedPressureProbeTransitTimeValue : ℝ
  selectedNearWallProbeNormalCoordinateValue : ℝ
  selectedReverseFlowProbeStreamwiseCoordinateValue : ℝ

  selectedSmallFriction : T.Friction
  selectedLayerThickness : T.Thickness

  flatPlatePowerSeries : T.Expansion
  flatPlateAsymptoticExpansion : T.Expansion
  steadyVelocityExpansion : T.Expansion
  steadyBoundaryExpansion : T.Expansion
  impulsiveTimeExpansion : T.Expansion
  acceleratedTimeExpansion : T.Expansion
  acceleratedCorrectionExpansion : T.Expansion

  lowerOrderSeparationApproximation : T.Approximation
  correctedSeparationApproximation : T.Approximation

  boundedProfileConstant : T.Constant
  selectedPlateDrag : T.DragValue
  profileConstantValueAt : T.Constant -> Real
  dragValueAt : T.DragValue -> Real
  selectedViscosityValue : Real
  selectedFluidDensityValue : Real
  selectedFreeStreamSpeedValue : Real
  selectedPlateWidthValue : Real
  selectedPlateLengthValue : Real
  selectedSteadySeparationLocation : T.Location
  pressureMinimumLocation : T.Location
  impulsiveSeparationTime : T.TimeValue
  acceleratedSeparationTime : T.TimeValue
  impulsiveTravelDistance : T.Distance
  acceleratedTravelDistance : T.Distance
  pressureResistance : T.Resistance
  frictionResistance : T.Resistance
  totalResistance : T.Resistance
  cylinderFlowFigure : T.Figure

  lowerOrderDescription : T.Description
  correctedDescription : T.Description
  thinLayerDescription : T.Description
  completePotentialDescription : T.Description
  helmholtzJetDescription : T.Description
  separationTimeObservable : T.Observable
  tenPercentAccuracy : T.Accuracy

  wallLayerComponent : T.Component
  frictionalRetardationActivity : T.Activity
  pressureImposedLayerOrganization : T.Organization
  separationOnsetPhenomenon : T.Phenomenon

  smallFrictionRegime : T.Regime
  thinLayerRegime : T.Regime
  flatPlateRegime : T.Regime
  steadySeparationRegime : T.Regime
  impulsiveStartRegime : T.Regime
  acceleratedStartRegime : T.Regime
  cylinderRegime : T.Regime
  developedWakeRegime : T.Regime

  potentialDescriptionSatisfiesAdherenceAt :
    T.Description -> T.Boundary -> T.Regime -> Prop
  potentialDescriptionGeneratesBoundaryVorticityAt :
    T.Description -> T.Boundary -> T.Regime -> Prop
  potentialDescriptionExplainsSeparationAt :
    T.Description -> T.Body -> T.Regime -> Prop
  helmholtzJetJoinsPotentialFlowsNonanalyticallyAt :
    T.Description -> T.Regime -> Prop
  helmholtzJetAssumesZeroPressureBoundaryAt :
    T.Description -> T.Regime -> Prop
  physicalBoundaryPressureNonzeroAt : T.Boundary -> T.Regime -> Prop
  physicalBoundaryPressureCanVaryAt : T.Boundary -> T.Regime -> Prop
  helmholtzConstructionUsesPhysicalPressureBoundaryAt :
    T.Description -> T.Regime -> Prop
  frictionSmallAt : T.Friction -> T.Flow -> T.Regime -> Prop
  fullMomentumEquationGovernsFlowAt : T.Equation -> T.Flow -> T.Regime -> Prop
  prandtlReducedProgramImportedAt : T.Equation -> T.Regime -> Prop
  completePotentialFlowRecoveredAt : T.Flow -> T.Regime -> Prop
  separationTransformsOuterFlowAt : T.Flow -> T.Regime -> Prop

  twoDimensionalAt : T.Flow -> T.Regime -> Prop
  boundaryCoordinatesUsedAt : T.Boundary -> T.Regime -> Prop
  fluidAdheresToBoundaryAt : T.Fluid -> T.Boundary -> T.Regime -> Prop
  tangentialVelocityMatchesWallAt :
    T.VelocityProfile -> T.Boundary -> T.Regime -> Prop
  transitionLayerThinAt :
    T.Layer -> T.Boundary -> T.Thickness -> T.Regime -> Prop
  thicknessScalesWithFrictionAt :
    T.Thickness -> T.Friction -> T.Regime -> Prop
  normalVelocityLowerOrderAt :
    T.VelocityProfile -> T.Friction -> T.Regime -> Prop
  streamwiseDiffusionNeglectedAt : T.Equation -> T.Regime -> Prop
  curvatureContributionRetainedInNormalMomentumAt :
    T.Equation -> T.Regime -> Prop
  transversePressureDifferenceNegligibleAt : T.Layer -> T.Regime -> Prop
  outerPressureImposedOnLayerAt :
    T.PressureProfile -> T.Layer -> T.Regime -> Prop
  reductionYieldsMomentumEquationAt :
    T.Equation -> T.Equation -> T.Layer -> T.Regime -> Prop
  reductionYieldsContinuityEquationAt :
    T.Equation -> T.Equation -> T.Layer -> T.Regime -> Prop
  reducedEquationsCoupledAt :
    T.Equation -> T.Equation -> T.Flow -> T.Regime -> Prop
  wallAndOuterBoundaryConditionsHoldAt :
    T.VelocityProfile -> T.VelocityProfile -> T.Flow -> T.Regime -> Prop
  boundaryVelocityValuesRepresentSelectedFlowAt :
    BoundaryLayerVelocityMatchingReadout -> T.VelocityProfile ->
      T.VelocityProfile -> T.Flow -> T.Regime -> Prop
  unsteadyFieldsRepresentLayerFlowAt :
    BoundaryLayerFieldReduction.Data -> Set (Real × Real × Real) ->
      T.Flow -> T.Regime -> Prop

  pressureAccelerationSharedAcrossLayerAt :
    T.PressureProfile -> T.Layer -> T.Regime -> Prop
  nearWallVelocityLowerAt : T.Layer -> T.Regime -> Prop
  returnFlowAndJetFormationFollowAt : T.Flow -> T.Regime -> Prop
  displacementAndWakeFeedBackOnPressureAt : T.Flow -> T.Regime -> Prop
  prescribedPotentialPressureQuantitativelySufficientAt :
    T.PressureProfile -> T.Regime -> Prop
  measuredPressureRequiredAt : T.Body -> T.Regime -> Prop
  measuredPressureSuppliedAt : T.PressureProfile -> T.Regime -> Prop

  componentInOrganizationAt :
    T.Component -> T.Organization -> T.Regime -> Prop
  activityOfComponentAt : T.Activity -> T.Component -> T.Regime -> Prop
  organizationRealizedAt : T.Organization -> T.Regime -> Prop
  organizationProducesPhenomenonAt :
    T.Organization -> T.Phenomenon -> T.Regime -> Prop
  predictsPhenomenonAt : T.Phenomenon -> T.Regime -> Prop

  plateParallelToStreamAt : T.Body -> T.Regime -> Prop
  pressureGradientZeroAt : T.PressureProfile -> T.Regime -> Prop
  separationExpectedAt : T.Flow -> T.Regime -> Prop
  similarityValueRepresentsProfileAt :
    (ℝ -> ℝ) -> T.VelocityProfile -> T.Regime -> Prop
  powerSeriesSolvesNearWallAt :
    T.Expansion -> T.Equation -> T.Regime -> Prop
  asymptoticExpansionSolvesFarFieldAt :
    T.Expansion -> T.Equation -> T.Regime -> Prop
  expansionsMatchedThroughSecondDerivativeAt :
    T.Expansion -> T.Expansion -> T.Regime -> Prop
  matchingYieldsProfileAt :
    T.Expansion -> T.Expansion -> T.VelocityProfile -> T.Regime -> Prop
  profileErrorBoundedAt : T.VelocityProfile -> T.Regime -> Prop
  numericalConstantBoundedAt : T.Constant -> T.Regime -> Prop
  dragCalculationYieldsAt :
    T.VelocityProfile -> T.Constant -> T.DragValue -> T.Body -> T.Regime -> Prop
  exactModernProfileConstantClaimedAt : T.Constant -> T.Regime -> Prop

  outerVelocityExpandedLocallyAt :
    T.VelocityProfile -> T.Expansion -> T.Regime -> Prop
  expansionTruncatedToFirstAndThirdPowersAt : T.Expansion -> T.Regime -> Prop
  truncatedExpansionRepresentsSeparationQualitativelyAt :
    T.Expansion -> T.Regime -> Prop
  coefficientCalculationYieldsBoundaryExpansionAt :
    T.Expansion -> T.Expansion -> T.Regime -> Prop
  separationCriterionYieldsLocationAt :
    T.Expansion -> T.Location -> T.Regime -> Prop
  separationLiesAfterPressureMinimumAt :
    T.Location -> T.Location -> T.Regime -> Prop
  separationFractionCalculatedAt : T.Location -> T.Regime -> Prop
  departureAngleCalculatedAt : T.Expansion -> T.Regime -> Prop
  truncatedSteadyCalculationQuantitativelyExactAt :
    T.Expansion -> T.Regime -> Prop
  departureAngleReliableAt : T.Expansion -> T.Regime -> Prop

  bodyStartsImpulsivelyAt : T.Body -> T.Regime -> Prop
  initialPotentialFlowReachedAt : T.Flow -> T.Regime -> Prop
  initialLayerThicknessZeroAt : T.Layer -> T.Regime -> Prop
  diffusionDominatesFirstResponseAt : T.Flow -> T.Regime -> Prop
  convectiveTermsSupplyCorrectionAt : T.Flow -> T.Regime -> Prop
  smallTimeExpansionCalculatedAt :
    T.Flow -> T.Expansion -> T.Regime -> Prop
  impulsiveSeparationConditionYieldsTimeAt :
    T.Expansion -> T.TimeValue -> T.Regime -> Prop
  onsetResultAppliesToArbitraryCrossSectionAt :
    T.TimeValue -> T.Body -> T.Regime -> Prop
  thinLayerDescriptionValidAt : T.Description -> T.Regime -> Prop
  developedSeparatedRegionCalculatedAt : T.Flow -> T.Regime -> Prop

  impulsiveStartMayInterruptFluidAt : T.Body -> T.Regime -> Prop
  bodyUniformlyAcceleratedAt : T.Body -> T.Regime -> Prop
  firstTwoPressureTermsRetainedAt : T.Expansion -> T.Regime -> Prop
  greenCalculationYieldsCorrectionAt :
    T.Expansion -> T.Expansion -> T.Regime -> Prop
  correctedSeparationEquationHasZeroAt :
    T.Expansion -> T.TimeValue -> T.Regime -> Prop
  correctionConfirmsExistenceAt : T.Expansion -> T.Regime -> Prop
  lowerOrderErrorAppraisedAt :
    T.Approximation -> T.Approximation -> T.Accuracy -> T.Regime -> Prop
  allSeriesConvergeAt : T.Regime -> Prop

  observableInAt : T.Observable -> T.Regime -> Prop
  descriptionPredicts : T.Description -> T.Observable -> T.Value -> Prop
  descriptionsAgreeWithin : T.Accuracy -> T.Value -> T.Value -> Prop
  descriptionValidAt : T.Description -> T.Regime -> Prop

  cylinderPotentialVelocitySpecifiedAt :
    T.Body -> T.VelocityProfile -> T.Regime -> Prop
  steadyCylinderEstimateYieldsLocationAt :
    T.Expansion -> T.Location -> T.Regime -> Prop
  transientCylinderCalculationYieldsOnsetAt :
    T.TimeValue -> T.Distance -> T.Regime -> Prop
  reducedOnsetIndependentOfVelocityDensityFrictionAt :
    T.TimeValue -> T.Distance -> T.Regime -> Prop
  layerThicknessIndependentOfFrictionAt : T.Thickness -> T.Regime -> Prop
  resistanceIndependentOfFrictionAt : T.Resistance -> T.Regime -> Prop
  pressureResistanceCalculationYieldsAt :
    T.Flow -> T.Resistance -> T.Regime -> Prop
  pressureTermEqualsDoubleDisplacedFluidInertiaAt :
    T.Resistance -> T.Regime -> Prop
  frictionResistanceCalculationYieldsAt :
    T.Flow -> T.Resistance -> T.Regime -> Prop
  resistanceComponentsComposeAt :
    T.Resistance -> T.Resistance -> T.Resistance -> T.Regime -> Prop
  reducedVariablesYieldFlowFigureAt :
    T.Flow -> T.Figure -> T.Regime -> Prop
  figureQuantitativelyAccurateAt : T.Figure -> T.Regime -> Prop

  statusClaimEstablishedAt : BlasiusStatusClaim -> T.Regime -> Prop

  modelOfTheory : BlasiusModel -> BlasiusTheory -> Prop
  modelRepresentsWorldAt : BlasiusModel -> BlasiusWorld -> T.Regime -> Prop
  modelEntailsClaimAt : BlasiusModel -> BlasiusModelClaim -> T.Regime -> Prop
  theoryEntailsClaimAt : BlasiusTheory -> BlasiusModelClaim -> T.Regime -> Prop
  claimTrueInWorldAt : BlasiusWorld -> BlasiusModelClaim -> T.Regime -> Prop

namespace BlasiusFramework

variable {T : Blasius1908Types}

/-! ## Printed pressure-rise, reverse-flow, and wall-shear conditions -/

noncomputable def outerPressureStreamwiseDerivativeValueAt
    (framework : BlasiusFramework T)
    (profile : T.PressureProfile) (coordinate : ℝ) : ℝ :=
  deriv (framework.outerPressureValueAt profile) coordinate

/-- Original pp. 4-5: pressure rises along the actual outer-flow direction,
both in its local directional derivative and at a later physical probe. -/
def FlowDirectedAdversePressureRiseAt
    (framework : BlasiusFramework T)
    (profile : T.PressureProfile) (location : T.Location) : Prop :=
  let coordinate := framework.separationLocationCoordinateValueAt location
  let outerVelocity := framework.outerTangentialVelocityValue coordinate
  0 < framework.selectedPressureProbeTransitTimeValue ∧
    DifferentiableAt ℝ (framework.outerPressureValueAt profile) coordinate ∧
      0 < outerVelocity *
          framework.outerPressureStreamwiseDerivativeValueAt
            profile coordinate ∧
        framework.outerPressureValueAt profile coordinate <
          framework.outerPressureValueAt profile
            (coordinate + outerVelocity *
              framework.selectedPressureProbeTransitTimeValue)

def adversePressureRiseAt
    (framework : BlasiusFramework T)
    (profile : T.PressureProfile) (boundary : T.Boundary)
    (regime : T.Regime) : Prop :=
  profile = framework.outerPressureProfile ∧
    boundary = framework.solidBoundary ∧
      regime = framework.steadySeparationRegime ∧
        framework.FlowDirectedAdversePressureRiseAt
          profile framework.selectedSteadySeparationLocation

/-- The selected near-wall sample has reversed relative to its still-moving
outer flow at a point downstream of the selected separation location. -/
def nearWallFlowReversesBeforeOuterFlowAt
    (framework : BlasiusFramework T)
    (layer : T.Layer) (regime : T.Regime) : Prop :=
  layer = framework.transitionLayer ∧
    regime = framework.steadySeparationRegime ∧
      0 < framework.selectedNearWallProbeNormalCoordinateValue ∧
        0 <
          (framework.selectedReverseFlowProbeStreamwiseCoordinateValue -
            framework.separationLocationCoordinateValueAt
              framework.selectedSteadySeparationLocation) *
            framework.outerTangentialVelocityValue
              (framework.separationLocationCoordinateValueAt
                framework.selectedSteadySeparationLocation) ∧
          framework.boundaryLayerTangentialVelocityValue
              framework.selectedReverseFlowProbeStreamwiseCoordinateValue
              framework.selectedNearWallProbeNormalCoordinateValue *
            framework.outerTangentialVelocityValue
              framework.selectedReverseFlowProbeStreamwiseCoordinateValue < 0

noncomputable def wallNormalTangentialVelocityDerivativeValueAt
    (framework : BlasiusFramework T)
    (streamwiseCoordinate normalCoordinate : ℝ) : ℝ :=
  derivWithin
    (framework.boundaryLayerTangentialVelocityValue streamwiseCoordinate)
    (Set.Ici 0) normalCoordinate

/-- Original p. 5 characterizes separation by the actual one-sided wall
derivative `du/dy = 0` at `y = 0`, not by an uninterpreted shear label. -/
def zeroWallShearDefinesSeparationOnsetAt
    (framework : BlasiusFramework T)
    (flow : T.Flow) (boundary : T.Boundary) (regime : T.Regime) : Prop :=
  flow = framework.steadyBodyFlow ∧
    boundary = framework.solidBoundary ∧
      regime = framework.steadySeparationRegime ∧
        DifferentiableWithinAt ℝ
            (framework.boundaryLayerTangentialVelocityValue
              (framework.separationLocationCoordinateValueAt
                framework.selectedSteadySeparationLocation))
            (Set.Ici 0) 0 ∧
          framework.wallNormalTangentialVelocityDerivativeValueAt
            (framework.separationLocationCoordinateValueAt
              framework.selectedSteadySeparationLocation) 0 = 0

theorem flow_directed_pressure_rise_has_aligned_velocity_and_gradient
    (framework : BlasiusFramework T)
    (rise : framework.FlowDirectedAdversePressureRiseAt
      framework.outerPressureProfile framework.selectedSteadySeparationLocation) :
    let coordinate := framework.separationLocationCoordinateValueAt
      framework.selectedSteadySeparationLocation
    (0 < framework.outerTangentialVelocityValue coordinate ∧
      0 < framework.outerPressureStreamwiseDerivativeValueAt
        framework.outerPressureProfile coordinate) ∨
    (framework.outerTangentialVelocityValue coordinate < 0 ∧
      framework.outerPressureStreamwiseDerivativeValueAt
        framework.outerPressureProfile coordinate < 0) := by
  exact mul_pos_iff.mp rise.2.2.1

/-! ## Printed general thin-layer velocity boundary conditions -/

/-- Original p. 4 selects a stationary wall, so both wall velocity
components are zero before any flat-plate specialization. -/
def selectedBoundaryVelocityMatchingReadout
    (framework : BlasiusFramework T) :
    BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue := framework.boundaryLayerTangentialVelocityValue
  normalVelocityValue := framework.boundaryLayerNormalVelocityValue
  wallTangentialVelocityValue := fun _coordinate => 0
  wallNormalVelocityValue := fun _coordinate => 0
  outerTangentialVelocityValue := framework.outerTangentialVelocityValue

/-- Original p. 4: `u(x,0)=0`, `v(x,0)=0`, and the tangential velocity
recovers the selected outer profile away from the solid boundary. -/
def PrintedThinLayerVelocityBoundaryConditionsFormulaAt
    (framework : BlasiusFramework T) : Prop :=
  framework.boundaryVelocityValuesRepresentSelectedFlowAt
      framework.selectedBoundaryVelocityMatchingReadout
        framework.wallVelocityProfile framework.outerVelocityProfile
          framework.boundaryLayerFlow framework.thinLayerRegime ∧
    BoundaryLayerVelocityMatchingReadout.HasStationaryNoSlipAndOuterMatchingAt
      framework.selectedBoundaryVelocityMatchingReadout

/-! ## Printed flat-plate similarity boundary-value problem -/

/-- The unsteady field interpretation and the earlier selected velocity snapshot describe
the same source model; neither density nor viscosity is independently reassignable. -/
def UnsteadyFieldRepresentationAt (framework : BlasiusFramework T) : Prop :=
  framework.unsteadyFieldsRepresentLayerFlowAt
      framework.unsteadyBoundaryFieldData framework.unsteadyBoundaryFieldDomain
      framework.boundaryLayerFlow framework.thinLayerRegime ∧
    framework.unsteadyBoundaryFieldData.density = framework.selectedFluidDensityValue ∧
      framework.unsteadyBoundaryFieldData.viscosity = framework.selectedViscosityValue ∧
        (∀ x y, framework.unsteadyBoundaryFieldData.tangential
          framework.boundaryFieldSnapshotTimeValue x y =
            framework.boundaryLayerTangentialVelocityValue x y) ∧
          (∀ x y, framework.unsteadyBoundaryFieldData.normal
            framework.boundaryFieldSnapshotTimeValue x y =
              framework.boundaryLayerNormalVelocityValue x y) ∧
            (∀ x, framework.unsteadyBoundaryFieldData.outerPressure
              framework.boundaryFieldSnapshotTimeValue x =
                framework.outerPressureValueAt framework.outerPressureProfile x) ∧
              ∀ x, framework.unsteadyBoundaryFieldData.outerTangential
                framework.boundaryFieldSnapshotTimeValue x =
                  framework.outerTangentialVelocityValue x

/-- Original p. 5: the actual unsteady retained momentum equation, continuity,
and imposed outer Euler acceleration, on an inhabited physical coordinate patch. -/
def PrintedUnsteadyBoundaryLayerEquationsAt (framework : BlasiusFramework T) : Prop :=
  framework.UnsteadyFieldRepresentationAt ∧
    (∃ x y, (framework.boundaryFieldSnapshotTimeValue, x, y) ∈
      framework.unsteadyBoundaryFieldDomain) ∧
      0 < framework.unsteadyBoundaryFieldData.density ∧
        0 < framework.unsteadyBoundaryFieldData.viscosity ∧
          ∀ time x y, (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain ->
            0 ≤ y ∧ framework.unsteadyBoundaryFieldData.RegularAt time x y ∧
              framework.unsteadyBoundaryFieldData.retainedTangentialResidual time x y = 0 ∧
                framework.unsteadyBoundaryFieldData.continuityResidual time x y = 0 ∧
                  framework.unsteadyBoundaryFieldData.OuterEulerPressureAt time x

/-- First derivative of Blasius's dimensionless flat-plate profile value. -/
noncomputable def flatPlateFirstSimilarityDerivativeValueAt
    (framework : BlasiusFramework T) (coordinate : ℝ) : ℝ :=
  derivWithin framework.flatPlateSimilarityValue (Set.Ici 0) coordinate

/-- Second derivative of Blasius's dimensionless flat-plate profile value. -/
noncomputable def flatPlateSecondSimilarityDerivativeValueAt
    (framework : BlasiusFramework T) (coordinate : ℝ) : ℝ :=
  derivWithin
    (fun coordinate' =>
      framework.flatPlateFirstSimilarityDerivativeValueAt coordinate')
    (Set.Ici 0)
    coordinate

/-- Third derivative of Blasius's dimensionless flat-plate profile value. -/
noncomputable def flatPlateThirdSimilarityDerivativeValueAt
    (framework : BlasiusFramework T) (coordinate : ℝ) : ℝ :=
  derivWithin
    (fun coordinate' =>
      framework.flatPlateSecondSimilarityDerivativeValueAt coordinate')
    (Set.Ici 0)
    coordinate

/-- Regularity needed for the printed derivatives to denote genuine
derivatives on the physical nonnegative similarity-coordinate domain. -/
def FlatPlateSimilarityRegularityAt
    (framework : BlasiusFramework T) : Prop :=
  ∀ coordinate, 0 ≤ coordinate ->
    DifferentiableWithinAt ℝ framework.flatPlateSimilarityValue
        (Set.Ici 0) coordinate ∧
      DifferentiableWithinAt ℝ
          (fun coordinate' =>
            framework.flatPlateFirstSimilarityDerivativeValueAt coordinate')
          (Set.Ici 0) coordinate ∧
        DifferentiableWithinAt ℝ
          (fun coordinate' =>
            framework.flatPlateSecondSimilarityDerivativeValueAt coordinate')
          (Set.Ici 0) coordinate

/-- Original printed p. 8: with Blasius's normalization, the dimensionless
profile satisfies zeta * zeta'' = -zeta''' for nonnegative similarity
coordinate. -/
def PrintedFlatPlateProfileEquationFormulaAt
    (framework : BlasiusFramework T) : Prop :=
  ∀ coordinate, 0 ≤ coordinate ->
    framework.flatPlateSimilarityValue coordinate *
        framework.flatPlateSecondSimilarityDerivativeValueAt coordinate =
      -framework.flatPlateThirdSimilarityDerivativeValueAt coordinate

/-- Original printed p. 8: zeta(0) = 0, zeta'(0) = 0, and
zeta'(infinity) = 2. The infinity condition is represented as the
nonnegative-coordinate far-field limit. -/
def PrintedFlatPlateBoundaryConditionsFormulaAt
    (framework : BlasiusFramework T) : Prop :=
  framework.flatPlateSimilarityValue 0 = 0 ∧
    framework.flatPlateFirstSimilarityDerivativeValueAt 0 = 0 ∧
      Filter.Tendsto
        (fun coordinate =>
          framework.flatPlateFirstSimilarityDerivativeValueAt coordinate)
        Filter.atTop (nhds 2)

/-- The literal flat-plate boundary-value problem is tied to the selected
profile object rather than left behind an abstract equation name. -/
def PrintedFlatPlateBoundaryValueProblemFormulaAt
    (framework : BlasiusFramework T) : Prop :=
  framework.similarityValueRepresentsProfileAt
      framework.flatPlateSimilarityValue framework.flatPlateSimilarityProfile
        framework.flatPlateRegime ∧
    framework.FlatPlateSimilarityRegularityAt ∧
      framework.PrintedFlatPlateProfileEquationFormulaAt ∧
        framework.PrintedFlatPlateBoundaryConditionsFormulaAt

/-- Original p. 7 includes the factor one-half in the similarity coordinate. -/
noncomputable def flatPlateSimilarityScale
    (framework : BlasiusFramework T) (x : Real) : Real :=
  Real.sqrt (framework.selectedFluidDensityValue * framework.selectedFreeStreamSpeedValue /
    framework.selectedViscosityValue) / (2 * Real.sqrt x)

noncomputable def flatPlateSimilarityCoordinateAt
    (framework : BlasiusFramework T) (x y : Real) : Real :=
  framework.flatPlateSimilarityScale x * y

noncomputable def flatPlateStreamFunctionValue
    (framework : BlasiusFramework T) (x y : Real) : Real :=
  Real.sqrt (framework.selectedViscosityValue * framework.selectedFreeStreamSpeedValue /
    framework.selectedFluidDensityValue) * Real.sqrt x *
      framework.flatPlateSimilarityValue (framework.flatPlateSimilarityCoordinateAt x y)

noncomputable def flatPlateTangentialValue
    (framework : BlasiusFramework T) (x y : Real) : Real :=
  framework.selectedFreeStreamSpeedValue / 2 *
    framework.flatPlateFirstSimilarityDerivativeValueAt (framework.flatPlateSimilarityCoordinateAt x y)

noncomputable def flatPlateNormalValue
    (framework : BlasiusFramework T) (x y : Real) : Real :=
  Real.sqrt (framework.selectedViscosityValue * framework.selectedFreeStreamSpeedValue /
    framework.selectedFluidDensityValue) / (2 * Real.sqrt x) *
      (framework.flatPlateSimilarityCoordinateAt x y *
        framework.flatPlateFirstSimilarityDerivativeValueAt (framework.flatPlateSimilarityCoordinateAt x y) -
          framework.flatPlateSimilarityValue (framework.flatPlateSimilarityCoordinateAt x y))

noncomputable def actualFlatPlateWall
    (framework : BlasiusFramework T) : PlanarWallTraction.Data where
  dynamicViscosity := framework.selectedViscosityValue
  width := framework.selectedPlateWidthValue
  length := framework.selectedPlateLengthValue
  tangential := framework.flatPlateTangentialValue
  normal := framework.flatPlateNormalValue

noncomputable def actualFlatPlateFields
    (framework : BlasiusFramework T) : BoundaryLayerFieldReduction.Data where
  density := framework.selectedFluidDensityValue
  viscosity := framework.selectedViscosityValue
  tangential := fun _time => framework.flatPlateTangentialValue
  normal := fun _time => framework.flatPlateNormalValue
  pressure := fun _time _x _y => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => framework.selectedFreeStreamSpeedValue

noncomputable def flatPlateSimilarityData
    (framework : BlasiusFramework T) : FlatPlateSimilarityGeometry.Data where
  density := framework.selectedFluidDensityValue
  viscosity := framework.selectedViscosityValue
  speed := framework.selectedFreeStreamSpeedValue
  profile := framework.flatPlateSimilarityValue

/-- The downstream half-plane includes the wall but not the singular leading
edge. The selected fields are stationary, so time is unrestricted. -/
def flatPlateSimilarityFieldDomain : Set (Real × Real × Real) :=
  {point | 0 < point.2.1 ∧ 0 ≤ point.2.2}

/-- Original p. 7 selects the similarity solution. Equation covariance alone
does not supply this representation of the physical flow. -/
def SelectedFlatPlateSimilarityInputs (framework : BlasiusFramework T) : Prop :=
  framework.unsteadyFieldsRepresentLayerFlowAt framework.actualFlatPlateFields
      flatPlateSimilarityFieldDomain framework.flatPlateFlow framework.flatPlateRegime ∧
    framework.similarityValueRepresentsProfileAt framework.flatPlateSimilarityValue
      framework.flatPlateSimilarityProfile framework.flatPlateRegime ∧
    framework.flatPlateSimilarityData.PhysicalParameters ∧
    framework.FlatPlateSimilarityRegularityAt ∧
    (∀ x y, 0 < x -> 0 < y ->
      framework.actualFlatPlateFields.retainedTangentialResidual 0 x y = 0) ∧
    (∀ x, 0 < x ->
      framework.flatPlateTangentialValue x 0 = 0 ∧ framework.flatPlateNormalValue x 0 = 0) ∧
    (∀ x, 0 < x -> Filter.Tendsto (framework.flatPlateTangentialValue x)
      Filter.atTop (nhds framework.selectedFreeStreamSpeedValue))

/-- Mechanical similarity is the actual weighted scaling of the selected
coordinate and fields, not a freely interpreted assertion about a flow. -/
def mechanicalSimilarityReducesVariablesAt (framework : BlasiusFramework T)
    (flow : T.Flow) (regime : T.Regime) : Prop :=
  framework.unsteadyFieldsRepresentLayerFlowAt framework.actualFlatPlateFields
      flatPlateSimilarityFieldDomain flow regime ∧
    framework.flatPlateSimilarityData.PhysicalParameters ∧
    ∀ dilation x y, 0 < dilation -> 0 < x -> 0 ≤ y ->
      framework.flatPlateSimilarityCoordinateAt (dilation ^ 2 * x) (dilation * y) =
        framework.flatPlateSimilarityCoordinateAt x y ∧
      framework.flatPlateTangentialValue (dilation ^ 2 * x) (dilation * y) =
        framework.flatPlateTangentialValue x y ∧
      framework.flatPlateStreamFunctionValue (dilation ^ 2 * x) (dilation * y) =
        dilation * framework.flatPlateStreamFunctionValue x y ∧
      dilation * framework.flatPlateNormalValue (dilation ^ 2 * x) (dilation * y) =
        framework.flatPlateNormalValue x y

/-- Original pp. 7-8: the retained momentum equation and the printed profile
ODE are equivalent on the physical interior for these same fields. -/
def similarityReductionYieldsEquationAt (framework : BlasiusFramework T)
    (flow : T.Flow) (equation : T.Equation) (regime : T.Regime) : Prop :=
  equation = framework.flatPlateProfileEquation ∧
    framework.unsteadyFieldsRepresentLayerFlowAt framework.actualFlatPlateFields
      flatPlateSimilarityFieldDomain flow regime ∧
    framework.FlatPlateSimilarityRegularityAt ∧
    ∀ x y, 0 < x -> 0 < y ->
      (framework.actualFlatPlateFields.retainedTangentialResidual 0 x y = 0 ↔
        framework.flatPlateSimilarityValue (framework.flatPlateSimilarityCoordinateAt x y) *
          framework.flatPlateSecondSimilarityDerivativeValueAt
            (framework.flatPlateSimilarityCoordinateAt x y) =
          -framework.flatPlateThirdSimilarityDerivativeValueAt
            (framework.flatPlateSimilarityCoordinateAt x y))

def profileBoundaryConditionsHoldAt (framework : BlasiusFramework T)
    (equation : T.Equation) (profile : T.VelocityProfile) (regime : T.Regime) : Prop :=
  equation = framework.flatPlateProfileEquation ∧
    framework.similarityValueRepresentsProfileAt framework.flatPlateSimilarityValue profile regime ∧
    framework.PrintedFlatPlateBoundaryConditionsFormulaAt

/-- The similarity reduction concerns the fields constructed from the same
profile. Interior regularity, stream-function identities, and continuity are
derived from the selected ansatz; the wall uses one-sided derivatives. -/
def ActualFlatPlateFieldRealizationAt (framework : BlasiusFramework T) : Prop :=
  0 < framework.selectedViscosityValue ∧ 0 < framework.selectedFluidDensityValue ∧
    0 < framework.selectedFreeStreamSpeedValue ∧
      (∀ x, 0 < x → Filter.Tendsto (framework.flatPlateTangentialValue x)
        Filter.atTop (nhds framework.selectedFreeStreamSpeedValue)) ∧
        ∀ x y, 0 < x → 0 < y →
          framework.actualFlatPlateFields.RegularAt 0 x y ∧
            framework.flatPlateTangentialValue x y =
              deriv (framework.flatPlateStreamFunctionValue x) y ∧
              framework.flatPlateNormalValue x y =
                -deriv (fun coordinate => framework.flatPlateStreamFunctionValue coordinate y) x ∧
                framework.actualFlatPlateFields.retainedTangentialResidual 0 x y = 0 ∧
                  framework.actualFlatPlateFields.continuityResidual 0 x y = 0

theorem selected_similarity_inputs_derive_the_printed_boundary_value_problem
    (framework : BlasiusFramework T)
    (inputs : framework.SelectedFlatPlateSimilarityInputs) :
    framework.PrintedFlatPlateBoundaryValueProblemFormulaAt := by
  rcases inputs with ⟨_fields, profile, physical, regular, momentum, wall, outer⟩
  refine ⟨profile, regular, ?_, ?_⟩
  · exact framework.flatPlateSimilarityData.the_actual_momentum_equation_gives_the_full_original_profile_equation
      physical regular momentum
  · have boundary := (framework.flatPlateSimilarityData.wall_adherence_is_equivalent_to_the_two_profile_wall_values
      physical 1 (by norm_num)).mp (wall 1 (by norm_num))
    have far := (framework.flatPlateSimilarityData.outer_velocity_matching_is_equivalent_to_the_original_profile_normalization
      physical 1 (by norm_num)).mp (outer 1 (by norm_num))
    exact ⟨boundary.1, boundary.2, far⟩

theorem selected_similarity_inputs_derive_actual_field_realization
    (framework : BlasiusFramework T)
    (inputs : framework.SelectedFlatPlateSimilarityInputs) :
    framework.ActualFlatPlateFieldRealizationAt := by
  rcases inputs with ⟨_fields, _profile, physical, regular, momentum, _wall, outer⟩
  refine ⟨physical.2.1, physical.1, physical.2.2, outer, ?_⟩
  intro x y downstream above
  refine ⟨framework.flatPlateSimilarityData.actual_similarity_fields_have_the_required_interior_regularity
    physical regular x y downstream above, ?_, ?_, momentum x y downstream above,
    framework.flatPlateSimilarityData.the_actual_similarity_fields_are_incompressible
      physical regular x y downstream above⟩
  · exact (framework.flatPlateSimilarityData.stream_transverse_derivative_is_the_actual_tangential_velocity
      physical regular x y downstream above).deriv.symm
  · change framework.flatPlateSimilarityData.normal x y =
      -deriv (fun coordinate => framework.flatPlateSimilarityData.stream coordinate y) x
    rw [(framework.flatPlateSimilarityData.stream_streamwise_derivative_is_minus_the_actual_normal_velocity
      physical regular x y downstream above).deriv, neg_neg]

theorem selected_similarity_inputs_derive_mechanical_reduction
    (framework : BlasiusFramework T)
    (inputs : framework.SelectedFlatPlateSimilarityInputs) :
    framework.mechanicalSimilarityReducesVariablesAt framework.flatPlateFlow framework.flatPlateRegime := by
  rcases inputs with ⟨fields, _profile, physical, _regular, _momentum, _wall, _outer⟩
  refine ⟨fields, physical, ?_⟩
  intro dilation x y positive downstream _above
  exact ⟨framework.flatPlateSimilarityData.the_similarity_coordinate_is_unchanged_by_the_source_scaling
    dilation x y positive downstream,
    framework.flatPlateSimilarityData.the_selected_ansatz_has_the_actual_similarity_weights
      dilation x y positive downstream⟩

theorem selected_similarity_inputs_derive_profile_equation_equivalence
    (framework : BlasiusFramework T)
    (inputs : framework.SelectedFlatPlateSimilarityInputs) :
    framework.similarityReductionYieldsEquationAt framework.flatPlateFlow
      framework.flatPlateProfileEquation framework.flatPlateRegime := by
  rcases inputs with ⟨fields, _profile, physical, regular, _momentum, _wall, _outer⟩
  exact ⟨rfl, fields, regular, fun x y downstream above =>
    framework.flatPlateSimilarityData.the_retained_momentum_equation_is_equivalent_to_the_profile_ode
      physical regular x y downstream above⟩

theorem selected_similarity_inputs_derive_profile_boundary_conditions
    (framework : BlasiusFramework T)
    (inputs : framework.SelectedFlatPlateSimilarityInputs) :
    framework.profileBoundaryConditionsHoldAt framework.flatPlateProfileEquation
      framework.flatPlateSimilarityProfile framework.flatPlateRegime := by
  have problem := framework.selected_similarity_inputs_derive_the_printed_boundary_value_problem inputs
  exact ⟨rfl, inputs.2.1, problem.2.2.2⟩

noncomputable def selectedWallStressValueAt (framework : BlasiusFramework T) : Real → Real :=
  framework.actualFlatPlateWall.traction

noncomputable def selectedOneFaceDragValue (framework : BlasiusFramework T) : Real :=
  framework.actualFlatPlateWall.oneFaceDrag

/-- Stress and one-face force are computed observables, not freely assigned
source readouts. The reported rounded two-face value remains separate. -/
noncomputable def selectedFlatPlateDragFormulaReadout
    (framework : BlasiusFramework T) : FlatPlateDragFormulaReadout where
  profileConstantValue :=
    framework.profileConstantValueAt framework.boundedProfileConstant
  viscosityValue := framework.selectedViscosityValue
  densityValue := framework.selectedFluidDensityValue
  freeStreamSpeedValue := framework.selectedFreeStreamSpeedValue
  plateWidthValue := framework.selectedPlateWidthValue
  plateLengthValue := framework.selectedPlateLengthValue
  wallStressValueAt := framework.selectedWallStressValueAt
  oneFaceDragValue := framework.selectedOneFaceDragValue
  reportedTwoSidedDragValue :=
    framework.dragValueAt framework.selectedPlateDrag

/-- The selected flat-plate drag output retains Blasius's original p. 15
wall-stress, integral, coefficient-bracket, and rounded two-face formulas. -/
def FlatPlateDragSourceFormulaAt
    (framework : BlasiusFramework T) : Prop :=
  framework.selectedFlatPlateDragFormulaReadout.SourceFormulaAt

/-- Original pp. 8 and 15 identify the series parameter alpha with zeta''(0). -/
def FlatPlateProfileCoefficientCalibrationAt (framework : BlasiusFramework T) : Prop :=
  framework.profileConstantValueAt framework.boundedProfileConstant =
    framework.flatPlateSecondSimilarityDerivativeValueAt 0

/-- The numerical bracket and rounding are source-calculation premises.
Neither the wall-stress formula nor its integral is supplied here. -/
def FlatPlateDragInputs (framework : BlasiusFramework T) : Prop :=
  framework.selectedFlatPlateDragFormulaReadout.FormulaDomainAt ∧
    framework.selectedFlatPlateDragFormulaReadout.ProfileConstantBoundAt ∧
      framework.FlatPlateProfileCoefficientCalibrationAt ∧
        framework.selectedFlatPlateDragFormulaReadout.ReportedTwoSidedDragFormulaAt

noncomputable def flatPlateShearCoefficient (framework : BlasiusFramework T) : Real :=
  framework.profileConstantValueAt framework.boundedProfileConstant / 4 *
    Real.sqrt (framework.selectedViscosityValue * framework.selectedFluidDensityValue *
      framework.selectedFreeStreamSpeedValue ^ 3)

theorem the_similarity_profile_gives_a_regular_stationary_wall
    (framework : BlasiusFramework T)
    (problem : framework.PrintedFlatPlateBoundaryValueProblemFormulaAt)
    (domain : framework.selectedFlatPlateDragFormulaReadout.FormulaDomainAt) :
    framework.actualFlatPlateWall.PhysicalWallAt := by
  rcases domain with ⟨_alpha, viscosity, _density, _speed, width, length⟩
  have wall := problem.2.2.2
  have normal : ∀ x, 0 < x → framework.actualFlatPlateWall.normal x 0 = 0 := by
    intro x _hx
    simp [actualFlatPlateWall, flatPlateNormalValue, flatPlateSimilarityCoordinateAt, wall.1]
  refine ⟨viscosity, width, length, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, normal x hx⟩
    simp [actualFlatPlateWall, flatPlateTangentialValue, flatPlateSimilarityCoordinateAt, wall.2.1]
  · intro x hx _hlength
    have regular := (problem.2.1 0 le_rfl).2.1
    have scaled := PlanarWallTraction.scaled_profile_has_its_actual_one_sided_wall_derivative
      framework.flatPlateFirstSimilarityDerivativeValueAt regular
      (framework.selectedFreeStreamSpeedValue / 2) (framework.flatPlateSimilarityScale x)
      (by unfold flatPlateSimilarityScale; positivity)
    exact ⟨by simpa only [actualFlatPlateWall, flatPlateTangentialValue,
        flatPlateSimilarityCoordinateAt] using scaled.differentiableWithinAt,
      (framework.actualFlatPlateWall.impermeable_wall_normal_velocity_has_zero_derivative
        normal x hx).differentiableAt⟩

theorem the_wall_gradient_uses_the_actual_second_profile_derivative
    (framework : BlasiusFramework T)
    (problem : framework.PrintedFlatPlateBoundaryValueProblemFormulaAt) (x : Real) :
    framework.actualFlatPlateWall.wallNormalTangentialDerivative x =
      framework.selectedFreeStreamSpeedValue / 2 *
        framework.flatPlateSecondSimilarityDerivativeValueAt 0 * framework.flatPlateSimilarityScale x := by
  have scaled := PlanarWallTraction.scaled_profile_wall_gradient_uses_the_same_profile_derivative
    framework.flatPlateFirstSimilarityDerivativeValueAt (problem.2.1 0 le_rfl).2.1
    (framework.selectedFreeStreamSpeedValue / 2) (framework.flatPlateSimilarityScale x)
    (by unfold flatPlateSimilarityScale; positivity)
  simpa only [PlanarWallTraction.Data.wallNormalTangentialDerivative, actualFlatPlateWall,
    flatPlateTangentialValue, flatPlateSimilarityCoordinateAt,
    flatPlateSecondSimilarityDerivativeValueAt] using scaled

theorem physical_parameters_fix_the_viscous_stress_scale
    (viscosity density speed : Real) (viscosityPositive : 0 < viscosity)
    (densityPositive : 0 < density) (speedPositive : 0 < speed) :
    viscosity * speed * Real.sqrt (density * speed / viscosity) =
      Real.sqrt (viscosity * density * speed ^ 3) := by
  have product : (viscosity * speed) ^ 2 * (density * speed / viscosity) =
      viscosity * density * speed ^ 3 := by
    field_simp
  rw [← product, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (by positivity)]

theorem the_profile_and_its_calibrated_coefficient_derive_the_actual_wall_stress
    (framework : BlasiusFramework T)
    (problem : framework.PrintedFlatPlateBoundaryValueProblemFormulaAt)
    (inputs : framework.FlatPlateDragInputs) (x : Real) (positive : 0 < x) :
    framework.actualFlatPlateWall.traction x = framework.flatPlateShearCoefficient / Real.sqrt x := by
  have physical := framework.the_similarity_profile_gives_a_regular_stationary_wall problem inputs.1
  rw [framework.actualFlatPlateWall.actual_wall_traction_is_viscosity_times_the_one_sided_velocity_gradient
    physical x positive, framework.the_wall_gradient_uses_the_actual_second_profile_derivative problem x]
  have calibration : framework.flatPlateSecondSimilarityDerivativeValueAt 0 =
      framework.profileConstantValueAt framework.boundedProfileConstant := inputs.2.2.1.symm
  rw [calibration]
  rcases inputs.1 with ⟨_alpha, viscosity, density, speed, _width, _length⟩
  dsimp only [selectedFlatPlateDragFormulaReadout] at viscosity density speed
  have scale := physical_parameters_fix_the_viscous_stress_scale _ _ _ viscosity density speed
  dsimp only [actualFlatPlateWall, flatPlateSimilarityScale, flatPlateShearCoefficient]
  calc
    framework.selectedViscosityValue *
        (framework.selectedFreeStreamSpeedValue / 2 *
          framework.profileConstantValueAt framework.boundedProfileConstant *
            (Real.sqrt (framework.selectedFluidDensityValue * framework.selectedFreeStreamSpeedValue /
              framework.selectedViscosityValue) / (2 * Real.sqrt x))) =
      framework.profileConstantValueAt framework.boundedProfileConstant / 4 *
        (framework.selectedViscosityValue * framework.selectedFreeStreamSpeedValue *
          Real.sqrt (framework.selectedFluidDensityValue * framework.selectedFreeStreamSpeedValue /
            framework.selectedViscosityValue)) / Real.sqrt x := by ring
    _ = _ := by rw [scale]

theorem the_actual_plate_integral_retains_the_source_length_factor
    (viscosity density speed length : Real) (viscosityPositive : 0 < viscosity)
    (densityPositive : 0 < density) (speedPositive : 0 < speed) :
    Real.sqrt (viscosity * density * length * speed ^ 3) =
      Real.sqrt (viscosity * density * speed ^ 3) * Real.sqrt length := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ viscosity * density * speed ^ 3)]
  congr 1
  ring

theorem the_profile_and_numerical_inputs_derive_the_printed_drag_formulas
    (framework : BlasiusFramework T)
    (problem : framework.PrintedFlatPlateBoundaryValueProblemFormulaAt)
    (inputs : framework.FlatPlateDragInputs) :
    framework.FlatPlateDragSourceFormulaAt := by
  have law : framework.actualFlatPlateWall.SquareRootShearLawAt framework.flatPlateShearCoefficient :=
    fun x hx _hlength => framework.the_profile_and_its_calibrated_coefficient_derive_the_actual_wall_stress
      problem inputs x hx
  have domain := inputs.1
  rcases domain with ⟨_alpha, viscosity, density, speed, _width, length⟩
  dsimp only [selectedFlatPlateDragFormulaReadout] at viscosity density speed
  refine ⟨inputs.1, inputs.2.1, ?_, ?_, inputs.2.2.2⟩
  · intro x hx
    exact framework.the_profile_and_its_calibrated_coefficient_derive_the_actual_wall_stress
      problem inputs x hx
  · change framework.actualFlatPlateWall.oneFaceDrag = _
    rw [framework.actualFlatPlateWall.integrating_the_actual_wall_shear_derives_one_face_drag
      length framework.flatPlateShearCoefficient law]
    dsimp only [actualFlatPlateWall, flatPlateShearCoefficient, selectedFlatPlateDragFormulaReadout]
    rw [the_actual_plate_integral_retains_the_source_length_factor _ _ _ _ viscosity density speed]
    ring

theorem the_actual_blasius_plate_realizes_nonvacuous_wall_drag
    (framework : BlasiusFramework T)
    (problem : framework.PrintedFlatPlateBoundaryValueProblemFormulaAt)
    (inputs : framework.FlatPlateDragInputs) :
    framework.actualFlatPlateWall.NonvacuousWallDragAt := by
  have physical := framework.the_similarity_profile_gives_a_regular_stationary_wall problem inputs.1
  have law : framework.actualFlatPlateWall.SquareRootShearLawAt framework.flatPlateShearCoefficient :=
    fun x hx _hlength => framework.the_profile_and_its_calibrated_coefficient_derive_the_actual_wall_stress
      problem inputs x hx
  have positive : 0 < framework.flatPlateShearCoefficient := by
    rcases inputs.1 with ⟨alpha, viscosity, density, speed, _width, _length⟩
    dsimp only [FlatPlateDragFormulaReadout.FormulaDomainAt, selectedFlatPlateDragFormulaReadout] at *
    unfold flatPlateShearCoefficient
    positivity
  exact framework.actualFlatPlateWall.physical_square_root_wall_shear_realizes_nonvacuous_drag
    physical framework.flatPlateShearCoefficient positive law

def toThinViscousBoundaryLayerReductionContext
    (framework : BlasiusFramework T) :
    ThinViscousBoundaryLayerReductionContext
      T.Fluid T.Flow T.Boundary T.Layer T.Equation T.PressureProfile
        T.VelocityProfile T.Friction T.Thickness T.Regime where
  selectedFluid := framework.selectedFluid
  selectedFullFlow := framework.fullViscousFlow
  selectedLayerFlow := framework.boundaryLayerFlow
  selectedBoundary := framework.solidBoundary
  selectedLayer := framework.transitionLayer
  selectedFullMomentumEquation := framework.fullViscousMomentumEquation
  selectedIncompressibilityEquation := framework.incompressibilityEquation
  selectedReducedMomentumEquation :=
    framework.reducedBoundaryMomentumEquation
  selectedReducedContinuityEquation := framework.reducedContinuityEquation
  selectedOuterPressure := framework.outerPressureProfile
  selectedWallVelocity := framework.wallVelocityProfile
  selectedScaledNormalVelocity := framework.scaledNormalVelocityProfile
  selectedFriction := framework.selectedSmallFriction
  selectedThickness := framework.selectedLayerThickness
  selectedRegime := framework.thinLayerRegime
  fullMomentumEquationGovernsFlowAt :=
    framework.fullMomentumEquationGovernsFlowAt
  fluidAdheresToBoundaryAt := framework.fluidAdheresToBoundaryAt
  tangentialVelocityMatchesWallAt := framework.tangentialVelocityMatchesWallAt
  transitionLayerThinAt := framework.transitionLayerThinAt
  thicknessScalesWithFrictionAt := framework.thicknessScalesWithFrictionAt
  normalVelocityLowerOrderAt := framework.normalVelocityLowerOrderAt
  transversePressureDifferenceNegligibleAt :=
    framework.transversePressureDifferenceNegligibleAt
  outerPressureImposedOnLayerAt := framework.outerPressureImposedOnLayerAt
  reductionYieldsMomentumEquationAt :=
    framework.reductionYieldsMomentumEquationAt
  reductionYieldsContinuityEquationAt :=
    framework.reductionYieldsContinuityEquationAt
  reducedEquationsCoupledAt := framework.reducedEquationsCoupledAt

def thinViscousBoundaryLayerReductionModel
    (framework : BlasiusFramework T) :=
  framework.toThinViscousBoundaryLayerReductionContext.selectedModel

def toThinViscousBoundaryLayerReductionInterpretation
    (framework : BlasiusFramework T) :
    ThinViscousBoundaryLayerReductionInterpretation
      BlasiusTheory BlasiusWorld T.Fluid T.Flow T.Boundary T.Layer T.Equation
        T.PressureProfile T.VelocityProfile T.Friction T.Thickness T.Regime where
  theoryUsesModel := fun theory _model =>
    framework.modelOfTheory .thinBoundaryLayerMechanics theory
  modelRepresentsWorld := fun _model world =>
    framework.modelRepresentsWorldAt
      .thinBoundaryLayerMechanics world framework.thinLayerRegime
  theoryClaim := fun theory _model _claim =>
    framework.theoryEntailsClaimAt
      theory .thinLayerReduction framework.thinLayerRegime
  physicalClaim := fun world _model _claim =>
    framework.claimTrueInWorldAt
      world .thinLayerReduction framework.thinLayerRegime

theorem shared_boundary_layer_model_retains_exact_blasius_semantics
    (framework : BlasiusFramework T) :
    framework.toThinViscousBoundaryLayerReductionContext.SelectedSemanticsAt
      framework.thinViscousBoundaryLayerReductionModel :=
  rfl

/--
The source-native part of Blasius's thin-layer order counting that is shared
with Prandtl: governing viscous dynamics, adherence, thickness and normal-flow
scaling, and pressure inheritance. The reduced equations are not included.
-/
def SelectedBlasiusBoundaryLayerReductionSetup
    (framework : BlasiusFramework T) : Prop :=
  framework.fullMomentumEquationGovernsFlowAt
      framework.fullViscousMomentumEquation framework.fullViscousFlow
        framework.thinLayerRegime ∧
    framework.fluidAdheresToBoundaryAt
      framework.selectedFluid framework.solidBoundary
        framework.thinLayerRegime ∧
    framework.tangentialVelocityMatchesWallAt
      framework.wallVelocityProfile framework.solidBoundary
        framework.thinLayerRegime ∧
    framework.transitionLayerThinAt
      framework.transitionLayer framework.solidBoundary
        framework.selectedLayerThickness framework.thinLayerRegime ∧
    framework.thicknessScalesWithFrictionAt
      framework.selectedLayerThickness framework.selectedSmallFriction
        framework.thinLayerRegime ∧
    framework.normalVelocityLowerOrderAt
      framework.scaledNormalVelocityProfile framework.selectedSmallFriction
        framework.thinLayerRegime ∧
    framework.transversePressureDifferenceNegligibleAt
      framework.transitionLayer framework.thinLayerRegime ∧
    framework.outerPressureImposedOnLayerAt
      framework.outerPressureProfile framework.transitionLayer
        framework.thinLayerRegime

theorem paper_setup_makes_shared_selected_boundary_layer_setup
    (framework : BlasiusFramework T)
    (setup : framework.SelectedBlasiusBoundaryLayerReductionSetup) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.SelectedBoundaryLayerReductionSetupAt
        framework.thinViscousBoundaryLayerReductionModel :=
  ⟨framework.shared_boundary_layer_model_retains_exact_blasius_semantics,
    setup⟩

def toValidityContext (framework : BlasiusFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.descriptionValidAt

def toMechanisticExplanationContext (framework : BlasiusFramework T) :
    MechanisticExplanationContext
      T.Component T.Activity T.Organization T.Phenomenon T.Regime where
  componentIn := framework.componentInOrganizationAt
  activityOf := framework.activityOfComponentAt
  organizedAs := framework.organizationRealizedAt
  organizationProduces := framework.organizationProducesPhenomenonAt
  predictsPhenomenon := framework.predictsPhenomenonAt

def toApproximationContext (framework : BlasiusFramework T) :
    ApproximationContext
      T.Description T.Regime T.Observable T.Value T.Accuracy where
  predictions :=
    { observableIn := framework.observableInAt
      predicts := framework.descriptionPredicts }
  validity := framework.toValidityContext
  agreesWithin := framework.descriptionsAgreeWithin

/--
The matched flat-plate profile is a selected paper-local truncation. Its
remainder control is Blasius's explicit upper/lower profile bound; the later
accelerated-start ten-percent appraisal is deliberately not used here.
-/
def flatPlateProfileTruncationContext
    (framework : BlasiusFramework T) :
    PhysicsLogic.Paradigm.EffectiveTheory.TruncationAssessmentContext
      Unit T.Regime where
  calculationCompleteAt := fun _ regime =>
    regime = framework.flatPlateRegime ∧
      framework.powerSeriesSolvesNearWallAt
          framework.flatPlatePowerSeries framework.flatPlateProfileEquation
            regime ∧
        framework.asymptoticExpansionSolvesFarFieldAt
            framework.flatPlateAsymptoticExpansion
              framework.flatPlateProfileEquation regime ∧
          framework.expansionsMatchedThroughSecondDerivativeAt
              framework.flatPlatePowerSeries
                framework.flatPlateAsymptoticExpansion regime ∧
            framework.matchingYieldsProfileAt
              framework.flatPlatePowerSeries
                framework.flatPlateAsymptoticExpansion
                  framework.flatPlateSimilarityProfile regime
  remainderControlledAt := fun _ regime =>
    regime = framework.flatPlateRegime ∧
      framework.profileErrorBoundedAt
        framework.flatPlateSimilarityProfile regime
  empiricallyAdequateAt := fun _ _ => False

def selectedSeparationTimeSector (framework : BlasiusFramework T) :
    ObservableSector T.Observable :=
  fun observable => observable = framework.separationTimeObservable

def toEstablishmentStatusContext (framework : BlasiusFramework T) :
    EstablishmentStatusContext BlasiusStatusClaim T.Regime where
  establishedAt := framework.statusClaimEstablishedAt

def toTheoryModelContext (framework : BlasiusFramework T) :
    TheoryModelContext
      BlasiusWorld BlasiusTheory BlasiusModel BlasiusModelClaim T.Regime where
  modelOf := framework.modelOfTheory
  represents := framework.modelRepresentsWorldAt
  modelEntails := framework.modelEntailsClaimAt
  theoryEntails := framework.theoryEntailsClaimAt
  trueIn := framework.claimTrueInWorldAt

def HelmholtzPressureBoundaryAssessment
    (framework : BlasiusFramework T) : Prop :=
  framework.helmholtzJetJoinsPotentialFlowsNonanalyticallyAt
      framework.helmholtzJetDescription framework.smallFrictionRegime ∧
    framework.helmholtzJetAssumesZeroPressureBoundaryAt
      framework.helmholtzJetDescription framework.smallFrictionRegime ∧
    framework.physicalBoundaryPressureNonzeroAt
      framework.solidBoundary framework.smallFrictionRegime ∧
    framework.physicalBoundaryPressureCanVaryAt
      framework.solidBoundary framework.smallFrictionRegime ∧
    ¬framework.helmholtzConstructionUsesPhysicalPressureBoundaryAt
      framework.helmholtzJetDescription framework.smallFrictionRegime

def ProblemSetup (framework : BlasiusFramework T) : Prop :=
  ¬framework.potentialDescriptionSatisfiesAdherenceAt
      framework.completePotentialDescription framework.solidBoundary
        framework.smallFrictionRegime ∧
    ¬framework.potentialDescriptionGeneratesBoundaryVorticityAt
      framework.completePotentialDescription framework.solidBoundary
        framework.smallFrictionRegime ∧
    ¬framework.potentialDescriptionExplainsSeparationAt
      framework.completePotentialDescription framework.arbitraryBody
        framework.smallFrictionRegime ∧
    framework.HelmholtzPressureBoundaryAssessment ∧
    ¬framework.potentialDescriptionSatisfiesAdherenceAt
      framework.helmholtzJetDescription framework.solidBoundary
        framework.smallFrictionRegime ∧
    ¬framework.potentialDescriptionGeneratesBoundaryVorticityAt
      framework.helmholtzJetDescription framework.solidBoundary
        framework.smallFrictionRegime ∧
    framework.frictionSmallAt
      framework.selectedSmallFriction framework.fullViscousFlow
        framework.smallFrictionRegime

/-
Blasius 1908, original introduction pp. 1-2: potential theory's failures and
Helmholtz's zero-pressure jet construction are separate objections. The latter
joins potential flows nonanalytically while the physical boundary pressure is
nonzero and variable.
-/
theorem problem_setup_retains_distinct_helmholtz_pressure_boundary_chain
    (framework : BlasiusFramework T)
    (setup : framework.ProblemSetup) :
    framework.HelmholtzPressureBoundaryAssessment ∧
      ¬framework.potentialDescriptionSatisfiesAdherenceAt
        framework.helmholtzJetDescription framework.solidBoundary
          framework.smallFrictionRegime ∧
      ¬framework.potentialDescriptionGeneratesBoundaryVorticityAt
        framework.helmholtzJetDescription framework.solidBoundary
          framework.smallFrictionRegime := by
  rcases setup with
    ⟨_potentialAdherence, _potentialVorticity, _potentialSeparation,
      helmholtzBoundary, helmholtzAdherence, helmholtzVorticity,
      _smallFriction⟩
  exact ⟨helmholtzBoundary, helmholtzAdherence, helmholtzVorticity⟩

def InheritedSmallFrictionCalculation
    (framework : BlasiusFramework T) : Prop :=
  framework.ProblemSetup ->
    framework.prandtlReducedProgramImportedAt
        framework.reducedBoundaryMomentumEquation
          framework.smallFrictionRegime ∧
      ¬framework.completePotentialFlowRecoveredAt
        framework.outerPotentialFlow framework.smallFrictionRegime ∧
      framework.separationTransformsOuterFlowAt
        framework.outerPotentialFlow framework.smallFrictionRegime

def EstablishedSmallFrictionProgram
    (framework : BlasiusFramework T) : Prop :=
  framework.ProblemSetup ∧
    framework.prandtlReducedProgramImportedAt
        framework.reducedBoundaryMomentumEquation
          framework.smallFrictionRegime ∧
      ¬framework.completePotentialFlowRecoveredAt
        framework.outerPotentialFlow framework.smallFrictionRegime ∧
      framework.separationTransformsOuterFlowAt
        framework.outerPotentialFlow framework.smallFrictionRegime

theorem potential_failure_and_imported_program_establish_small_friction_problem
    (framework : BlasiusFramework T)
    (setup : framework.ProblemSetup)
    (calculation : framework.InheritedSmallFrictionCalculation) :
    framework.EstablishedSmallFrictionProgram := by
  rcases calculation setup with ⟨imported, notRecovered, transformed⟩
  exact ⟨setup, imported, notRecovered, transformed⟩

def ThinLayerReductionCalculation
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSmallFrictionProgram ->
    framework.fullMomentumEquationGovernsFlowAt
        framework.fullViscousMomentumEquation framework.fullViscousFlow
          framework.thinLayerRegime ∧
      framework.twoDimensionalAt
        framework.boundaryLayerFlow framework.thinLayerRegime ∧
      framework.boundaryCoordinatesUsedAt
        framework.solidBoundary framework.thinLayerRegime ∧
      framework.fluidAdheresToBoundaryAt
        framework.selectedFluid framework.solidBoundary
          framework.thinLayerRegime ∧
      framework.tangentialVelocityMatchesWallAt
        framework.wallVelocityProfile framework.solidBoundary
          framework.thinLayerRegime ∧
      framework.transitionLayerThinAt
        framework.transitionLayer framework.solidBoundary
          framework.selectedLayerThickness framework.thinLayerRegime ∧
      framework.thicknessScalesWithFrictionAt
        framework.selectedLayerThickness framework.selectedSmallFriction
          framework.thinLayerRegime ∧
      framework.normalVelocityLowerOrderAt
        framework.scaledNormalVelocityProfile framework.selectedSmallFriction
          framework.thinLayerRegime ∧
      framework.streamwiseDiffusionNeglectedAt
        framework.fullViscousMomentumEquation framework.thinLayerRegime ∧
      framework.curvatureContributionRetainedInNormalMomentumAt
        framework.fullViscousMomentumEquation framework.thinLayerRegime ∧
      framework.transversePressureDifferenceNegligibleAt
        framework.transitionLayer framework.thinLayerRegime ∧
      framework.outerPressureImposedOnLayerAt
        framework.outerPressureProfile framework.transitionLayer
          framework.thinLayerRegime ∧
      framework.reductionYieldsMomentumEquationAt
        framework.fullViscousMomentumEquation
          framework.reducedBoundaryMomentumEquation framework.transitionLayer
            framework.thinLayerRegime ∧
      framework.reductionYieldsContinuityEquationAt
        framework.incompressibilityEquation framework.reducedContinuityEquation
          framework.transitionLayer framework.thinLayerRegime ∧
      framework.reducedEquationsCoupledAt
        framework.reducedBoundaryMomentumEquation
          framework.reducedContinuityEquation framework.boundaryLayerFlow
            framework.thinLayerRegime ∧
      framework.wallAndOuterBoundaryConditionsHoldAt
        framework.wallVelocityProfile framework.outerVelocityProfile
          framework.boundaryLayerFlow framework.thinLayerRegime ∧
      framework.PrintedThinLayerVelocityBoundaryConditionsFormulaAt ∧
        framework.PrintedUnsteadyBoundaryLayerEquationsAt

def EstablishedThinLayerReduction
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSmallFrictionProgram ∧
    framework.fullMomentumEquationGovernsFlowAt
        framework.fullViscousMomentumEquation framework.fullViscousFlow
          framework.thinLayerRegime ∧
      framework.twoDimensionalAt
        framework.boundaryLayerFlow framework.thinLayerRegime ∧
      framework.boundaryCoordinatesUsedAt
        framework.solidBoundary framework.thinLayerRegime ∧
      framework.fluidAdheresToBoundaryAt
        framework.selectedFluid framework.solidBoundary
          framework.thinLayerRegime ∧
      framework.tangentialVelocityMatchesWallAt
        framework.wallVelocityProfile framework.solidBoundary
          framework.thinLayerRegime ∧
      framework.transitionLayerThinAt
        framework.transitionLayer framework.solidBoundary
          framework.selectedLayerThickness framework.thinLayerRegime ∧
      framework.thicknessScalesWithFrictionAt
        framework.selectedLayerThickness framework.selectedSmallFriction
          framework.thinLayerRegime ∧
      framework.normalVelocityLowerOrderAt
        framework.scaledNormalVelocityProfile framework.selectedSmallFriction
          framework.thinLayerRegime ∧
      framework.streamwiseDiffusionNeglectedAt
        framework.fullViscousMomentumEquation framework.thinLayerRegime ∧
      framework.curvatureContributionRetainedInNormalMomentumAt
        framework.fullViscousMomentumEquation framework.thinLayerRegime ∧
      framework.transversePressureDifferenceNegligibleAt
        framework.transitionLayer framework.thinLayerRegime ∧
      framework.outerPressureImposedOnLayerAt
        framework.outerPressureProfile framework.transitionLayer
          framework.thinLayerRegime ∧
      framework.reductionYieldsMomentumEquationAt
        framework.fullViscousMomentumEquation
          framework.reducedBoundaryMomentumEquation framework.transitionLayer
            framework.thinLayerRegime ∧
      framework.reductionYieldsContinuityEquationAt
        framework.incompressibilityEquation framework.reducedContinuityEquation
          framework.transitionLayer framework.thinLayerRegime ∧
      framework.reducedEquationsCoupledAt
        framework.reducedBoundaryMomentumEquation
          framework.reducedContinuityEquation framework.boundaryLayerFlow
            framework.thinLayerRegime ∧
      framework.wallAndOuterBoundaryConditionsHoldAt
        framework.wallVelocityProfile framework.outerVelocityProfile
          framework.boundaryLayerFlow framework.thinLayerRegime ∧
      framework.PrintedThinLayerVelocityBoundaryConditionsFormulaAt ∧
        framework.PrintedUnsteadyBoundaryLayerEquationsAt

theorem scaling_and_explicit_reduction_establish_boundary_layer_mechanics
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation) :
    framework.EstablishedThinLayerReduction := by
  rcases calculation program with
    ⟨governs, twoDimensional, coordinates, adheres, wallMatch, thin, scaling,
      normalLower, streamwiseOmitted, curvatureRetained, pressureNegligible,
      outerPressure, momentum, continuity, coupled, boundaryConditions,
      velocityConditions⟩
  exact
    ⟨program, governs, twoDimensional, coordinates, adheres, wallMatch, thin, scaling,
      normalLower, streamwiseOmitted, curvatureRetained, pressureNegligible,
      outerPressure, momentum, continuity, coupled, boundaryConditions,
      velocityConditions⟩

/--
The source derivation retains Blasius's explicitly imported Prandtl program
and his own order-counting calculation, but no completed reduction.
-/
def blasiusBoundaryLayerDerivationObtains
    (framework : BlasiusFramework T) :
    BlasiusBoundaryLayerDerivation -> Prop
  | .importedPrandtlProgramOrderCounting =>
      framework.EstablishedSmallFrictionProgram ∧
        framework.ThinLayerReductionCalculation

/--
Blasius's imported small-friction program and explicit order-counting
calculation make the shared technical route applicable before the completed
thin-layer reduction is packaged.
-/
theorem blasius_source_inputs_make_shared_boundary_layer_route_applicable
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.RouteApplicableAt
        framework.thinViscousBoundaryLayerReductionModel := by
  rcases calculation program with
    ⟨governs, _twoDimensional, _coordinates, adheres, wallMatch, thin,
      scaling, normalLower, _streamwiseOmitted, _curvatureRetained,
      pressureNegligible, outerPressure, momentum, continuity, coupled,
      _boundaryConditions, _velocityConditions⟩
  have selectedSetup :=
    framework.paper_setup_makes_shared_selected_boundary_layer_setup
      ⟨governs, adheres, wallMatch, thin, scaling, normalLower,
        pressureNegligible, outerPressure⟩
  have sharedCalculation :
      framework.thinViscousBoundaryLayerReductionModel.ReductionCalculation :=
    fun _setup => ⟨momentum, continuity, coupled⟩
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.setup_and_calculation_make_route_applicable
        selectedSetup.1 selectedSetup.2 sharedCalculation

/--
Original pp. 4-5: Blasius's order table, friction-thickness balance, pressure
inheritance, and explicit equation reductions directly realize the shared
derivational reduction. The retained curvature treatment remains paper-local,
and no completed reduction endpoint is consumed.
-/
theorem blasius_source_inputs_realize_boundary_layer_derivational_reduction
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.DirectBoundaryLayerDerivationalReductionAt :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.applicable_route_realizes_boundary_layer_derivational_reduction
      (framework.blasius_source_inputs_make_shared_boundary_layer_route_applicable
        program calculation)

/--
Original pp. 4-5: Blasius's imported small-friction program and explicit
order-counting inputs realize the source-sensitive boundary-layer
derivational reduction without identifying that route with Prandtl's shorter
original omission argument.
-/
theorem
    blasius_source_inputs_realize_source_boundary_layer_derivational_reduction
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.DirectSourceBoundaryLayerDerivationalReductionAt
        .importedPrandtlProgramOrderCounting
        framework.blasiusBoundaryLayerDerivationObtains := by
  have route :=
    framework.blasius_source_inputs_make_shared_boundary_layer_route_applicable
      program calculation
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.source_derivation_and_applicable_route_realize_source_boundary_layer_derivational_reduction
        framework.thinViscousBoundaryLayerReductionModel
        .importedPrandtlProgramOrderCounting
        framework.blasiusBoundaryLayerDerivationObtains
        ⟨program, calculation⟩ route

/--
Blasius's raw pp. 4-5 route realizes the ordinary structural explanation of
the coupled reduced equations without consuming a completed endpoint.
-/
theorem blasius_source_inputs_realize_structural_boundary_layer_reduction
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.DirectStructuralCoupledBoundaryLayerReductionExplanationAt
        framework.thinViscousBoundaryLayerReductionModel := by
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.applicable_route_realizes_structural_boundary_layer_reduction
        framework.thinViscousBoundaryLayerReductionModel
        (framework.blasius_source_inputs_make_shared_boundary_layer_route_applicable
          program calculation)

/--
Blasius's typed imported-program order counting refines the ordinary
explanation without identifying it with Prandtl's original omission route.
-/
theorem
    blasius_source_inputs_realize_source_structural_boundary_layer_reduction
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
        framework.thinViscousBoundaryLayerReductionModel
        .importedPrandtlProgramOrderCounting
        framework.blasiusBoundaryLayerDerivationObtains := by
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_boundary_layer_reduction
        framework.thinViscousBoundaryLayerReductionModel
        BlasiusBoundaryLayerDerivation.importedPrandtlProgramOrderCounting
        framework.blasiusBoundaryLayerDerivationObtains
        ⟨program, calculation⟩
        (framework.blasius_source_inputs_make_shared_boundary_layer_route_applicable
          program calculation)

theorem established_reduction_realizes_shared_boundary_layer_model
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.EstablishedReductionAt
        framework.thinViscousBoundaryLayerReductionModel := by
  rcases result with
    ⟨_program, governs, _twoDimensional, _coordinates, adheres, wallMatch, thin,
      scaling, normalLower, _streamwiseOmitted, _curvatureRetained,
      pressureNegligible, outerPressure, momentum, continuity, coupled,
      _boundaryConditions, _velocityConditions⟩
  exact
    ⟨framework.shared_boundary_layer_model_retains_exact_blasius_semantics,
      governs, adheres, wallMatch, thin, scaling, normalLower,
      pressureNegligible, outerPressure, momentum, continuity, coupled⟩

theorem established_blasius_reduction_exposes_selected_source_setup
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    framework.SelectedBlasiusBoundaryLayerReductionSetup := by
  rcases result with
    ⟨_program, governs, _twoDimensional, _coordinates, adheres, wallMatch,
      thin, scaling, normalLower, _streamwiseOmitted, _curvatureRetained,
      pressureNegligible, outerPressure, _momentum, _continuity, _coupled,
      _boundaryConditions, _velocityConditions⟩
  exact
    ⟨governs, adheres, wallMatch, thin, scaling, normalLower,
      pressureNegligible, outerPressure⟩

theorem established_shared_reduction_exposes_selected_blasius_setup
    (framework : BlasiusFramework T)
    (established :
      framework.toThinViscousBoundaryLayerReductionContext
        |>.EstablishedReductionAt
          framework.thinViscousBoundaryLayerReductionModel) :
    framework.SelectedBlasiusBoundaryLayerReductionSetup :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_reduction_exposes_setup established

/-
Blasius 1908, original pp. 4-5: the full viscous equation, thin-layer order
counting, wall and outer conditions, pressure inheritance, and explicit
reduction yield the coupled boundary-layer equations.
-/
theorem established_blasius_reduction_exhibits_nonvacuous_shared_boundary_layer_route
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.NonvacuousThinViscousBoundaryLayerReductionAt :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_reduction_exhibits_nonvacuous_boundary_layer_route
      (framework.established_reduction_realizes_shared_boundary_layer_model
        result)

/-- Blasius's checked general thin-layer conclusion retains the printed
stationary-wall conditions independently of his later flat-plate profile. -/
theorem established_blasius_reduction_retains_printed_velocity_boundary_conditions
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    framework.PrintedThinLayerVelocityBoundaryConditionsFormulaAt := by
  obtain ⟨_program, _governs, _twoDimensional, _coordinates, _adheres,
    _wallMatch, _thin, _scaling, _normalLower, _streamwiseOmitted,
    _curvatureRetained, _pressureNegligible, _outerPressure, _momentum,
    _continuity, _coupled, _boundaryConditions, velocityConditions⟩ := result
  exact velocityConditions.1

/-- Original p. 4 explicitly supplies both no-slip components and the
far-field outer tangential velocity. -/
theorem established_blasius_reduction_exposes_no_slip_no_penetration_and_outer_matching
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    (∀ coordinate,
      framework.boundaryLayerTangentialVelocityValue coordinate 0 = 0 ∧
        framework.boundaryLayerNormalVelocityValue coordinate 0 = 0) ∧
      BoundaryLayerVelocityMatchingReadout.HasOuterTangentialMatchingAt
        framework.selectedBoundaryVelocityMatchingReadout := by
  exact
    BoundaryLayerVelocityMatchingReadout.stationary_boundary_conditions_expose_no_slip_no_penetration_and_outer_matching
        framework.selectedBoundaryVelocityMatchingReadout
        (framework.established_blasius_reduction_retains_printed_velocity_boundary_conditions
          result).2

/-- The source route realizes a physically stronger shared reduction than
the old equation-only and abstract-boundary endpoint. -/
theorem established_blasius_reduction_realizes_stationary_velocity_matched_boundary_layer
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.StationaryWallVelocityMatchedBoundaryLayerReductionAt
        framework.selectedBoundaryVelocityMatchingReadout :=
  ⟨framework.established_blasius_reduction_exhibits_nonvacuous_shared_boundary_layer_route
      result,
    (framework.established_blasius_reduction_retains_printed_velocity_boundary_conditions
      result).2⟩

/--
Blasius's thin-layer order counting, explicit equation reductions, and coupled
layer equations realize the shared scoped derivational-reduction semantics.
Flat-plate similarity and drag calculations remain paper-local.
-/
theorem blasius_boundary_layer_reduction_realizes_derivational_reduction
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.DirectBoundaryLayerDerivationalReductionAt :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_boundary_layer_reduction_realizes_derivational_reduction
      (framework.established_reduction_realizes_shared_boundary_layer_model
        result)

theorem shared_boundary_layer_model_inputs_establish_blasius_grounding
    (framework : BlasiusFramework T)
    (setup : framework.SelectedBlasiusBoundaryLayerReductionSetup)
    (theoryUses :
      framework.modelOfTheory
        .thinBoundaryLayerMechanics .incompressibleViscousHydrodynamics)
    (represents :
      framework.modelRepresentsWorldAt
        .thinBoundaryLayerMechanics .representedLowFrictionFluid
          framework.thinLayerRegime)
    (theoryTransfer :
      framework.theoryEntailsClaimAt
        .incompressibleViscousHydrodynamics .thinLayerReduction
          framework.thinLayerRegime)
    (physicalTransfer :
      framework.claimTrueInWorldAt
        .representedLowFrictionFluid .thinLayerReduction
          framework.thinLayerRegime) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.TheoryModelGroundingAt
        framework.toThinViscousBoundaryLayerReductionInterpretation
          .incompressibleViscousHydrodynamics .representedLowFrictionFluid
            framework.thinViscousBoundaryLayerReductionModel := by
  apply
    framework.toThinViscousBoundaryLayerReductionContext
      |>.theory_model_inputs_establish_grounding
        framework.toThinViscousBoundaryLayerReductionInterpretation
          .incompressibleViscousHydrodynamics .representedLowFrictionFluid
            framework.thinViscousBoundaryLayerReductionModel
  · rfl
  · exact
      framework.paper_setup_makes_shared_selected_boundary_layer_setup setup
  · exact theoryUses
  · exact represents
  · intro _claim _holds
    exact theoryTransfer
  · intro _claim _holds
    exact physicalTransfer

def GroundedSharedBoundaryLayerReduction
    (framework : BlasiusFramework T) : Prop :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.TheoryModelGroundedReductionAt
      framework.toThinViscousBoundaryLayerReductionInterpretation
        BlasiusTheory.incompressibleViscousHydrodynamics
          BlasiusWorld.representedLowFrictionFluid
            framework.thinViscousBoundaryLayerReductionModel

theorem established_blasius_reduction_and_grounding_establish_shared_result
    (framework : BlasiusFramework T)
    (result : framework.EstablishedThinLayerReduction)
    (grounding :
      framework.toThinViscousBoundaryLayerReductionContext
        |>.TheoryModelGroundingAt
          framework.toThinViscousBoundaryLayerReductionInterpretation
            .incompressibleViscousHydrodynamics .representedLowFrictionFluid
              framework.thinViscousBoundaryLayerReductionModel) :
    framework.GroundedSharedBoundaryLayerReduction :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_reduction_and_grounding_establish_grounded_result
      (framework.established_reduction_realizes_shared_boundary_layer_model
        result) grounding

theorem grounded_blasius_reduction_transfers_every_shared_claim
    (framework : BlasiusFramework T)
    (grounded : framework.GroundedSharedBoundaryLayerReduction) :
    ∀ claim,
      (framework.toThinViscousBoundaryLayerReductionContext
        |>.toTheoryModelContext
          framework.toThinViscousBoundaryLayerReductionInterpretation
        |>.theoryEntails
          (ThinViscousBoundaryLayerReductionContext.reductionTheoryAt
            BlasiusTheory.incompressibleViscousHydrodynamics
              framework.thinViscousBoundaryLayerReductionModel)
          claim ()) ∧
      (framework.toThinViscousBoundaryLayerReductionContext
        |>.toTheoryModelContext
          framework.toThinViscousBoundaryLayerReductionInterpretation
        |>.trueIn
          (ThinViscousBoundaryLayerReductionContext.reductionWorldAt
            BlasiusWorld.representedLowFrictionFluid
              framework.thinViscousBoundaryLayerReductionModel)
          claim ()) :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.grounded_reduction_transfers_all_claims grounded

def SeparationMechanismCalculation
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedThinLayerReduction ->
    framework.pressureAccelerationSharedAcrossLayerAt
        framework.outerPressureProfile framework.transitionLayer
          framework.steadySeparationRegime ∧
      framework.nearWallVelocityLowerAt
        framework.transitionLayer framework.steadySeparationRegime ∧
      framework.adversePressureRiseAt
        framework.outerPressureProfile framework.solidBoundary
          framework.steadySeparationRegime ∧
      framework.nearWallFlowReversesBeforeOuterFlowAt
        framework.transitionLayer framework.steadySeparationRegime ∧
      framework.zeroWallShearDefinesSeparationOnsetAt
        framework.steadyBodyFlow framework.solidBoundary
          framework.steadySeparationRegime ∧
      framework.returnFlowAndJetFormationFollowAt
        framework.steadyBodyFlow framework.steadySeparationRegime ∧
      framework.componentInOrganizationAt
        framework.wallLayerComponent
          framework.pressureImposedLayerOrganization
            framework.steadySeparationRegime ∧
      framework.activityOfComponentAt
        framework.frictionalRetardationActivity framework.wallLayerComponent
          framework.steadySeparationRegime ∧
      framework.organizationRealizedAt
        framework.pressureImposedLayerOrganization
          framework.steadySeparationRegime ∧
      framework.organizationProducesPhenomenonAt
        framework.pressureImposedLayerOrganization
          framework.separationOnsetPhenomenon
            framework.steadySeparationRegime ∧
      framework.predictsPhenomenonAt
        framework.separationOnsetPhenomenon framework.steadySeparationRegime ∧
      framework.displacementAndWakeFeedBackOnPressureAt
        framework.steadyBodyFlow framework.steadySeparationRegime

def SeparationMechanismScope (framework : BlasiusFramework T) : Prop :=
  ¬framework.prescribedPotentialPressureQuantitativelySufficientAt
      framework.outerPressureProfile framework.steadySeparationRegime ∧
    framework.measuredPressureRequiredAt
      framework.arbitraryBody framework.steadySeparationRegime ∧
    ¬framework.measuredPressureSuppliedAt
      framework.measuredPressureProfile framework.steadySeparationRegime

def EstablishedSeparationMechanism
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedThinLayerReduction ∧
    framework.pressureAccelerationSharedAcrossLayerAt
        framework.outerPressureProfile framework.transitionLayer
          framework.steadySeparationRegime ∧
      framework.nearWallVelocityLowerAt
        framework.transitionLayer framework.steadySeparationRegime ∧
      framework.adversePressureRiseAt
        framework.outerPressureProfile framework.solidBoundary
          framework.steadySeparationRegime ∧
      framework.nearWallFlowReversesBeforeOuterFlowAt
        framework.transitionLayer framework.steadySeparationRegime ∧
      framework.zeroWallShearDefinesSeparationOnsetAt
        framework.steadyBodyFlow framework.solidBoundary
          framework.steadySeparationRegime ∧
      framework.returnFlowAndJetFormationFollowAt
        framework.steadyBodyFlow framework.steadySeparationRegime ∧
      framework.toMechanisticExplanationContext.MechanisticallyExplains
        framework.separationOnsetPhenomenon
          framework.steadySeparationRegime ∧
      framework.displacementAndWakeFeedBackOnPressureAt
        framework.steadyBodyFlow framework.steadySeparationRegime ∧
      framework.SeparationMechanismScope

theorem pressure_and_wall_retardation_establish_qualified_separation_mechanism
    (framework : BlasiusFramework T)
    (reduction : framework.EstablishedThinLayerReduction)
    (calculation : framework.SeparationMechanismCalculation)
    (scope : framework.SeparationMechanismScope) :
    framework.EstablishedSeparationMechanism := by
  rcases calculation reduction with
    ⟨pressureShared, lower, adverse, reverses, zeroShear, returnFlow,
      component, activity, organized, produces, predicts, feedback⟩
  have realized :
      framework.toMechanisticExplanationContext.MechanismRealizedFor
        framework.separationOnsetPhenomenon
          framework.steadySeparationRegime :=
    ⟨framework.wallLayerComponent, framework.frictionalRetardationActivity,
      framework.pressureImposedLayerOrganization, component, activity,
      organized, produces⟩
  have explanation :
      framework.toMechanisticExplanationContext.MechanisticallyExplains
        framework.separationOnsetPhenomenon
          framework.steadySeparationRegime :=
    organized_production_and_prediction_yield_mechanistic_explanation
      framework.toMechanisticExplanationContext
        framework.separationOnsetPhenomenon framework.steadySeparationRegime
          realized predicts
  exact
    ⟨reduction, pressureShared, lower, adverse, reverses, zeroShear,
      returnFlow, explanation, feedback, scope⟩

theorem separation_result_realizes_mechanistic_explanation
    (framework : BlasiusFramework T)
    (result : framework.EstablishedSeparationMechanism) :
    framework.toMechanisticExplanationContext.MechanisticallyExplains
      framework.separationOnsetPhenomenon
        framework.steadySeparationRegime :=
  result.2.2.2.2.2.2.2.1

theorem established_separation_retains_flow_directed_pressure_rise
    (framework : BlasiusFramework T)
    (result : framework.EstablishedSeparationMechanism) :
    framework.FlowDirectedAdversePressureRiseAt
      framework.outerPressureProfile
        framework.selectedSteadySeparationLocation :=
  result.2.2.2.1.2.2.2

theorem established_separation_retains_opposite_near_wall_and_outer_flow
    (framework : BlasiusFramework T)
    (result : framework.EstablishedSeparationMechanism) :
    framework.boundaryLayerTangentialVelocityValue
        framework.selectedReverseFlowProbeStreamwiseCoordinateValue
        framework.selectedNearWallProbeNormalCoordinateValue *
      framework.outerTangentialVelocityValue
        framework.selectedReverseFlowProbeStreamwiseCoordinateValue < 0 :=
  result.2.2.2.2.1.2.2.2.2

theorem established_separation_retains_zero_wall_normal_velocity_derivative
    (framework : BlasiusFramework T)
    (result : framework.EstablishedSeparationMechanism) :
    framework.wallNormalTangentialVelocityDerivativeValueAt
      (framework.separationLocationCoordinateValueAt
        framework.selectedSteadySeparationLocation) 0 = 0 :=
  result.2.2.2.2.2.1.2.2.2.2

def FlatPlateSetup (framework : BlasiusFramework T) : Prop :=
  framework.plateParallelToStreamAt
      framework.flatPlate framework.flatPlateRegime ∧
    framework.pressureGradientZeroAt
      framework.flatPlatePressureProfile framework.flatPlateRegime ∧
    ¬framework.separationExpectedAt
      framework.flatPlateFlow framework.flatPlateRegime

def SimilarityReductionCalculation
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedThinLayerReduction ->
    framework.FlatPlateSetup ->
      framework.SelectedFlatPlateSimilarityInputs

def EstablishedFlatPlateSimilarity
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedThinLayerReduction ∧
    framework.FlatPlateSetup ∧
      framework.mechanicalSimilarityReducesVariablesAt
          framework.flatPlateFlow framework.flatPlateRegime ∧
        framework.similarityReductionYieldsEquationAt
          framework.flatPlateFlow framework.flatPlateProfileEquation
            framework.flatPlateRegime ∧
        framework.profileBoundaryConditionsHoldAt
          framework.flatPlateProfileEquation framework.flatPlateSimilarityProfile
            framework.flatPlateRegime ∧
          framework.PrintedFlatPlateBoundaryValueProblemFormulaAt ∧
            framework.ActualFlatPlateFieldRealizationAt

theorem flat_plate_symmetry_and_similarity_establish_profile_equation
    (framework : BlasiusFramework T)
    (reduction : framework.EstablishedThinLayerReduction)
    (setup : framework.FlatPlateSetup)
    (calculation : framework.SimilarityReductionCalculation) :
    framework.EstablishedFlatPlateSimilarity := by
  have inputs := calculation reduction setup
  exact ⟨reduction, setup,
    framework.selected_similarity_inputs_derive_mechanical_reduction inputs,
    framework.selected_similarity_inputs_derive_profile_equation_equivalence inputs,
    framework.selected_similarity_inputs_derive_profile_boundary_conditions inputs,
    framework.selected_similarity_inputs_derive_the_printed_boundary_value_problem inputs,
    framework.selected_similarity_inputs_derive_actual_field_realization inputs⟩

/-- The established similarity branch retains Blasius's printed p. 8
boundary-value problem rather than only named equation and condition
predicates. -/
theorem established_flat_plate_similarity_retains_printed_boundary_value_problem
    (framework : BlasiusFramework T)
    (established : framework.EstablishedFlatPlateSimilarity) :
    framework.PrintedFlatPlateBoundaryValueProblemFormulaAt := by
  rcases established with
    ⟨_reduction, _setup, _similarity, _equation, _conditions,
      printedProblem, _actualFields⟩
  exact printedProblem

def ProfileMatchingCalculation
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedFlatPlateSimilarity ->
    framework.powerSeriesSolvesNearWallAt
        framework.flatPlatePowerSeries framework.flatPlateProfileEquation
          framework.flatPlateRegime ∧
      framework.asymptoticExpansionSolvesFarFieldAt
        framework.flatPlateAsymptoticExpansion
          framework.flatPlateProfileEquation framework.flatPlateRegime ∧
      framework.expansionsMatchedThroughSecondDerivativeAt
        framework.flatPlatePowerSeries framework.flatPlateAsymptoticExpansion
          framework.flatPlateRegime ∧
      framework.matchingYieldsProfileAt
        framework.flatPlatePowerSeries framework.flatPlateAsymptoticExpansion
          framework.flatPlateSimilarityProfile framework.flatPlateRegime ∧
      framework.profileErrorBoundedAt
        framework.flatPlateSimilarityProfile framework.flatPlateRegime ∧
      framework.numericalConstantBoundedAt
        framework.boundedProfileConstant framework.flatPlateRegime

def FlatPlateDragCalculation (framework : BlasiusFramework T) : Prop :=
  framework.numericalConstantBoundedAt
      framework.boundedProfileConstant framework.flatPlateRegime ->
    framework.dragCalculationYieldsAt
      framework.flatPlateSimilarityProfile framework.boundedProfileConstant
        framework.selectedPlateDrag framework.flatPlate
          framework.flatPlateRegime ∧
      framework.FlatPlateDragInputs

def FlatPlateScope (framework : BlasiusFramework T) : Prop :=
  ¬framework.exactModernProfileConstantClaimedAt
    framework.boundedProfileConstant framework.flatPlateRegime

def EstablishedFlatPlateResult (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedFlatPlateSimilarity ∧
    framework.powerSeriesSolvesNearWallAt
        framework.flatPlatePowerSeries framework.flatPlateProfileEquation
          framework.flatPlateRegime ∧
      framework.asymptoticExpansionSolvesFarFieldAt
        framework.flatPlateAsymptoticExpansion
          framework.flatPlateProfileEquation framework.flatPlateRegime ∧
      framework.expansionsMatchedThroughSecondDerivativeAt
        framework.flatPlatePowerSeries framework.flatPlateAsymptoticExpansion
          framework.flatPlateRegime ∧
      framework.matchingYieldsProfileAt
        framework.flatPlatePowerSeries framework.flatPlateAsymptoticExpansion
          framework.flatPlateSimilarityProfile framework.flatPlateRegime ∧
      framework.profileErrorBoundedAt
        framework.flatPlateSimilarityProfile framework.flatPlateRegime ∧
      framework.numericalConstantBoundedAt
        framework.boundedProfileConstant framework.flatPlateRegime ∧
      framework.dragCalculationYieldsAt
        framework.flatPlateSimilarityProfile framework.boundedProfileConstant
          framework.selectedPlateDrag framework.flatPlate
            framework.flatPlateRegime ∧
        framework.FlatPlateDragSourceFormulaAt ∧
          framework.FlatPlateScope ∧
            framework.FlatPlateProfileCoefficientCalibrationAt ∧
              framework.actualFlatPlateWall.NonvacuousWallDragAt

theorem matched_expansions_and_bounded_constant_establish_flat_plate_drag
    (framework : BlasiusFramework T)
    (similarity : framework.EstablishedFlatPlateSimilarity)
    (matching : framework.ProfileMatchingCalculation)
    (dragCalculation : framework.FlatPlateDragCalculation)
    (sourceFormula : framework.FlatPlateDragSourceFormulaAt)
    (scope : framework.FlatPlateScope) :
    framework.EstablishedFlatPlateResult := by
  rcases matching similarity with
    ⟨nearWall, farField, matched, profile, errorBound, constantBound⟩
  rcases dragCalculation constantBound with ⟨drag, inputs⟩
  exact
    ⟨similarity, nearWall, farField, matched, profile, errorBound,
      constantBound, drag, sourceFormula, scope, inputs.2.2.1,
      framework.the_actual_blasius_plate_realizes_nonvacuous_wall_drag
        (framework.established_flat_plate_similarity_retains_printed_boundary_value_problem similarity) inputs⟩

/-- The completed p. 15 drag calculation exposes the retained source formula
instead of leaving it behind a named drag predicate. -/
theorem flat_plate_drag_calculation_retains_source_formula
    (framework : BlasiusFramework T)
    (similarity : framework.EstablishedFlatPlateSimilarity)
    (matching : framework.ProfileMatchingCalculation)
    (dragCalculation : framework.FlatPlateDragCalculation) :
    framework.FlatPlateDragSourceFormulaAt := by
  rcases matching similarity with
    ⟨_nearWall, _farField, _matched, _profile, _errorBound, constantBound⟩
  exact framework.the_profile_and_numerical_inputs_derive_the_printed_drag_formulas
    (framework.established_flat_plate_similarity_retains_printed_boundary_value_problem similarity)
    (dragCalculation constantBound).2

theorem the_blasius_flat_plate_conclusion_consumes_the_actual_wall_force
    (framework : BlasiusFramework T) (result : framework.EstablishedFlatPlateResult) :
    framework.actualFlatPlateWall.NonvacuousWallDragAt :=
  result.2.2.2.2.2.2.2.2.2.2.2

/-- This comparison is conditional on the source's numerical bracket, not
a certification of that bracket by the profile equation. -/
theorem the_reported_source_bracket_bounds_the_actual_two_face_force
    (framework : BlasiusFramework T) (result : framework.EstablishedFlatPlateResult) :
    framework.actualFlatPlateWall.symmetricTwoFaceDrag ≤
      framework.dragValueAt framework.selectedPlateDrag := by
  have source := result.2.2.2.2.2.2.2.2.1
  have bound := framework.selectedFlatPlateDragFormulaReadout.rounded_two_sided_drag_bounds_exact_alpha_drag
    source.1 source.2.1 source.2.2.2.1 source.2.2.2.2
  rw [framework.actualFlatPlateWall.equal_face_loading_justifies_doubling]
  exact bound

theorem established_flat_plate_result_realizes_shared_controlled_truncation
    (framework : BlasiusFramework T)
    (result : framework.EstablishedFlatPlateResult) :
    framework.flatPlateProfileTruncationContext.ControlledAt
      () framework.flatPlateRegime := by
  rcases result with
    ⟨_similarity, nearWall, farField, matched, profile, errorBound,
      _constantBound, _drag, _sourceFormula, _scope, _calibration, _actualDrag⟩
  exact
    ⟨⟨rfl, nearWall, farField, matched, profile⟩,
      ⟨rfl, errorBound⟩⟩

def SteadySeparationCalculation
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSeparationMechanism ->
    framework.outerVelocityExpandedLocallyAt
        framework.outerVelocityProfile framework.steadyVelocityExpansion
          framework.steadySeparationRegime ∧
      framework.expansionTruncatedToFirstAndThirdPowersAt
        framework.steadyVelocityExpansion framework.steadySeparationRegime ∧
      framework.truncatedExpansionRepresentsSeparationQualitativelyAt
        framework.steadyVelocityExpansion framework.steadySeparationRegime ∧
      framework.coefficientCalculationYieldsBoundaryExpansionAt
        framework.steadyVelocityExpansion framework.steadyBoundaryExpansion
          framework.steadySeparationRegime ∧
      framework.separationCriterionYieldsLocationAt
        framework.steadyBoundaryExpansion
          framework.selectedSteadySeparationLocation
            framework.steadySeparationRegime ∧
      framework.separationLiesAfterPressureMinimumAt
        framework.selectedSteadySeparationLocation
          framework.pressureMinimumLocation framework.steadySeparationRegime ∧
      framework.separationFractionCalculatedAt
        framework.selectedSteadySeparationLocation
          framework.steadySeparationRegime ∧
      framework.departureAngleCalculatedAt
        framework.steadyBoundaryExpansion framework.steadySeparationRegime

def SteadySeparationScope (framework : BlasiusFramework T) : Prop :=
  ¬framework.truncatedSteadyCalculationQuantitativelyExactAt
      framework.steadyVelocityExpansion framework.steadySeparationRegime ∧
    ¬framework.departureAngleReliableAt
      framework.steadyBoundaryExpansion framework.steadySeparationRegime

def EstablishedSteadySeparation (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSeparationMechanism ∧
    framework.outerVelocityExpandedLocallyAt
        framework.outerVelocityProfile framework.steadyVelocityExpansion
          framework.steadySeparationRegime ∧
      framework.expansionTruncatedToFirstAndThirdPowersAt
        framework.steadyVelocityExpansion framework.steadySeparationRegime ∧
      framework.truncatedExpansionRepresentsSeparationQualitativelyAt
        framework.steadyVelocityExpansion framework.steadySeparationRegime ∧
      framework.coefficientCalculationYieldsBoundaryExpansionAt
        framework.steadyVelocityExpansion framework.steadyBoundaryExpansion
          framework.steadySeparationRegime ∧
      framework.separationCriterionYieldsLocationAt
        framework.steadyBoundaryExpansion
          framework.selectedSteadySeparationLocation
            framework.steadySeparationRegime ∧
      framework.separationLiesAfterPressureMinimumAt
        framework.selectedSteadySeparationLocation
          framework.pressureMinimumLocation framework.steadySeparationRegime ∧
      framework.separationFractionCalculatedAt
        framework.selectedSteadySeparationLocation
          framework.steadySeparationRegime ∧
      framework.departureAngleCalculatedAt
        framework.steadyBoundaryExpansion framework.steadySeparationRegime ∧
      framework.SteadySeparationScope

theorem truncated_pressure_route_establishes_qualified_steady_separation
    (framework : BlasiusFramework T)
    (mechanism : framework.EstablishedSeparationMechanism)
    (calculation : framework.SteadySeparationCalculation)
    (scope : framework.SteadySeparationScope) :
    framework.EstablishedSteadySeparation := by
  rcases calculation mechanism with
    ⟨expanded, truncated, qualitative, coefficients, location, afterMinimum,
      fraction, angle⟩
  exact
    ⟨mechanism, expanded, truncated, qualitative, coefficients, location,
      afterMinimum, fraction, angle, scope⟩

def ImpulsiveStartCalculation (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedThinLayerReduction ->
    framework.bodyStartsImpulsivelyAt
        framework.arbitraryBody framework.impulsiveStartRegime ∧
      framework.initialPotentialFlowReachedAt
        framework.impulsiveStartFlow framework.impulsiveStartRegime ∧
      framework.initialLayerThicknessZeroAt
        framework.transitionLayer framework.impulsiveStartRegime ∧
      framework.diffusionDominatesFirstResponseAt
        framework.impulsiveStartFlow framework.impulsiveStartRegime ∧
      framework.convectiveTermsSupplyCorrectionAt
        framework.impulsiveStartFlow framework.impulsiveStartRegime ∧
      framework.smallTimeExpansionCalculatedAt
        framework.impulsiveStartFlow framework.impulsiveTimeExpansion
          framework.impulsiveStartRegime ∧
      framework.impulsiveSeparationConditionYieldsTimeAt
        framework.impulsiveTimeExpansion framework.impulsiveSeparationTime
          framework.impulsiveStartRegime ∧
      framework.onsetResultAppliesToArbitraryCrossSectionAt
        framework.impulsiveSeparationTime framework.arbitraryBody
          framework.impulsiveStartRegime

def ImpulsiveStartScope (framework : BlasiusFramework T) : Prop :=
  framework.descriptionValidAt
      framework.thinLayerDescription framework.impulsiveStartRegime ∧
    ¬framework.descriptionValidAt
      framework.thinLayerDescription framework.developedWakeRegime ∧
    ¬framework.developedSeparatedRegionCalculatedAt
      framework.developedSeparatedFlow framework.developedWakeRegime

def EstablishedImpulsiveStart (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedThinLayerReduction ∧
    framework.bodyStartsImpulsivelyAt
        framework.arbitraryBody framework.impulsiveStartRegime ∧
      framework.initialPotentialFlowReachedAt
        framework.impulsiveStartFlow framework.impulsiveStartRegime ∧
      framework.initialLayerThicknessZeroAt
        framework.transitionLayer framework.impulsiveStartRegime ∧
      framework.diffusionDominatesFirstResponseAt
        framework.impulsiveStartFlow framework.impulsiveStartRegime ∧
      framework.convectiveTermsSupplyCorrectionAt
        framework.impulsiveStartFlow framework.impulsiveStartRegime ∧
      framework.smallTimeExpansionCalculatedAt
        framework.impulsiveStartFlow framework.impulsiveTimeExpansion
          framework.impulsiveStartRegime ∧
      framework.impulsiveSeparationConditionYieldsTimeAt
        framework.impulsiveTimeExpansion framework.impulsiveSeparationTime
          framework.impulsiveStartRegime ∧
      framework.onsetResultAppliesToArbitraryCrossSectionAt
        framework.impulsiveSeparationTime framework.arbitraryBody
          framework.impulsiveStartRegime ∧
      framework.ImpulsiveStartScope

theorem diffusion_then_convection_establishes_impulsive_onset_only
    (framework : BlasiusFramework T)
    (reduction : framework.EstablishedThinLayerReduction)
    (calculation : framework.ImpulsiveStartCalculation)
    (scope : framework.ImpulsiveStartScope) :
    framework.EstablishedImpulsiveStart := by
  rcases calculation reduction with
    ⟨starts, potential, zeroThickness, diffusion, convection, expansion,
      onsetTime, arbitraryCrossSection⟩
  exact
    ⟨reduction, starts, potential, zeroThickness, diffusion, convection,
      expansion, onsetTime, arbitraryCrossSection, scope⟩

theorem thin_layer_description_is_regime_restricted
    (framework : BlasiusFramework T)
    (result : framework.EstablishedImpulsiveStart) :
    framework.toValidityContext.RegimeRestricted
      framework.thinLayerDescription := by
  exact
    ⟨framework.impulsiveStartRegime, framework.developedWakeRegime,
      result.2.2.2.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.2.2.1⟩

def AcceleratedStartCalculation (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedImpulsiveStart ->
    framework.impulsiveStartMayInterruptFluidAt
        framework.arbitraryBody framework.impulsiveStartRegime ∧
      framework.bodyUniformlyAcceleratedAt
        framework.arbitraryBody framework.acceleratedStartRegime ∧
      framework.firstTwoPressureTermsRetainedAt
        framework.acceleratedTimeExpansion framework.acceleratedStartRegime ∧
      framework.greenCalculationYieldsCorrectionAt
        framework.acceleratedTimeExpansion
          framework.acceleratedCorrectionExpansion
            framework.acceleratedStartRegime ∧
      framework.correctedSeparationEquationHasZeroAt
        framework.acceleratedCorrectionExpansion
          framework.acceleratedSeparationTime framework.acceleratedStartRegime ∧
      framework.correctionConfirmsExistenceAt
        framework.acceleratedCorrectionExpansion
          framework.acceleratedStartRegime ∧
      framework.lowerOrderErrorAppraisedAt
        framework.lowerOrderSeparationApproximation
          framework.correctedSeparationApproximation
            framework.tenPercentAccuracy framework.acceleratedStartRegime

def AcceleratedApproximationAssessment
    (framework : BlasiusFramework T) : Prop :=
  framework.toApproximationContext.ControlledApproximation
    framework.lowerOrderDescription framework.correctedDescription
      framework.acceleratedStartRegime
        framework.selectedSeparationTimeSector framework.tenPercentAccuracy

def AcceleratedStartScope (framework : BlasiusFramework T) : Prop :=
  framework.AcceleratedApproximationAssessment ∧
    ¬framework.allSeriesConvergeAt framework.acceleratedStartRegime

def EstablishedAcceleratedStart (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedImpulsiveStart ∧
    framework.impulsiveStartMayInterruptFluidAt
        framework.arbitraryBody framework.impulsiveStartRegime ∧
      framework.bodyUniformlyAcceleratedAt
        framework.arbitraryBody framework.acceleratedStartRegime ∧
      framework.firstTwoPressureTermsRetainedAt
        framework.acceleratedTimeExpansion framework.acceleratedStartRegime ∧
      framework.greenCalculationYieldsCorrectionAt
        framework.acceleratedTimeExpansion
          framework.acceleratedCorrectionExpansion
            framework.acceleratedStartRegime ∧
      framework.correctedSeparationEquationHasZeroAt
        framework.acceleratedCorrectionExpansion
          framework.acceleratedSeparationTime framework.acceleratedStartRegime ∧
      framework.correctionConfirmsExistenceAt
        framework.acceleratedCorrectionExpansion
          framework.acceleratedStartRegime ∧
      framework.lowerOrderErrorAppraisedAt
        framework.lowerOrderSeparationApproximation
          framework.correctedSeparationApproximation
            framework.tenPercentAccuracy framework.acceleratedStartRegime ∧
      framework.AcceleratedStartScope

theorem physical_restart_and_green_correction_establish_accelerated_onset
    (framework : BlasiusFramework T)
    (impulsive : framework.EstablishedImpulsiveStart)
    (calculation : framework.AcceleratedStartCalculation)
    (scope : framework.AcceleratedStartScope) :
    framework.EstablishedAcceleratedStart := by
  rcases calculation impulsive with
    ⟨objection, accelerated, pressureTerms, correction, zero, confirms,
      errorAppraisal⟩
  exact
    ⟨impulsive, objection, accelerated, pressureTerms, correction, zero,
      confirms, errorAppraisal, scope⟩

theorem accelerated_result_exposes_controlled_accuracy_without_global_convergence
    (framework : BlasiusFramework T)
    (result : framework.EstablishedAcceleratedStart) :
    framework.AcceleratedApproximationAssessment ∧
      ¬framework.allSeriesConvergeAt framework.acceleratedStartRegime := by
  exact result.2.2.2.2.2.2.2.2

def CylinderApplicationCalculation (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSteadySeparation ->
  framework.EstablishedImpulsiveStart ->
  framework.EstablishedAcceleratedStart ->
    framework.cylinderPotentialVelocitySpecifiedAt
        framework.circularCylinder framework.outerVelocityProfile
          framework.cylinderRegime ∧
      framework.steadyCylinderEstimateYieldsLocationAt
        framework.steadyVelocityExpansion
          framework.selectedSteadySeparationLocation framework.cylinderRegime ∧
      framework.transientCylinderCalculationYieldsOnsetAt
        framework.impulsiveSeparationTime framework.impulsiveTravelDistance
          framework.cylinderRegime ∧
      framework.transientCylinderCalculationYieldsOnsetAt
        framework.acceleratedSeparationTime
          framework.acceleratedTravelDistance framework.cylinderRegime ∧
      framework.reducedOnsetIndependentOfVelocityDensityFrictionAt
        framework.impulsiveSeparationTime framework.impulsiveTravelDistance
          framework.cylinderRegime ∧
      framework.reducedOnsetIndependentOfVelocityDensityFrictionAt
        framework.acceleratedSeparationTime
          framework.acceleratedTravelDistance framework.cylinderRegime ∧
      framework.pressureResistanceCalculationYieldsAt
        framework.acceleratedStartFlow framework.pressureResistance
          framework.cylinderRegime ∧
      framework.pressureTermEqualsDoubleDisplacedFluidInertiaAt
        framework.pressureResistance framework.cylinderRegime ∧
      framework.frictionResistanceCalculationYieldsAt
        framework.acceleratedStartFlow framework.frictionResistance
          framework.cylinderRegime ∧
      framework.resistanceComponentsComposeAt
        framework.pressureResistance framework.frictionResistance
          framework.totalResistance framework.cylinderRegime ∧
      framework.reducedVariablesYieldFlowFigureAt
        framework.acceleratedStartFlow framework.cylinderFlowFigure
          framework.cylinderRegime

def CylinderApplicationScope (framework : BlasiusFramework T) : Prop :=
  ¬framework.truncatedSteadyCalculationQuantitativelyExactAt
      framework.steadyVelocityExpansion framework.cylinderRegime ∧
    ¬framework.layerThicknessIndependentOfFrictionAt
      framework.selectedLayerThickness framework.cylinderRegime ∧
    ¬framework.resistanceIndependentOfFrictionAt
      framework.totalResistance framework.cylinderRegime ∧
    ¬framework.figureQuantitativelyAccurateAt
      framework.cylinderFlowFigure framework.cylinderRegime

def EstablishedCylinderApplications
    (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSteadySeparation ∧
    framework.EstablishedImpulsiveStart ∧
      framework.EstablishedAcceleratedStart ∧
        framework.cylinderPotentialVelocitySpecifiedAt
          framework.circularCylinder framework.outerVelocityProfile
            framework.cylinderRegime ∧
        framework.steadyCylinderEstimateYieldsLocationAt
          framework.steadyVelocityExpansion
            framework.selectedSteadySeparationLocation framework.cylinderRegime ∧
        framework.transientCylinderCalculationYieldsOnsetAt
          framework.impulsiveSeparationTime framework.impulsiveTravelDistance
            framework.cylinderRegime ∧
        framework.transientCylinderCalculationYieldsOnsetAt
          framework.acceleratedSeparationTime
            framework.acceleratedTravelDistance framework.cylinderRegime ∧
        framework.reducedOnsetIndependentOfVelocityDensityFrictionAt
          framework.impulsiveSeparationTime framework.impulsiveTravelDistance
            framework.cylinderRegime ∧
        framework.reducedOnsetIndependentOfVelocityDensityFrictionAt
          framework.acceleratedSeparationTime
            framework.acceleratedTravelDistance framework.cylinderRegime ∧
        framework.pressureResistanceCalculationYieldsAt
          framework.acceleratedStartFlow framework.pressureResistance
            framework.cylinderRegime ∧
        framework.pressureTermEqualsDoubleDisplacedFluidInertiaAt
          framework.pressureResistance framework.cylinderRegime ∧
        framework.frictionResistanceCalculationYieldsAt
          framework.acceleratedStartFlow framework.frictionResistance
            framework.cylinderRegime ∧
        framework.resistanceComponentsComposeAt
          framework.pressureResistance framework.frictionResistance
            framework.totalResistance framework.cylinderRegime ∧
        framework.reducedVariablesYieldFlowFigureAt
          framework.acceleratedStartFlow framework.cylinderFlowFigure
            framework.cylinderRegime ∧
        framework.CylinderApplicationScope

theorem steady_and_unsteady_routes_establish_qualified_cylinder_applications
    (framework : BlasiusFramework T)
    (steady : framework.EstablishedSteadySeparation)
    (impulsive : framework.EstablishedImpulsiveStart)
    (accelerated : framework.EstablishedAcceleratedStart)
    (calculation : framework.CylinderApplicationCalculation)
    (scope : framework.CylinderApplicationScope) :
    framework.EstablishedCylinderApplications := by
  rcases calculation steady impulsive accelerated with
    ⟨velocity, steadyLocation, impulsiveOnset, acceleratedOnset,
      impulsiveIndependent, acceleratedIndependent, pressureResistance,
      addedInertia, frictionResistance, composed, figure⟩
  exact
    ⟨steady, impulsive, accelerated, velocity, steadyLocation,
      impulsiveOnset, acceleratedOnset, impulsiveIndependent,
      acceleratedIndependent, pressureResistance, addedInertia,
      frictionResistance, composed, figure, scope⟩

def CompletePaperResult (framework : BlasiusFramework T) : Prop :=
  framework.EstablishedSmallFrictionProgram ∧
    framework.EstablishedThinLayerReduction ∧
      framework.EstablishedSeparationMechanism ∧
        framework.EstablishedFlatPlateSimilarity ∧
          framework.EstablishedFlatPlateResult ∧
            framework.EstablishedSteadySeparation ∧
              framework.EstablishedImpulsiveStart ∧
                framework.EstablishedAcceleratedStart ∧
                  framework.EstablishedCylinderApplications

theorem independent_calculation_routes_establish_complete_blasius_argument
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (reduction : framework.EstablishedThinLayerReduction)
    (mechanism : framework.EstablishedSeparationMechanism)
    (similarity : framework.EstablishedFlatPlateSimilarity)
    (flatPlate : framework.EstablishedFlatPlateResult)
    (steady : framework.EstablishedSteadySeparation)
    (impulsive : framework.EstablishedImpulsiveStart)
    (accelerated : framework.EstablishedAcceleratedStart)
    (cylinder : framework.EstablishedCylinderApplications) :
    framework.CompletePaperResult :=
  ⟨program, reduction, mechanism, similarity, flatPlate, steady, impulsive,
    accelerated, cylinder⟩

def EpistemicScopeAssessment (framework : BlasiusFramework T) : Prop :=
  framework.statusClaimEstablishedAt
      .thinLayerReduction framework.thinLayerRegime ∧
    framework.statusClaimEstablishedAt
      .flatPlateDragLaw framework.flatPlateRegime ∧
    framework.statusClaimEstablishedAt
      .qualitativeSeparationOnset framework.steadySeparationRegime ∧
    ¬framework.statusClaimEstablishedAt
      .quantitativeCylinderSeparationAngle framework.cylinderRegime ∧
    ¬framework.statusClaimEstablishedAt
      .developedSeparatedWake framework.developedWakeRegime ∧
    ¬framework.statusClaimEstablishedAt
      .convergenceOfEverySeries framework.acceleratedStartRegime ∧
    ¬framework.statusClaimEstablishedAt
      .suppliedMeasuredPressure framework.steadySeparationRegime

def QualifiedCompletePaperResult (framework : BlasiusFramework T) : Prop :=
  framework.CompletePaperResult ∧
    framework.EpistemicScopeAssessment

theorem complete_result_preserves_derivations_approximations_and_open_scope
    (framework : BlasiusFramework T)
    (complete : framework.CompletePaperResult)
    (scope : framework.EpistemicScopeAssessment) :
    framework.QualifiedCompletePaperResult :=
  ⟨complete, scope⟩

theorem qualified_result_exposes_nonestablished_extensions
    (framework : BlasiusFramework T)
    (result : framework.QualifiedCompletePaperResult) :
    ¬framework.statusClaimEstablishedAt
        .quantitativeCylinderSeparationAngle framework.cylinderRegime ∧
      ¬framework.statusClaimEstablishedAt
        .developedSeparatedWake framework.developedWakeRegime ∧
      ¬framework.statusClaimEstablishedAt
        .convergenceOfEverySeries framework.acceleratedStartRegime ∧
      ¬framework.statusClaimEstablishedAt
        .suppliedMeasuredPressure framework.steadySeparationRegime := by
  exact
    ⟨result.2.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2⟩

def claimRegime
    (framework : BlasiusFramework T) : BlasiusModelClaim -> T.Regime
  | .smallFrictionProgram => framework.smallFrictionRegime
  | .thinLayerReduction => framework.thinLayerRegime
  | .separationMechanism => framework.steadySeparationRegime
  | .flatPlateSimilarity => framework.flatPlateRegime
  | .flatPlateDrag => framework.flatPlateRegime
  | .steadySeparation => framework.steadySeparationRegime
  | .impulsiveSeparation => framework.impulsiveStartRegime
  | .acceleratedSeparation => framework.acceleratedStartRegime
  | .cylinderApplications => framework.cylinderRegime
  | .qualifiedScope => framework.developedWakeRegime

def ModelClaimBridges (framework : BlasiusFramework T) : Prop :=
  ∀ claim,
    framework.QualifiedCompletePaperResult ->
      framework.modelEntailsClaimAt
        .thinBoundaryLayerMechanics claim (framework.claimRegime claim)

def AllModelClaims (framework : BlasiusFramework T) : Prop :=
  ∀ claim,
    framework.modelEntailsClaimAt
      .thinBoundaryLayerMechanics claim (framework.claimRegime claim)

theorem qualified_result_realizes_every_model_claim
    (framework : BlasiusFramework T)
    (result : framework.QualifiedCompletePaperResult)
    (bridges : framework.ModelClaimBridges) :
    framework.AllModelClaims := by
  intro claim
  exact bridges claim result

def TheoryModelGrounding (framework : BlasiusFramework T) : Prop :=
  framework.toTheoryModelContext.ModelConclusionsTransferToTheory
      .thinBoundaryLayerMechanics .incompressibleViscousHydrodynamics
        framework.thinLayerRegime ∧
    framework.toTheoryModelContext.ModelConclusionsAreWorldSound
      .thinBoundaryLayerMechanics .representedLowFrictionFluid
        framework.thinLayerRegime

def GroundedQualifiedPaperResult (framework : BlasiusFramework T) : Prop :=
  framework.QualifiedCompletePaperResult ∧
    framework.AllModelClaims ∧
      framework.TheoryModelGrounding

theorem qualified_result_and_grounding_establish_grounded_assessment
    (framework : BlasiusFramework T)
    (result : framework.QualifiedCompletePaperResult)
    (allClaims : framework.AllModelClaims)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedQualifiedPaperResult :=
  ⟨result, allClaims, grounding⟩

theorem grounded_assessment_transfers_thin_layer_claim_to_theory_and_world
    (framework : BlasiusFramework T)
    (grounded : framework.GroundedQualifiedPaperResult) :
    framework.theoryEntailsClaimAt
        .incompressibleViscousHydrodynamics .thinLayerReduction
          framework.thinLayerRegime ∧
      framework.claimTrueInWorldAt
        .representedLowFrictionFluid .thinLayerReduction
          framework.thinLayerRegime := by
  have modelClaim := grounded.2.1 .thinLayerReduction
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
      framework.toTheoryModelContext .thinBoundaryLayerMechanics
        .incompressibleViscousHydrodynamics .thinLayerReduction
          framework.thinLayerRegime modelClaim grounded.2.2.1,
     model_conclusion_transfers_to_world_through_representation_bridge
      framework.toTheoryModelContext .thinBoundaryLayerMechanics
        .representedLowFrictionFluid .thinLayerReduction
          framework.thinLayerRegime modelClaim grounded.2.2.2⟩

/-! ## Actual unsteady equations and conditional finite-error realizations -/

open BoundaryLayerFieldReduction

theorem established_blasius_reduction_retains_actual_unsteady_equations
    (framework : BlasiusFramework T) (result : framework.EstablishedThinLayerReduction) :
    framework.PrintedUnsteadyBoundaryLayerEquationsAt := by
  obtain ⟨_program, _governs, _twoDimensional, _coordinates, _adheres,
    _wallMatch, _thin, _scaling, _normalLower, _streamwiseOmitted,
    _curvatureRetained, _pressureNegligible, _outerPressure, _momentum,
    _continuity, _coupled, _boundaryConditions, _velocityConditions, equations⟩ := result
  exact equations

theorem source_equation_calculation_derives_the_printed_outer_acceleration_form
    (framework : BlasiusFramework T)
    (program : framework.EstablishedSmallFrictionProgram)
    (calculation : framework.ThinLayerReductionCalculation)
    {time x y : Real} (point : (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain) :
    framework.unsteadyBoundaryFieldData.density *
        framework.unsteadyBoundaryFieldData.tangentialAcceleration time x y =
      framework.unsteadyBoundaryFieldData.density *
          framework.unsteadyBoundaryFieldData.outerAcceleration time x +
        framework.unsteadyBoundaryFieldData.viscosity *
          dyy framework.unsteadyBoundaryFieldData.tangential time x y ∧
      framework.unsteadyBoundaryFieldData.continuityResidual time x y = 0 := by
  have equations := framework.established_blasius_reduction_retains_actual_unsteady_equations
    (framework.scaling_and_explicit_reduction_establish_boundary_layer_mechanics program calculation)
  have selected := equations.2.2.2.2 time x y point
  have residual : framework.unsteadyBoundaryFieldData.outerAccelerationResidual time x y = 0 := by
    rw [← framework.unsteadyBoundaryFieldData.outer_euler_input_equates_the_two_retained_momentum_forms
      selected.2.2.2.2 y]
    exact selected.2.2.1
  refine ⟨?_, selected.2.2.2.1⟩
  unfold BoundaryLayerFieldReduction.Data.outerAccelerationResidual at residual
  nlinarith [residual]

def SourceControlledUnsteadyReductionAt (framework : BlasiusFramework T)
    (time x y error : Real) : Prop :=
  framework.UnsteadyFieldRepresentationAt ∧
    (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain ∧
      framework.unsteadyBoundaryFieldData.NonvacuousControlledReductionAt time x y error

theorem primitive_unsteady_planar_balances_realize_nonvacuous_source_residual_control
    (framework : BlasiusFramework T) {time x y streamwiseBound pressureError : Real}
    (representation : framework.UnsteadyFieldRepresentationAt)
    (point : (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain)
    (full : framework.unsteadyBoundaryFieldData.FullPlanarFlowAt time x y)
    (active : framework.unsteadyBoundaryFieldData.viscosity *
      dyy framework.unsteadyBoundaryFieldData.tangential time x y ≠ 0)
    (streamwise : |dxx framework.unsteadyBoundaryFieldData.tangential time x y| ≤ streamwiseBound)
    (pressure : |dx framework.unsteadyBoundaryFieldData.pressure time x y -
      deriv (framework.unsteadyBoundaryFieldData.outerPressure time) x| ≤ pressureError) :
    framework.SourceControlledUnsteadyReductionAt time x y
      (|framework.unsteadyBoundaryFieldData.viscosity| * streamwiseBound + pressureError) :=
  ⟨representation, point,
    framework.unsteadyBoundaryFieldData.primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
      full active streamwise pressure⟩

theorem unsteady_source_order_and_longitudinal_control_bound_the_printed_operator
    (framework : BlasiusFramework T)
    {time x y epsilon viscosityScale streamwiseBound mixedBound edgeError : Real}
    (representation : framework.UnsteadyFieldRepresentationAt)
    (point : (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain)
    (epsilonNonnegative : 0 ≤ epsilon) (normalPoint : y ∈ Set.Icc 0 epsilon)
    (scale : 0 ≤ viscosityScale)
    (viscosity : framework.unsteadyBoundaryFieldData.viscosity = epsilon ^ 2 * viscosityScale)
    (full : framework.unsteadyBoundaryFieldData.fullTangentialResidual time x y = 0)
    (streamwise : |dxx framework.unsteadyBoundaryFieldData.tangential time x y| ≤ streamwiseBound)
    (mixedNonnegative : 0 ≤ mixedBound)
    (regular : ∀ z ∈ Set.Icc 0 epsilon, DifferentiableAt Real
      (fun z' => dx framework.unsteadyBoundaryFieldData.pressure time x z') z)
    (mixedControl : ∀ z ∈ Set.Icc 0 epsilon,
      |dy (dx framework.unsteadyBoundaryFieldData.pressure) time x z| ≤ mixedBound)
    (edge : |dx framework.unsteadyBoundaryFieldData.pressure time x epsilon -
      deriv (framework.unsteadyBoundaryFieldData.outerPressure time) x| ≤ edgeError) :
    framework.UnsteadyFieldRepresentationAt ∧
      (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain ∧
        |framework.unsteadyBoundaryFieldData.retainedTangentialResidual time x y| ≤
          epsilon ^ 2 * viscosityScale * streamwiseBound + epsilon * mixedBound + edgeError :=
  ⟨representation, point,
    framework.unsteadyBoundaryFieldData.source_order_and_longitudinal_control_bound_the_retained_equation
      epsilonNonnegative normalPoint scale viscosity full streamwise
      mixedNonnegative regular mixedControl edge⟩

theorem curved_source_normal_balance_controls_pressure_values_with_a_first_order_term
    (framework : BlasiusFramework T) (curvature : ScalarField)
    {time x y epsilon curvatureBound normalBound : Real}
    (representation : framework.UnsteadyFieldRepresentationAt)
    (epsilonNonnegative : 0 ≤ epsilon) (point : y ∈ Set.Icc 0 epsilon)
    (line : ∀ z ∈ Set.Icc 0 epsilon, (time, x, z) ∈ framework.unsteadyBoundaryFieldDomain)
    (curvatureNonnegative : 0 ≤ curvatureBound) (normalNonnegative : 0 ≤ normalBound)
    (regular : ∀ z ∈ Set.Icc 0 epsilon,
      DifferentiableAt Real (framework.unsteadyBoundaryFieldData.pressure time x) z)
    (balance : ∀ z ∈ Set.Icc 0 epsilon,
      framework.unsteadyBoundaryFieldData.CurvatureResolvedNormalBalanceAt curvature time x z)
    (curvatureControl : ∀ z ∈ Set.Icc 0 epsilon,
      |framework.unsteadyBoundaryFieldData.density * curvature time x z *
        framework.unsteadyBoundaryFieldData.tangential time x z ^ 2| ≤ curvatureBound)
    (normalControl : ∀ z ∈ Set.Icc 0 epsilon,
      |framework.unsteadyBoundaryFieldData.normalMechanicalResidual time x z| ≤ epsilon * normalBound) :
    framework.UnsteadyFieldRepresentationAt ∧
      (time, x, y) ∈ framework.unsteadyBoundaryFieldDomain ∧
        |framework.unsteadyBoundaryFieldData.pressure time x y -
          framework.unsteadyBoundaryFieldData.pressure time x epsilon| ≤
            epsilon * (curvatureBound + epsilon * normalBound) :=
  ⟨representation, line y point,
    framework.unsteadyBoundaryFieldData.source_normal_balance_bounds_pressure_variation_across_the_layer
      curvature epsilonNonnegative point curvatureNonnegative normalNonnegative
      regular balance curvatureControl normalControl⟩

namespace Countermodels

noncomputable def blasiusTangentialWallMatchingWithPenetration :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.tangentiallyMatchedWallWithPenetration

theorem tangential_no_slip_does_not_supply_wall_impermeability :
    blasiusTangentialWallMatchingWithPenetration.HasWallTangentialMatchingAt ∧
      blasiusTangentialWallMatchingWithPenetration.HasOuterTangentialMatchingAt ∧
        ¬blasiusTangentialWallMatchingWithPenetration.HasWallNormalMatchingAt :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.tangential_wall_matching_and_outer_recovery_do_not_prevent_penetration

def blasiusStationaryWallWithoutOuterRecovery :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.wallMatchedWithoutOuterRecovery

theorem stationary_no_slip_does_not_supply_outer_velocity_recovery :
    blasiusStationaryWallWithoutOuterRecovery.HasWallTangentialMatchingAt ∧
      blasiusStationaryWallWithoutOuterRecovery.HasWallNormalMatchingAt ∧
        ¬blasiusStationaryWallWithoutOuterRecovery.HasOuterTangentialMatchingAt :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.wall_velocity_matching_does_not_supply_outer_flow_recovery

def blasiusImpermeableOuterMatchWithTangentialSlip :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.outerMatchedImpermeableWallWithSlip

theorem impermeability_and_outer_recovery_do_not_supply_tangential_no_slip :
    blasiusImpermeableOuterMatchWithTangentialSlip.HasWallNormalMatchingAt ∧
      blasiusImpermeableOuterMatchWithTangentialSlip.HasOuterTangentialMatchingAt ∧
        ¬blasiusImpermeableOuterMatchWithTangentialSlip.HasWallTangentialMatchingAt :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.impermeability_and_outer_recovery_do_not_prevent_tangential_slip

noncomputable def blasiusFrictionContrastReadout :
    BoundaryLayerFrictionContrastReadout where
  frictionValue := 1 / 400
  layerThicknessValue := 1 / 20
  wallVelocityJumpValue := 2
  outerSecondDerivativeValue := 1
  outerViscousEffectValue := 1 / 400
  wallViscousEffectValue := 2
  negligibilityToleranceValue := 1 / 200
  globalFlowDifferenceValue := 2

theorem small_friction_does_not_make_friction_globally_irrelevant :
    blasiusFrictionContrastReadout.HasSmallFrictionLayerContrastAt ∧
      ¬blasiusFrictionContrastReadout.HasGloballyNegligibleFrictionAt := by
  norm_num [blasiusFrictionContrastReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

structure PotentialHelmholtzObstructionReadout where
  potentialWallVelocityValue : Real
  physicalWallVelocityValue : Real
  potentialBoundaryVorticityValue : Real
  observedBoundaryVorticityValue : Real
  helmholtzAssumedPressureValue : Real
  physicalBoundaryPressureValue : Real

def PotentialHelmholtzObstructionReadout.HasPotentialAdherenceFailureAt
    (readout : PotentialHelmholtzObstructionReadout) : Prop :=
  readout.potentialWallVelocityValue ≠ readout.physicalWallVelocityValue

def PotentialHelmholtzObstructionReadout.HasPotentialVorticityFailureAt
    (readout : PotentialHelmholtzObstructionReadout) : Prop :=
  readout.potentialBoundaryVorticityValue ≠
    readout.observedBoundaryVorticityValue

def PotentialHelmholtzObstructionReadout.HasHelmholtzPressureBoundaryFailureAt
    (readout : PotentialHelmholtzObstructionReadout) : Prop :=
  readout.helmholtzAssumedPressureValue ≠
    readout.physicalBoundaryPressureValue

def potentialFailuresWithoutHelmholtzPressureBoundaryFailure :
    PotentialHelmholtzObstructionReadout where
  potentialWallVelocityValue := 1
  physicalWallVelocityValue := 0
  potentialBoundaryVorticityValue := 0
  observedBoundaryVorticityValue := 1
  helmholtzAssumedPressureValue := 0
  physicalBoundaryPressureValue := 0

theorem potential_theory_failures_do_not_supply_helmholtz_pressure_boundary_failure :
    PotentialHelmholtzObstructionReadout.HasPotentialAdherenceFailureAt
        potentialFailuresWithoutHelmholtzPressureBoundaryFailure ∧
      PotentialHelmholtzObstructionReadout.HasPotentialVorticityFailureAt
          potentialFailuresWithoutHelmholtzPressureBoundaryFailure ∧
        ¬PotentialHelmholtzObstructionReadout.HasHelmholtzPressureBoundaryFailureAt
            potentialFailuresWithoutHelmholtzPressureBoundaryFailure := by
  norm_num [potentialFailuresWithoutHelmholtzPressureBoundaryFailure,
    PotentialHelmholtzObstructionReadout.HasPotentialAdherenceFailureAt,
    PotentialHelmholtzObstructionReadout.HasPotentialVorticityFailureAt,
    PotentialHelmholtzObstructionReadout.HasHelmholtzPressureBoundaryFailureAt]

structure ReducedBoundaryLayerEquationModel where
  wallTangentialVelocityValue : Real
  layerThicknessValue : Real
  momentumLeftValue : Real
  momentumRightValue : Real
  continuityLeftValue : Real
  continuityRightValue : Real

def HasAdheringThinLayerAt
    (model : ReducedBoundaryLayerEquationModel) : Prop :=
  model.wallTangentialVelocityValue = 0 ∧
    0 < model.layerThicknessValue ∧ model.layerThicknessValue < 1

def RealizesReducedBoundaryEquationsAt
    (model : ReducedBoundaryLayerEquationModel) : Prop :=
  model.momentumLeftValue = model.momentumRightValue ∧
    model.continuityLeftValue = model.continuityRightValue

noncomputable def adheringThinLayerWithoutReducedEquations :
    ReducedBoundaryLayerEquationModel where
  wallTangentialVelocityValue := 0
  layerThicknessValue := 1 / 10
  momentumLeftValue := 1
  momentumRightValue := 0
  continuityLeftValue := 1
  continuityRightValue := 0

theorem adherence_and_thinness_do_not_perform_reduction :
    HasAdheringThinLayerAt adheringThinLayerWithoutReducedEquations ∧
      ¬RealizesReducedBoundaryEquationsAt
        adheringThinLayerWithoutReducedEquations := by
  norm_num [HasAdheringThinLayerAt, RealizesReducedBoundaryEquationsAt,
    adheringThinLayerWithoutReducedEquations]

structure ReducedPressureSeparationModel where
  outerPressureAccelerationValue : Real
  layerPressureAccelerationValue : Real
  wallShearValue : Real

def InheritsOuterPressureAt
    (model : ReducedPressureSeparationModel) : Prop :=
  model.layerPressureAccelerationValue =
    model.outerPressureAccelerationValue

def HasCalculatedSeparationOnsetAt
    (model : ReducedPressureSeparationModel) : Prop :=
  model.wallShearValue = 0

def inheritedPressureWithoutSeparation : ReducedPressureSeparationModel where
  outerPressureAccelerationValue := 1
  layerPressureAccelerationValue := 1
  wallShearValue := 1

theorem outer_pressure_inheritance_does_not_calculate_separation :
    InheritsOuterPressureAt inheritedPressureWithoutSeparation ∧
      ¬HasCalculatedSeparationOnsetAt
        inheritedPressureWithoutSeparation := by
  norm_num [InheritsOuterPressureAt, HasCalculatedSeparationOnsetAt,
    inheritedPressureWithoutSeparation]

structure ReducedDirectionalPressureReadout where
  outerVelocityValue : Real
  pressureGradientValue : Real

def ReducedDirectionalPressureReadout.HasPositiveCoordinatePressureGradientAt
    (readout : ReducedDirectionalPressureReadout) : Prop :=
  0 < readout.pressureGradientValue

def ReducedDirectionalPressureReadout.HasFlowDirectedAdversePressureRiseAt
    (readout : ReducedDirectionalPressureReadout) : Prop :=
  0 < readout.outerVelocityValue * readout.pressureGradientValue

def positiveCoordinateGradientOpposingPhysicalFlow :
    ReducedDirectionalPressureReadout where
  outerVelocityValue := -1
  pressureGradientValue := 1

theorem positive_coordinate_gradient_does_not_supply_flow_directed_pressure_rise :
    ReducedDirectionalPressureReadout.HasPositiveCoordinatePressureGradientAt
        positiveCoordinateGradientOpposingPhysicalFlow ∧
      ¬ReducedDirectionalPressureReadout.HasFlowDirectedAdversePressureRiseAt
        positiveCoordinateGradientOpposingPhysicalFlow := by
  norm_num [ReducedDirectionalPressureReadout.HasPositiveCoordinatePressureGradientAt,
    ReducedDirectionalPressureReadout.HasFlowDirectedAdversePressureRiseAt,
    positiveCoordinateGradientOpposingPhysicalFlow]

structure ReducedWallShearReversalReadout where
  wallNormalVelocityDerivativeValue : Real
  nearWallVelocityValue : Real
  outerVelocityValue : Real

def ReducedWallShearReversalReadout.HasZeroWallShearAt
    (readout : ReducedWallShearReversalReadout) : Prop :=
  readout.wallNormalVelocityDerivativeValue = 0

def ReducedWallShearReversalReadout.HasNearWallFlowReversalAt
    (readout : ReducedWallShearReversalReadout) : Prop :=
  readout.nearWallVelocityValue * readout.outerVelocityValue < 0

def zeroWallShearWithoutNearWallReversal :
    ReducedWallShearReversalReadout where
  wallNormalVelocityDerivativeValue := 0
  nearWallVelocityValue := 1
  outerVelocityValue := 1

theorem zero_wall_shear_does_not_supply_near_wall_flow_reversal :
    ReducedWallShearReversalReadout.HasZeroWallShearAt
        zeroWallShearWithoutNearWallReversal ∧
      ¬ReducedWallShearReversalReadout.HasNearWallFlowReversalAt
        zeroWallShearWithoutNearWallReversal := by
  norm_num [ReducedWallShearReversalReadout.HasZeroWallShearAt,
    ReducedWallShearReversalReadout.HasNearWallFlowReversalAt,
    zeroWallShearWithoutNearWallReversal]

structure ReducedPrintedFlatPlateBoundaryValueModel where
  equationLeftValue : Nat
  equationRightValue : Nat
  wallProfileValue : Nat
  wallSlopeValue : Nat
  farFieldSlopeValue : Nat

def hasNamedFlatPlateSimilarity
    (model : ReducedPrintedFlatPlateBoundaryValueModel) : Prop :=
  0 < model.farFieldSlopeValue

def retainsPrintedFlatPlateBoundaryValueProblem
    (model : ReducedPrintedFlatPlateBoundaryValueModel) : Prop :=
  model.equationLeftValue = model.equationRightValue ∧
    model.wallProfileValue = 0 ∧
      model.wallSlopeValue = 0 ∧
        model.farFieldSlopeValue = 2

def wrongPrintedFlatPlateBoundaryValueModel :
    ReducedPrintedFlatPlateBoundaryValueModel :=
  { equationLeftValue := 0
    equationRightValue := 1
    wallProfileValue := 1
    wallSlopeValue := 1
    farFieldSlopeValue := 1 }

theorem named_flat_plate_similarity_does_not_supply_printed_boundary_value_problem :
    hasNamedFlatPlateSimilarity wrongPrintedFlatPlateBoundaryValueModel ∧
      ¬retainsPrintedFlatPlateBoundaryValueProblem
        wrongPrintedFlatPlateBoundaryValueModel := by
  simp [hasNamedFlatPlateSimilarity,
    retainsPrintedFlatPlateBoundaryValueProblem,
    wrongPrintedFlatPlateBoundaryValueModel]

structure ReducedFlatPlateSetupModel where
  pressureGradientValue : Real
  boundaryValueModel : ReducedPrintedFlatPlateBoundaryValueModel

def HasZeroPressureGradientAt
    (model : ReducedFlatPlateSetupModel) : Prop :=
  model.pressureGradientValue = 0

def RealizesFlatPlateProfileAt
    (model : ReducedFlatPlateSetupModel) : Prop :=
  retainsPrintedFlatPlateBoundaryValueProblem model.boundaryValueModel

def zeroPressureWithoutFlatPlateProfile : ReducedFlatPlateSetupModel where
  pressureGradientValue := 0
  boundaryValueModel := wrongPrintedFlatPlateBoundaryValueModel

theorem zero_pressure_gradient_does_not_supply_flat_plate_profile :
    HasZeroPressureGradientAt zeroPressureWithoutFlatPlateProfile ∧
      ¬RealizesFlatPlateProfileAt zeroPressureWithoutFlatPlateProfile := by
  norm_num [HasZeroPressureGradientAt, RealizesFlatPlateProfileAt,
    retainsPrintedFlatPlateBoundaryValueProblem,
    zeroPressureWithoutFlatPlateProfile,
    wrongPrintedFlatPlateBoundaryValueModel]

structure ReducedSimilarityMatchingModel where
  equationLeftValue : Real
  equationRightValue : Real
  wallProfileValue : Real
  wallSlopeValue : Real
  farFieldSlopeValue : Real
  nearWallSecondDerivativeValue : Real
  farFieldSecondDerivativeValue : Real
  profileConstantValue : Real
  lowerConstantBoundValue : Real
  upperConstantBoundValue : Real

def RealizesFlatPlateSimilarityAt
    (model : ReducedSimilarityMatchingModel) : Prop :=
  model.equationLeftValue = model.equationRightValue ∧
    model.wallProfileValue = 0 ∧ model.wallSlopeValue = 0 ∧
      model.farFieldSlopeValue = 2

def RealizesNumericalProfileMatchingAt
    (model : ReducedSimilarityMatchingModel) : Prop :=
  model.nearWallSecondDerivativeValue =
      model.farFieldSecondDerivativeValue ∧
    model.lowerConstantBoundValue ≤ model.profileConstantValue ∧
      model.profileConstantValue ≤ model.upperConstantBoundValue

def similarityWithoutNumericalMatching : ReducedSimilarityMatchingModel where
  equationLeftValue := 1
  equationRightValue := 1
  wallProfileValue := 0
  wallSlopeValue := 0
  farFieldSlopeValue := 2
  nearWallSecondDerivativeValue := 0
  farFieldSecondDerivativeValue := 1
  profileConstantValue := 2
  lowerConstantBoundValue := 0
  upperConstantBoundValue := 1

theorem similarity_reduction_does_not_supply_numerical_matching :
    RealizesFlatPlateSimilarityAt similarityWithoutNumericalMatching ∧
      ¬RealizesNumericalProfileMatchingAt
        similarityWithoutNumericalMatching := by
  norm_num [RealizesFlatPlateSimilarityAt,
    RealizesNumericalProfileMatchingAt, similarityWithoutNumericalMatching]

structure ReducedPressureExpansionModel where
  linearCoefficientValue : Real
  cubicCoefficientValue : Real
  omittedQuinticCoefficientValue : Real
  coordinateValue : Real
  truncatedPressureValue : Real
  fullPressureValue : Real

def HasTruncatedPressureExpansionAt
    (model : ReducedPressureExpansionModel) : Prop :=
  model.truncatedPressureValue =
      model.linearCoefficientValue * model.coordinateValue +
        model.cubicCoefficientValue * model.coordinateValue ^ 3 ∧
    model.fullPressureValue =
      model.truncatedPressureValue +
        model.omittedQuinticCoefficientValue * model.coordinateValue ^ 5

def IsQuantitativelyExactPressureAt
    (model : ReducedPressureExpansionModel) : Prop :=
  model.truncatedPressureValue = model.fullPressureValue

def truncatedPressureWithOmittedTerm : ReducedPressureExpansionModel where
  linearCoefficientValue := 1
  cubicCoefficientValue := 0
  omittedQuinticCoefficientValue := 1
  coordinateValue := 1
  truncatedPressureValue := 1
  fullPressureValue := 2

theorem truncated_pressure_expansion_need_not_be_quantitatively_exact :
    HasTruncatedPressureExpansionAt truncatedPressureWithOmittedTerm ∧
      ¬IsQuantitativelyExactPressureAt
        truncatedPressureWithOmittedTerm := by
  norm_num [HasTruncatedPressureExpansionAt,
    IsQuantitativelyExactPressureAt, truncatedPressureWithOmittedTerm]

structure ReducedSeparationWakeModel where
  wallShearValue : Real
  developedWakeExtentValue : Real

def HasZeroWallShearOnsetAt
    (model : ReducedSeparationWakeModel) : Prop :=
  model.wallShearValue = 0

def HasDevelopedSeparatedWakeAt
    (model : ReducedSeparationWakeModel) : Prop :=
  0 < model.developedWakeExtentValue

def separationOnsetWithoutDevelopedWake : ReducedSeparationWakeModel where
  wallShearValue := 0
  developedWakeExtentValue := 0

theorem onset_criterion_does_not_model_developed_wake :
    HasZeroWallShearOnsetAt separationOnsetWithoutDevelopedWake ∧
      ¬HasDevelopedSeparatedWakeAt
        separationOnsetWithoutDevelopedWake := by
  norm_num [HasZeroWallShearOnsetAt, HasDevelopedSeparatedWakeAt,
    separationOnsetWithoutDevelopedWake]

structure StartProtocolReadout where
  initialBodySpeedValue : Real
  postStartBodySpeedValue : Real
  startDurationValue : Real
  bodyAccelerationValue : Real

def StartProtocolReadout.HasImpulsiveInitialConditionAt
    (readout : StartProtocolReadout) : Prop :=
  readout.initialBodySpeedValue = 0 ∧
    0 < readout.postStartBodySpeedValue ∧
      readout.startDurationValue = 0

def StartProtocolReadout.HasUniformAccelerationAt
    (readout : StartProtocolReadout) : Prop :=
  readout.initialBodySpeedValue = 0 ∧
    0 < readout.bodyAccelerationValue ∧
      0 < readout.startDurationValue ∧
        readout.postStartBodySpeedValue =
          readout.bodyAccelerationValue * readout.startDurationValue

def impulsiveStartReadout : StartProtocolReadout where
  initialBodySpeedValue := 0
  postStartBodySpeedValue := 1
  startDurationValue := 0
  bodyAccelerationValue := 0

def uniformlyAcceleratedStartReadout : StartProtocolReadout where
  initialBodySpeedValue := 0
  postStartBodySpeedValue := 1
  startDurationValue := 1
  bodyAccelerationValue := 1

theorem impulsive_and_accelerated_starts_are_not_interchangeable :
    impulsiveStartReadout.HasImpulsiveInitialConditionAt ∧
      ¬impulsiveStartReadout.HasUniformAccelerationAt ∧
        uniformlyAcceleratedStartReadout.HasUniformAccelerationAt ∧
          ¬uniformlyAcceleratedStartReadout.HasImpulsiveInitialConditionAt := by
  norm_num [impulsiveStartReadout, uniformlyAcceleratedStartReadout,
    StartProtocolReadout.HasImpulsiveInitialConditionAt,
    StartProtocolReadout.HasUniformAccelerationAt]

structure ReducedSeriesConvergenceModel where
  correctedSeparationResidualValue : Real
  evaluationPointValue : Real
  firstSeriesRadiusValue : Real
  secondSeriesRadiusValue : Real

def HasCorrectedSeparationZeroAt
    (model : ReducedSeriesConvergenceModel) : Prop :=
  model.correctedSeparationResidualValue = 0

def HasEverySelectedSeriesConvergentAt
    (model : ReducedSeriesConvergenceModel) : Prop :=
  |model.evaluationPointValue| < model.firstSeriesRadiusValue ∧
    |model.evaluationPointValue| < model.secondSeriesRadiusValue

def correctedZeroOutsideOneSeriesRadius : ReducedSeriesConvergenceModel where
  correctedSeparationResidualValue := 0
  evaluationPointValue := 1
  firstSeriesRadiusValue := 2
  secondSeriesRadiusValue := 0

theorem corrected_zero_does_not_prove_every_series_converges :
    HasCorrectedSeparationZeroAt correctedZeroOutsideOneSeriesRadius ∧
      ¬HasEverySelectedSeriesConvergentAt
        correctedZeroOutsideOneSeriesRadius := by
  norm_num [HasCorrectedSeparationZeroAt,
    HasEverySelectedSeriesConvergentAt, correctedZeroOutsideOneSeriesRadius]

structure ReducedFrictionScalingComparison where
  firstFrictionValue : Real
  secondFrictionValue : Real
  firstOnsetValue : Real
  secondOnsetValue : Real
  firstThicknessValue : Real
  secondThicknessValue : Real
  firstResistanceValue : Real
  secondResistanceValue : Real

def HasFrictionIndependentReducedOnsetAt
    (model : ReducedFrictionScalingComparison) : Prop :=
  model.firstFrictionValue ≠ model.secondFrictionValue ∧
    model.firstOnsetValue = model.secondOnsetValue

def HasFrictionIndependentThicknessAt
    (model : ReducedFrictionScalingComparison) : Prop :=
  model.firstThicknessValue = model.secondThicknessValue

def HasFrictionIndependentResistanceAt
    (model : ReducedFrictionScalingComparison) : Prop :=
  model.firstResistanceValue = model.secondResistanceValue

def invariantOnsetWithFrictionDependentLayerAndDrag :
    ReducedFrictionScalingComparison where
  firstFrictionValue := 1
  secondFrictionValue := 4
  firstOnsetValue := 1
  secondOnsetValue := 1
  firstThicknessValue := 1
  secondThicknessValue := 2
  firstResistanceValue := 1
  secondResistanceValue := 2

theorem reduced_onset_independence_does_not_globalize_to_thickness_or_drag :
    HasFrictionIndependentReducedOnsetAt
        invariantOnsetWithFrictionDependentLayerAndDrag ∧
      ¬HasFrictionIndependentThicknessAt
          invariantOnsetWithFrictionDependentLayerAndDrag ∧
        ¬HasFrictionIndependentResistanceAt
          invariantOnsetWithFrictionDependentLayerAndDrag := by
  norm_num [HasFrictionIndependentReducedOnsetAt,
    HasFrictionIndependentThicknessAt,
    HasFrictionIndependentResistanceAt,
    invariantOnsetWithFrictionDependentLayerAndDrag]

structure ReducedSeparatedFlowFigureModel where
  calculatedStreamlineCount : Nat
  calculatedSeparationValue : Real
  measuredSeparationValue : Real
  allowedErrorValue : Real

def HasCalculatedFlowFigureAt
    (model : ReducedSeparatedFlowFigureModel) : Prop :=
  0 < model.calculatedStreamlineCount

def IsQuantitativelyAccurateSeparatedFlowAt
    (model : ReducedSeparatedFlowFigureModel) : Prop :=
  |model.calculatedSeparationValue - model.measuredSeparationValue| ≤
    model.allowedErrorValue

def calculatedFigureWithoutQuantitativeAccuracy :
    ReducedSeparatedFlowFigureModel where
  calculatedStreamlineCount := 1
  calculatedSeparationValue := 0
  measuredSeparationValue := 1
  allowedErrorValue := 0

theorem calculated_figure_need_not_be_quantitative_separated_flow :
    HasCalculatedFlowFigureAt calculatedFigureWithoutQuantitativeAccuracy ∧
      ¬IsQuantitativelyAccurateSeparatedFlowAt
        calculatedFigureWithoutQuantitativeAccuracy := by
  norm_num [HasCalculatedFlowFigureAt,
    IsQuantitativelyAccurateSeparatedFlowAt,
    calculatedFigureWithoutQuantitativeAccuracy]

structure ReducedBoundaryLayerGroundingReadout where
  reducedMomentumResidual : Nat
  modeledMomentumResidual : Nat
  theoryMomentumResidual : Nat
  observedMomentumResidual : Nat

def completedUngroundedBoundaryLayer : ReducedBoundaryLayerGroundingReadout where
  reducedMomentumResidual := 0
  modeledMomentumResidual := 0
  theoryMomentumResidual := 1
  observedMomentumResidual := 2

def completedButUngrounded :
    TheoryModelContext Unit Unit Unit Unit Unit where
  modelOf := fun _ _ =>
    completedUngroundedBoundaryLayer.reducedMomentumResidual =
      completedUngroundedBoundaryLayer.modeledMomentumResidual
  represents := fun _ _ _ =>
    completedUngroundedBoundaryLayer.modeledMomentumResidual =
      completedUngroundedBoundaryLayer.observedMomentumResidual
  modelEntails := fun _ _ _ =>
    completedUngroundedBoundaryLayer.reducedMomentumResidual =
      completedUngroundedBoundaryLayer.modeledMomentumResidual
  theoryEntails := fun _ _ _ =>
    completedUngroundedBoundaryLayer.reducedMomentumResidual =
      completedUngroundedBoundaryLayer.theoryMomentumResidual
  trueIn := fun _ _ _ =>
    completedUngroundedBoundaryLayer.reducedMomentumResidual =
      completedUngroundedBoundaryLayer.observedMomentumResidual

theorem technical_completion_does_not_supply_grounding :
    completedButUngrounded.modelEntails () () () ∧
      ¬completedButUngrounded.theoryEntails () () () ∧
        ¬completedButUngrounded.trueIn () () () := by
  norm_num [completedButUngrounded, completedUngroundedBoundaryLayer]

end Countermodels

end BlasiusFramework

/-! The printed accelerated-start coefficients on pp. 34-35 compare two
truncations of the separation equation. They are rounded source reports, not
exact solutions of the fluid equations or a certified ten-percent bound.
Here the observable is the local acceleration gradient w'(x), with
t^2 w'(x) equal to the reported negative coefficient. This comparison model
does not replace the paper's symmetry, early-time, or boundary-layer inputs. -/
namespace AcceleratedSeparationComparison

noncomputable section

def earlierCoefficient : Real := -117 / 50

def correctedCoefficient : Real := -52 / 25

def coefficientContext : ApproximationContext Real Real Real Real Real where
  predictions :=
    { observableIn := fun gradient regime => gradient = regime ∧ regime < 0
      predicts := fun coefficient _ value => value = coefficient }
  validity := { validAt := fun coefficient gradient => coefficient < 0 ∧ gradient < 0 }
  agreesWithin := fun error left right => |left - right| ≤ error

def selectedGradient (gradient : Real) : ObservableSector Real :=
  fun observedGradient => observedGradient = gradient

def squaredTimeContext : ApproximationContext Real Real Real Real Real :=
  coefficientContext.mapValues (fun gradient coefficient => coefficient / gradient)
    (fun error left right => |left - right| ≤ error)

theorem reported_coefficients_have_distinct_relative_error_conventions :
    |earlierCoefficient - correctedCoefficient| = 13 / 50 ∧
      |earlierCoefficient - correctedCoefficient| / |correctedCoefficient| = 1 / 8 ∧
      |earlierCoefficient - correctedCoefficient| / |earlierCoefficient| = 1 / 9 ∧
      ¬|earlierCoefficient - correctedCoefficient| ≤ (1 / 10) * |correctedCoefficient| := by
  norm_num [earlierCoefficient, correctedCoefficient]

theorem reported_coefficients_realize_an_active_comparison
    (gradient : Real) (decelerating : gradient < 0) :
    coefficientContext.ControlledApproximation earlierCoefficient correctedCoefficient
      gradient (selectedGradient gradient) (13 / 50) := by
  refine ⟨⟨?_, decelerating⟩, ⟨?_, decelerating⟩, ?_, ?_⟩
  · norm_num [earlierCoefficient]
  · norm_num [correctedCoefficient]
  · exact ⟨gradient, correctedCoefficient, rfl, ⟨rfl, decelerating⟩, rfl⟩
  · intro observable _selected _applicable value predicted
    refine ⟨earlierCoefficient, rfl, ?_⟩
    change value = correctedCoefficient at predicted
    rw [predicted]
    exact le_of_eq reported_coefficients_have_distinct_relative_error_conventions.1

theorem controlled_coefficient_comparison_bounds_squared_time
    (approximate target gradient error : Real)
    (controlled : coefficientContext.ControlledApproximation approximate target
      gradient (selectedGradient gradient) error) :
    squaredTimeContext.ControlledApproximation approximate target
      gradient (selectedGradient gradient) (error / |gradient|) := by
  apply controlled_approximation_transfers_through_a_stable_readout
    coefficientContext _ _ _ _ _ _ _ _ controlled
  intro observable selected _applicable left right agreement
  change observable = gradient at selected
  subst observable
  rw [← sub_div, abs_div]
  exact div_le_div_of_nonneg_right agreement (abs_nonneg _)

theorem reported_squared_times_are_positive_and_have_ratio_nine_eighths
    (gradient : Real) (decelerating : gradient < 0) :
    0 < earlierCoefficient / gradient ∧
      0 < correctedCoefficient / gradient ∧
      (earlierCoefficient / gradient) / (correctedCoefficient / gradient) = 9 / 8 := by
  refine ⟨div_pos_of_neg_of_neg (by norm_num [earlierCoefficient]) decelerating,
    div_pos_of_neg_of_neg (by norm_num [correctedCoefficient]) decelerating, ?_⟩
  have nonzero : gradient ≠ 0 := ne_of_lt decelerating
  dsimp [earlierCoefficient, correctedCoefficient]
  field_simp
  ring

/-- Accuracy against a target requires a separate corrected-to-target input;
the printed comparison cannot supply that missing estimate. -/
theorem corrected_to_target_control_composes_with_the_reported_comparison
    (target gradient error : Real)
    (targetControl : coefficientContext.ControlledApproximation correctedCoefficient target
      gradient (selectedGradient gradient) error) :
    coefficientContext.ControlledApproximation earlierCoefficient target
      gradient (selectedGradient gradient) (13 / 50 + error) := by
  apply controlled_approximations_compose_with_an_explicit_accuracy_rule
    coefficientContext _ _ _ _ _ _ _ _
      (reported_coefficients_realize_an_active_comparison gradient targetControl.1.2)
      targetControl
  intro left middle right first second
  exact (abs_sub_le left middle right).trans (add_le_add first second)

theorem corrected_to_target_control_gives_the_total_squared_time_error
    (target gradient error : Real)
    (targetControl : coefficientContext.ControlledApproximation correctedCoefficient target
      gradient (selectedGradient gradient) error) :
    squaredTimeContext.ControlledApproximation earlierCoefficient target
      gradient (selectedGradient gradient) ((13 / 50 + error) / |gradient|) :=
  controlled_coefficient_comparison_bounds_squared_time _ _ _ _
    (corrected_to_target_control_composes_with_the_reported_comparison _ _ _ targetControl)

end

end AcceleratedSeparationComparison

/-!
Constructed profiles test the distinction between physical wall data and
the solved boundary-value problem. They have actual no-slip/outer matching,
incompressible similarity velocities, and nonzero integrated wall forces.
They deliberately fail the profile ODE; no numerical Blasius solution is
claimed for these controls.
-/
namespace FlatPlateProfileControls

open MeasureTheory Filter
open scoped Topology

noncomputable section

def profile (alpha coordinate : Real) : Real :=
  2 * coordinate + 4 / alpha * (Real.exp (-alpha * coordinate / 2) - 1)

def first (alpha : Real) : Real → Real := deriv (profile alpha)
def second (alpha : Real) : Real → Real := deriv (first alpha)
def third (alpha : Real) : Real → Real := deriv (second alpha)

theorem the_profile_has_its_actual_first_derivative
    (alpha : Real) (positive : 0 < alpha) (coordinate : Real) :
    HasDerivAt (profile alpha) (2 * (1 - Real.exp (-alpha * coordinate / 2))) coordinate := by
  have exponential := (((hasDerivAt_id' coordinate).const_mul (-alpha)).div_const 2).exp
  have derivative := ((hasDerivAt_id' coordinate).const_mul 2).add
    ((exponential.sub_const 1).const_mul (4 / alpha))
  convert derivative using 1
  simp only [mul_one]
  field_simp
  ring

theorem actual_first_derivative_formula
    (alpha : Real) (positive : 0 < alpha) (coordinate : Real) :
    first alpha coordinate = 2 * (1 - Real.exp (-alpha * coordinate / 2)) :=
  (the_profile_has_its_actual_first_derivative alpha positive coordinate).deriv

theorem the_profile_has_its_actual_second_derivative
    (alpha : Real) (positive : 0 < alpha) (coordinate : Real) :
    HasDerivAt (first alpha) (alpha * Real.exp (-alpha * coordinate / 2)) coordinate := by
  rw [show first alpha = fun z => 2 * (1 - Real.exp (-alpha * z / 2)) from
    funext (actual_first_derivative_formula alpha positive)]
  have exponential := (((hasDerivAt_id' coordinate).const_mul (-alpha)).div_const 2).exp
  convert (((hasDerivAt_const coordinate (1 : Real)).sub exponential).const_mul 2) using 1
  ring

theorem actual_second_derivative_formula
    (alpha : Real) (positive : 0 < alpha) (coordinate : Real) :
    second alpha coordinate = alpha * Real.exp (-alpha * coordinate / 2) :=
  (the_profile_has_its_actual_second_derivative alpha positive coordinate).deriv

theorem the_profile_has_its_actual_third_derivative
    (alpha : Real) (positive : 0 < alpha) (coordinate : Real) :
    HasDerivAt (second alpha) (-(alpha ^ 2 / 2) * Real.exp (-alpha * coordinate / 2)) coordinate := by
  rw [show second alpha = fun z => alpha * Real.exp (-alpha * z / 2) from
    funext (actual_second_derivative_formula alpha positive)]
  have exponential := (((hasDerivAt_id' coordinate).const_mul (-alpha)).div_const 2).exp
  convert exponential.const_mul alpha using 1
  ring

theorem actual_third_derivative_formula
    (alpha : Real) (positive : 0 < alpha) (coordinate : Real) :
    third alpha coordinate = -(alpha ^ 2 / 2) * Real.exp (-alpha * coordinate / 2) :=
  (the_profile_has_its_actual_third_derivative alpha positive coordinate).deriv

theorem the_same_profile_retains_the_original_wall_and_outer_normalization
    (alpha : Real) (positive : 0 < alpha) :
    profile alpha 0 = 0 ∧ first alpha 0 = 0 ∧ Tendsto (first alpha) atTop (nhds 2) := by
  refine ⟨by simp [profile], by rw [actual_first_derivative_formula alpha positive]; simp, ?_⟩
  have exponential : Tendsto (fun coordinate => Real.exp (-alpha * coordinate / 2)) atTop (nhds 0) := by
    have scale : Tendsto (fun coordinate : Real => alpha / 2 * coordinate) atTop atTop :=
      tendsto_id.const_mul_atTop (show 0 < alpha / 2 by positivity)
    have same : (fun coordinate => Real.exp (-alpha * coordinate / 2)) =
        (fun coordinate => Real.exp (-(alpha / 2 * coordinate))) := by
      funext coordinate
      congr 1
      ring
    rw [same]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp scale
  rw [show first alpha = fun z => 2 * (1 - Real.exp (-alpha * z / 2)) from
    funext (actual_first_derivative_formula alpha positive)]
  simpa using ((tendsto_const_nhds : Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1)).sub
    exponential).const_mul 2

def coordinateScale (x : Real) : Real := 1 / (2 * Real.sqrt x)
def coordinate (x y : Real) : Real := coordinateScale x * y

def tangential (alpha x y : Real) : Real := (1 / 2 : Real) * first alpha (coordinate x y)

def normal (alpha x y : Real) : Real :=
  coordinateScale x * (coordinate x y * first alpha (coordinate x y) - profile alpha (coordinate x y))

def wall (alpha : Real) : PlanarWallTraction.Data where
  dynamicViscosity := 1
  width := 2
  length := 9
  tangential := tangential alpha
  normal := normal alpha

theorem the_similarity_coordinate_has_its_actual_streamwise_derivative
    (x : Real) (positive : 0 < x) :
    HasDerivAt coordinateScale (-coordinateScale x / (2 * x)) x := by
  have rootPositive := Real.sqrt_pos.2 positive
  have rootSquare := Real.sq_sqrt positive.le
  have derivative := (hasDerivAt_const x (1 : Real)).div
    ((Real.hasDerivAt_sqrt positive.ne').const_mul 2) (by positivity)
  convert derivative using 1
  dsimp [coordinateScale]
  field_simp
  nlinarith

theorem the_similarity_scale_retains_the_physical_streamwise_coordinate
    (x : Real) (positive : 0 < x) : coordinateScale x ^ 2 = 1 / (4 * x) := by
  have rootPositive := Real.sqrt_pos.2 positive
  have rootSquare := Real.sq_sqrt positive.le
  unfold coordinateScale
  field_simp
  nlinarith

theorem the_actual_similarity_velocity_field_is_incompressible
    (alpha : Real) (positive : 0 < alpha) (x y : Real) (downstream : 0 < x) :
    deriv (fun streamwise => tangential alpha streamwise y) x +
      deriv (normal alpha x) y = 0 := by
  have streamCoordinate := (the_similarity_coordinate_has_its_actual_streamwise_derivative x downstream).mul_const y
  have streamVelocity := ((the_profile_has_its_actual_second_derivative alpha positive (coordinate x y)).comp
    x streamCoordinate).const_mul (1 / 2 : Real)
  have normalCoordinate : HasDerivAt (coordinate x) (coordinateScale x) y := by
    simpa only [coordinate, mul_one] using (hasDerivAt_id y).const_mul (coordinateScale x)
  have normalFirst := (the_profile_has_its_actual_second_derivative alpha positive (coordinate x y)).comp
    y normalCoordinate
  have normalProfile := (the_profile_has_its_actual_first_derivative alpha positive (coordinate x y)).comp
    y normalCoordinate
  have normalVelocity := ((normalCoordinate.mul normalFirst).sub normalProfile).const_mul (coordinateScale x)
  have ux := streamVelocity.deriv
  have vy := normalVelocity.deriv
  simp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply] at ux vy
  change deriv (fun streamwise => (1 / 2 : Real) * first alpha (coordinateScale streamwise * y)) x +
    deriv (fun height => coordinateScale x *
      (coordinate x height * first alpha (coordinate x height) - profile alpha (coordinate x height))) y = 0
  rw [ux, vy, ← actual_first_derivative_formula alpha positive (coordinate x y)]
  have scale := the_similarity_scale_retains_the_physical_streamwise_coordinate x downstream
  dsimp only [coordinate]
  calc
    _ = (coordinateScale x ^ 2 - 1 / (4 * x)) * (coordinateScale x * y) *
        (alpha * Real.exp (-alpha * (coordinateScale x * y) / 2)) := by ring
    _ = 0 := by rw [scale]; ring

theorem the_actual_wall_profiles_are_regular_and_adherent
    (alpha : Real) (positive : 0 < alpha) : (wall alpha).PhysicalWallAt := by
  have boundary := the_same_profile_retains_the_original_wall_and_outer_normalization alpha positive
  have noPenetration : ∀ x, 0 < x → (wall alpha).normal x 0 = 0 := by
    intro x hx
    simp [wall, normal, coordinate, boundary.1]
  refine ⟨by norm_num [wall], by norm_num [wall], by norm_num [wall], ?_, ?_⟩
  · intro x hx
    refine ⟨?_, noPenetration x hx⟩
    simp [wall, tangential, coordinate, boundary.2.1]
  · intro x hx hlength
    have derivative := PlanarWallTraction.scaled_profile_has_its_actual_one_sided_wall_derivative
      (first alpha) (the_profile_has_its_actual_second_derivative alpha positive 0).differentiableAt.differentiableWithinAt
      (1 / 2) (coordinateScale x) (by unfold coordinateScale; positivity)
    exact ⟨by simpa only [wall, tangential, coordinate] using derivative.differentiableWithinAt,
      ((wall alpha).impermeable_wall_normal_velocity_has_zero_derivative noPenetration x hx).differentiableAt⟩

theorem the_actual_wall_stress_has_the_source_square_root_shape
    (alpha : Real) (positive : 0 < alpha) (x : Real) :
    (wall alpha).traction x = (alpha / 4) / Real.sqrt x := by
  have boundary := the_same_profile_retains_the_original_wall_and_outer_normalization alpha positive
  have normalZero : (fun streamwise => normal alpha streamwise 0) = fun _ => (0 : Real) := by
    funext streamwise
    simp [normal, coordinate, boundary.1]
  have derivative := PlanarWallTraction.scaled_profile_wall_gradient_uses_the_same_profile_derivative
    (first alpha) (the_profile_has_its_actual_second_derivative alpha positive 0).differentiableAt.differentiableWithinAt
    (1 / 2) (coordinateScale x) (by unfold coordinateScale; positivity)
  have slope : derivWithin (first alpha) (Set.Ici 0) 0 = alpha := by
    simpa using (the_profile_has_its_actual_second_derivative alpha positive 0).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici (0 : Real)) 0 (by simp))
  simp only [PlanarWallTraction.Data.traction, PlanarWallTraction.Data.wallNormalTangentialDerivative,
    PlanarWallTraction.Data.wallTangentialNormalDerivative, wall, normalZero,
    deriv_const, add_zero, one_mul]
  change derivWithin (fun y => (1 / 2 : Real) * first alpha (coordinateScale x * y)) (Set.Ici 0) 0 = _
  rw [derivative, slope]
  unfold coordinateScale
  ring

theorem the_actual_profile_has_nonvacuous_finite_wall_drag
    (alpha : Real) (positive : 0 < alpha) : (wall alpha).NonvacuousWallDragAt := by
  apply (wall alpha).physical_square_root_wall_shear_realizes_nonvacuous_drag
    (the_actual_wall_profiles_are_regular_and_adherent alpha positive) (alpha / 4) (by positivity)
  intro x hx hlength
  exact the_actual_wall_stress_has_the_source_square_root_shape alpha positive x

theorem the_actual_profile_integrates_to_one_and_two_face_forces
    (alpha : Real) (positive : 0 < alpha) :
    (wall alpha).oneFaceDrag = 3 * alpha ∧ (wall alpha).symmetricTwoFaceDrag = 6 * alpha := by
  have law : (wall alpha).SquareRootShearLawAt (alpha / 4) :=
    fun x hx hlength => the_actual_wall_stress_has_the_source_square_root_shape alpha positive x
  have oneFace := (wall alpha).integrating_the_actual_wall_shear_derives_one_face_drag
    (by norm_num [wall]) (alpha / 4) law
  have twoFace := (wall alpha).symmetric_faces_have_the_derived_total_drag
    (by norm_num [wall]) (alpha / 4) law
  have rootNine : Real.sqrt 9 = 3 := by
    rw [show (9 : Real) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : Real) ≤ 3)]
  constructor
  · rw [oneFace]
    change 2 * 2 * (alpha / 4) * Real.sqrt 9 = 3 * alpha
    rw [rootNine]
    ring
  · rw [twoFace]
    change 4 * 2 * (alpha / 4) * Real.sqrt 9 = 6 * alpha
    rw [rootNine]
    ring

theorem the_actual_tangential_velocity_recovers_the_outer_stream
    (alpha : Real) (positive : 0 < alpha) (x : Real) (downstream : 0 < x) :
    Tendsto (tangential alpha x) atTop (nhds 1) := by
  have scalePositive : 0 < coordinateScale x := by unfold coordinateScale; positivity
  have scaled := (the_same_profile_retains_the_original_wall_and_outer_normalization alpha positive).2.2.comp
    (tendsto_id.const_mul_atTop scalePositive)
  simpa only [tangential, coordinate, Function.comp_def, one_div_mul_cancel (by norm_num : (2 : Real) ≠ 0)]
    using scaled.const_mul (1 / 2 : Real)

def RetainedProfileControl (alpha : Real) : Prop :=
  (profile alpha 0 = 0 ∧ first alpha 0 = 0 ∧ Tendsto (first alpha) atTop (nhds 2)) ∧
    (∀ x, 0 < x → Tendsto (tangential alpha x) atTop (nhds 1)) ∧
      (∀ x y, 0 < x → deriv (fun streamwise => tangential alpha streamwise y) x +
        deriv (normal alpha x) y = 0) ∧
        (wall alpha).NonvacuousWallDragAt ∧ second alpha 0 = alpha

theorem the_profile_control_retains_actual_kinematics_and_force
    (alpha : Real) (positive : 0 < alpha) : RetainedProfileControl alpha :=
  ⟨the_same_profile_retains_the_original_wall_and_outer_normalization alpha positive,
    the_actual_tangential_velocity_recovers_the_outer_stream alpha positive,
    the_actual_similarity_velocity_field_is_incompressible alpha positive,
    the_actual_profile_has_nonvacuous_finite_wall_drag alpha positive,
    by simpa using actual_second_derivative_formula alpha positive 0⟩

def ProfileEquationAt (alpha : Real) : Prop :=
  ∀ coordinate, 0 ≤ coordinate → profile alpha coordinate * second alpha coordinate = -third alpha coordinate

theorem wall_matching_and_finite_drag_do_not_solve_the_actual_profile_equation
    (alpha : Real) (positive : 0 < alpha) :
    RetainedProfileControl alpha ∧ ¬ ProfileEquationAt alpha := by
  refine ⟨the_profile_control_retains_actual_kinematics_and_force alpha positive, ?_⟩
  intro equation
  have atWall := equation 0 le_rfl
  rw [actual_second_derivative_formula alpha positive, actual_third_derivative_formula alpha positive] at atWall
  simp [profile] at atWall
  nlinarith [sq_pos_of_pos positive]

def reportedBracket (value : Real) : Prop :=
  (1326 : Real) / 1000 ≤ value ∧ value ≤ (1327 : Real) / 1000

theorem a_reported_coefficient_bracket_does_not_solve_the_profile_equation :
    (RetainedProfileControl (2653 / 2000) ∧ reportedBracket (2653 / 2000)) ∧
      ¬ ProfileEquationAt (2653 / 2000) := by
  have control := wall_matching_and_finite_drag_do_not_solve_the_actual_profile_equation
    (2653 / 2000) (by norm_num)
  exact ⟨⟨control.1, by norm_num [reportedBracket]⟩, control.2⟩

theorem a_reported_coefficient_does_not_calibrate_an_independent_wall_profile :
    (RetainedProfileControl 2 ∧ reportedBracket (2653 / 2000)) ∧
      ¬ (2653 / 2000 : Real) = second 2 0 := by
  refine ⟨⟨the_profile_control_retains_actual_kinematics_and_force 2 (by norm_num),
    by norm_num [reportedBracket]⟩, ?_⟩
  rw [actual_second_derivative_formula 2 (by norm_num)]
  simp only [mul_zero, zero_div, Real.exp_zero]
  norm_num

theorem the_rounded_two_face_report_is_not_the_actual_force :
    (RetainedProfileControl (2653 / 2000) ∧ reportedBracket (2653 / 2000)) ∧
      ¬ (wall (2653 / 2000)).symmetricTwoFaceDrag = (1327 : Real) / 1000 * 2 * Real.sqrt 9 := by
  refine ⟨⟨the_profile_control_retains_actual_kinematics_and_force _ (by norm_num),
    by norm_num [reportedBracket]⟩, ?_⟩
  rw [(the_actual_profile_integrates_to_one_and_two_face_forces (2653 / 2000) (by norm_num)).2]
  rw [show (9 : Real) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : Real) ≤ 3)]
  norm_num

theorem finite_wall_force_coexists_with_a_leading_edge_stress_singularity
    (alpha : Real) (positive : 0 < alpha) :
    (wall alpha).NonvacuousWallDragAt ∧ Tendsto (wall alpha).traction (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine ⟨the_actual_profile_has_nonvacuous_finite_wall_drag alpha positive, ?_⟩
  have power := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : Real) < 0)).const_mul_atTop
    (show 0 < alpha / 4 by positivity)
  apply power.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [the_actual_wall_stress_has_the_source_square_root_shape alpha positive,
    ← PlanarWallTraction.inverse_square_root_is_the_integrable_real_power x hx.le]
  ring

theorem an_integrable_leading_edge_stress_need_not_be_bounded :
    RetainedProfileControl 2 ∧
      ¬ ∃ bound : Real, ∀ x, 0 < x → x ≤ 9 → (wall 2).traction x ≤ bound := by
  refine ⟨the_profile_control_retains_actual_kinematics_and_force 2 (by norm_num), ?_⟩
  rintro ⟨bound, bounded⟩
  have divergent := (finite_wall_force_coexists_with_a_leading_edge_stress_singularity 2 (by norm_num)).2
  have above : ∀ᶠ x in nhdsWithin (0 : Real) (Set.Ioi 0), bound + 1 ≤ (wall 2).traction x :=
    divergent.eventually (eventually_ge_atTop (bound + 1))
  have short : ∀ᶠ x : Real in nhdsWithin 0 (Set.Ioi 0), x < 9 :=
    (eventually_lt_nhds (by norm_num : (0 : Real) < 9)).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ x in nhdsWithin (0 : Real) (Set.Ioi 0), (wall 2).traction x ≤ bound := by
    filter_upwards [self_mem_nhdsWithin, short] with x hx hshort
    exact bounded x hx hshort.le
  obtain ⟨x, large, small⟩ := (above.and below).exists
  linarith

end

end FlatPlateProfileControls

namespace FlatPlateProfileControls

open Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

def profileGeometry (alpha : Real) : FlatPlateSimilarityGeometry.Data where
  density := 1
  viscosity := 1
  speed := 1
  profile := profile alpha

theorem the_control_geometry_has_positive_physical_parameters (alpha : Real) :
    (profileGeometry alpha).PhysicalParameters := by
  norm_num [profileGeometry, FlatPlateSimilarityGeometry.Data.PhysicalParameters]

theorem the_one_sided_first_derivative_is_the_actual_control_derivative
    (alpha : Real) (positive : 0 < alpha) (eta : Real) (nonnegative : 0 ≤ eta) :
    (profileGeometry alpha).first eta = first alpha eta := by
  rw [actual_first_derivative_formula alpha positive]
  exact (the_profile_has_its_actual_first_derivative alpha positive eta).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici (0 : Real) eta nonnegative)

theorem the_one_sided_second_derivative_is_the_actual_control_derivative
    (alpha : Real) (positive : 0 < alpha) (eta : Real) (nonnegative : 0 ≤ eta) :
    (profileGeometry alpha).second eta = second alpha eta := by
  have actual := (the_profile_has_its_actual_second_derivative alpha positive eta).hasDerivWithinAt.congr
    (fun coordinate member => the_one_sided_first_derivative_is_the_actual_control_derivative
      alpha positive coordinate member)
    (the_one_sided_first_derivative_is_the_actual_control_derivative alpha positive eta nonnegative)
  rw [actual_second_derivative_formula alpha positive]
  exact actual.derivWithin (uniqueDiffOn_Ici (0 : Real) eta nonnegative)

theorem the_one_sided_third_derivative_is_the_actual_control_derivative
    (alpha : Real) (positive : 0 < alpha) (eta : Real) (nonnegative : 0 ≤ eta) :
    (profileGeometry alpha).third eta = third alpha eta := by
  have actual := (the_profile_has_its_actual_third_derivative alpha positive eta).hasDerivWithinAt.congr
    (fun coordinate member => the_one_sided_second_derivative_is_the_actual_control_derivative
      alpha positive coordinate member)
    (the_one_sided_second_derivative_is_the_actual_control_derivative alpha positive eta nonnegative)
  rw [actual_third_derivative_formula alpha positive]
  exact actual.derivWithin (uniqueDiffOn_Ici (0 : Real) eta nonnegative)

theorem the_control_profile_has_actual_one_sided_regularity
    (alpha : Real) (positive : 0 < alpha) : (profileGeometry alpha).ProfileRegular := by
  intro eta nonnegative
  refine ⟨(the_profile_has_its_actual_first_derivative alpha positive eta).differentiableAt.differentiableWithinAt,
    ?_, ?_⟩
  · exact (the_profile_has_its_actual_second_derivative alpha positive eta).differentiableAt.differentiableWithinAt.congr
      (fun coordinate member => the_one_sided_first_derivative_is_the_actual_control_derivative
        alpha positive coordinate member)
      (the_one_sided_first_derivative_is_the_actual_control_derivative alpha positive eta nonnegative)
  · exact (the_profile_has_its_actual_third_derivative alpha positive eta).differentiableAt.differentiableWithinAt.congr
      (fun coordinate member => the_one_sided_second_derivative_is_the_actual_control_derivative
        alpha positive coordinate member)
      (the_one_sided_second_derivative_is_the_actual_control_derivative alpha positive eta nonnegative)

theorem the_control_geometry_retains_the_actual_wall_and_far_field
    (alpha : Real) (positive : 0 < alpha) (x : Real) (downstream : 0 < x) :
    ((profileGeometry alpha).tangential x 0 = 0 ∧ (profileGeometry alpha).normal x 0 = 0) ∧
      Tendsto ((profileGeometry alpha).tangential x) atTop (nhds 1) := by
  have physical := the_control_geometry_has_positive_physical_parameters alpha
  have boundary := the_same_profile_retains_the_original_wall_and_outer_normalization alpha positive
  have firstLimit : Tendsto (profileGeometry alpha).first atTop (nhds 2) := by
    apply boundary.2.2.congr'
    filter_upwards [eventually_ge_atTop (0 : Real)] with eta nonnegative
    exact (the_one_sided_first_derivative_is_the_actual_control_derivative alpha positive eta nonnegative).symm
  refine ⟨((profileGeometry alpha).wall_adherence_is_equivalent_to_the_two_profile_wall_values
    physical x downstream).mpr ⟨boundary.1, ?_⟩,
    ((profileGeometry alpha).outer_velocity_matching_is_equivalent_to_the_original_profile_normalization
      physical x downstream).mpr firstLimit⟩
  rw [the_one_sided_first_derivative_is_the_actual_control_derivative alpha positive 0 le_rfl]
  exact boundary.2.1

def RetainedSimilarityFieldControl (alpha : Real) : Prop :=
  RetainedProfileControl alpha ∧ (profileGeometry alpha).ProfileRegular ∧
    (∀ x, 0 < x ->
      ((profileGeometry alpha).tangential x 0 = 0 ∧ (profileGeometry alpha).normal x 0 = 0) ∧
        Tendsto ((profileGeometry alpha).tangential x) atTop (nhds 1)) ∧
    ∀ x y, 0 < x -> 0 < y ->
      (profileGeometry alpha).fields.RegularAt 0 x y ∧
        (profileGeometry alpha).fields.continuityResidual 0 x y = 0

theorem the_same_control_has_actual_similarity_kinematics
    (alpha : Real) (positive : 0 < alpha) : RetainedSimilarityFieldControl alpha := by
  have physical := the_control_geometry_has_positive_physical_parameters alpha
  have regular := the_control_profile_has_actual_one_sided_regularity alpha positive
  exact ⟨the_profile_control_retains_actual_kinematics_and_force alpha positive, regular,
    the_control_geometry_retains_the_actual_wall_and_far_field alpha positive,
    fun x y downstream above =>
      ⟨(profileGeometry alpha).actual_similarity_fields_have_the_required_interior_regularity
        physical regular x y downstream above,
        (profileGeometry alpha).the_actual_similarity_fields_are_incompressible
          physical regular x y downstream above⟩⟩

theorem actual_similarity_wall_matching_and_continuity_do_not_supply_momentum
    (alpha : Real) (positive : 0 < alpha) :
    RetainedSimilarityFieldControl alpha ∧ ¬(profileGeometry alpha).InteriorMomentumEquation := by
  refine ⟨the_same_control_has_actual_similarity_kinematics alpha positive, ?_⟩
  intro momentum
  have equation := (profileGeometry alpha).the_actual_momentum_equation_gives_the_full_original_profile_equation
    (the_control_geometry_has_positive_physical_parameters alpha)
    (the_control_profile_has_actual_one_sided_regularity alpha positive) momentum 0 le_rfl
  rw [the_one_sided_second_derivative_is_the_actual_control_derivative alpha positive 0 le_rfl,
    the_one_sided_third_derivative_is_the_actual_control_derivative alpha positive 0 le_rfl,
    actual_third_derivative_formula alpha positive] at equation
  simp [profileGeometry, profile] at equation
  nlinarith [sq_pos_of_pos positive]

theorem a_reported_bracket_and_actual_similarity_fields_still_do_not_solve_momentum :
    (RetainedSimilarityFieldControl (2653 / 2000) ∧ reportedBracket (2653 / 2000)) ∧
      ¬(profileGeometry (2653 / 2000)).InteriorMomentumEquation := by
  have control := actual_similarity_wall_matching_and_continuity_do_not_supply_momentum
    (2653 / 2000) (by norm_num)
  exact ⟨⟨control.1, by norm_num [reportedBracket]⟩, control.2⟩

/-- Nonunit density, dynamic viscosity, and outer speed retain their distinct
roles. This is a regular trial profile, not an asserted Blasius solution. -/
def nonunitTrial : FlatPlateSimilarityGeometry.Data :=
  {profileGeometry 2 with density := 3, viscosity := 2, speed := 6}

theorem the_nonunit_trial_retains_the_original_similarity_normalization :
    nonunitTrial.PhysicalParameters ∧ nonunitTrial.ProfileRegular ∧
      nonunitTrial.amplitude = 2 ∧ nonunitTrial.waveNumber = 3 ∧
        nonunitTrial.eta 1 (4 / 3) = 2 := by
  have root4 : Real.sqrt 4 = 2 := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2)]
  have root9 : Real.sqrt 9 = 3 := by
    rw [show (9 : Real) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : Real) ≤ 3)]
  refine ⟨by norm_num [nonunitTrial, FlatPlateSimilarityGeometry.Data.PhysicalParameters],
    the_control_profile_has_actual_one_sided_regularity 2 (by norm_num), ?_⟩
  norm_num [nonunitTrial, FlatPlateSimilarityGeometry.Data.amplitude,
    FlatPlateSimilarityGeometry.Data.waveNumber, FlatPlateSimilarityGeometry.Data.eta,
    FlatPlateSimilarityGeometry.Data.scale]
  norm_num [root4, root9]

theorem the_nonunit_trial_matches_the_actual_wall_and_outer_stream
    (x : Real) (downstream : 0 < x) :
    (nonunitTrial.tangential x 0 = 0 ∧ nonunitTrial.normal x 0 = 0) ∧
      Tendsto (nonunitTrial.tangential x) atTop (nhds 6) := by
  have original := the_control_geometry_retains_the_actual_wall_and_far_field 2 (by norm_num) 1 (by norm_num)
  have normalized := the_control_geometry_has_positive_physical_parameters 2
  have boundary := ((profileGeometry 2).wall_adherence_is_equivalent_to_the_two_profile_wall_values
    normalized 1 (by norm_num)).mp original.1
  have outer := ((profileGeometry 2).outer_velocity_matching_is_equivalent_to_the_original_profile_normalization
    normalized 1 (by norm_num)).mp original.2
  have physical := the_nonunit_trial_retains_the_original_similarity_normalization.1
  exact ⟨(nonunitTrial.wall_adherence_is_equivalent_to_the_two_profile_wall_values
    physical x downstream).mpr boundary,
    (nonunitTrial.outer_velocity_matching_is_equivalent_to_the_original_profile_normalization
      physical x downstream).mpr outer⟩

theorem the_nonunit_trial_has_a_strictly_nonzero_actual_momentum_residual :
    nonunitTrial.fields.RegularAt 0 1 (4 / 3) ∧
      nonunitTrial.fields.continuityResidual 0 1 (4 / 3) = 0 ∧
        nonunitTrial.fields.retainedTangentialResidual 0 1 (4 / 3) < 0 := by
  obtain ⟨physical, regular, _amplitude, _wave, coordinate⟩ :=
    the_nonunit_trial_retains_the_original_similarity_normalization
  refine ⟨nonunitTrial.actual_similarity_fields_have_the_required_interior_regularity
    physical regular 1 (4 / 3) (by norm_num) (by norm_num),
    nonunitTrial.the_actual_similarity_fields_are_incompressible
      physical regular 1 (4 / 3) (by norm_num) (by norm_num), ?_⟩
  rw [nonunitTrial.actual_momentum_residual_is_the_original_profile_equation
    physical regular 1 (4 / 3) (by norm_num) (by norm_num), coordinate]
  change -(3 * 6 ^ 2 / (8 * (1 : Real))) *
    (profile 2 2 * (profileGeometry 2).second 2 + (profileGeometry 2).third 2) < 0
  rw [the_one_sided_second_derivative_is_the_actual_control_derivative 2 (by norm_num) 2 (by norm_num),
    the_one_sided_third_derivative_is_the_actual_control_derivative 2 (by norm_num) 2 (by norm_num),
    actual_second_derivative_formula 2 (by norm_num), actual_third_derivative_formula 2 (by norm_num)]
  norm_num [profile]
  apply sub_pos.mp
  convert (show 0 < 2 * Real.exp (-2) + 4 * Real.exp (-2) ^ 2 by positivity) using 1
  ring

end

end FlatPlateProfileControls

/-!
Original p. 7 invokes invariance of the selected solution as well as the
equations. A local stationary shear tests the difference. It satisfies the
zero-pressure equations and wall adherence, and scaling stays in that family,
but an individual nonzero shear is not self-similar. It deliberately fails
the constant far-field condition and makes no claim about uniqueness of the
full Blasius boundary-value problem.
-/
namespace SimilaritySelectionControl

open BoundaryLayerFieldReduction Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

def shear (rate : Real) : BoundaryLayerFieldReduction.Data where
  density := 3
  viscosity := 2
  tangential := fun _time _x y => rate * y
  normal := fun _time _x _y => 0
  pressure := fun _time _x _y => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => 6

theorem the_linear_shear_has_its_actual_normal_derivative (rate y : Real) :
    deriv (fun height => rate * height) y = rate := by
  simpa using ((hasDerivAt_id y).const_mul rate).deriv

theorem the_shear_fields_have_actual_second_order_regularity
    (rate time x y : Real) : (shear rate).RegularAt time x y := by
  simp only [Data.RegularAt, FieldRegularAt, shear, dx, dy,
    deriv_const, the_linear_shear_has_its_actual_normal_derivative]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> fun_prop

def LocalWallFlowAt (rate : Real) : Prop :=
  (∀ time x y, (shear rate).FullPlanarFlowAt time x y ∧
    (shear rate).retainedTangentialResidual time x y = 0) ∧
  ∀ time x, (shear rate).tangential time x 0 = 0 ∧ (shear rate).normal time x 0 = 0

theorem every_shear_solves_the_actual_local_equations_and_wall_condition
    (rate : Real) : LocalWallFlowAt rate := by
  constructor
  · intro time x y
    have regular := the_shear_fields_have_actual_second_order_regularity rate time x y
    refine ⟨⟨by norm_num [shear], by norm_num [shear], regular, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [Data.fullTangentialResidual, Data.fullNormalResidual, Data.normalMechanicalResidual,
        Data.tangentialAcceleration, Data.normalAcceleration, Data.continuityResidual,
        Data.retainedTangentialResidual, shear, dt, dxx, dyy, dx, dy,
        the_linear_shear_has_its_actual_normal_derivative]
  · intro time x
    simp [shear]

def ScalingClosedLocalWallFamilyAt : Prop :=
  ∀ dilation rate, 0 < dilation ->
    (LocalWallFlowAt rate -> LocalWallFlowAt (dilation * rate)) ∧
    ∀ time x y,
      (shear (dilation * rate)).tangential time x y =
        (shear rate).tangential time (dilation ^ 2 * x) (dilation * y) ∧
      (shear (dilation * rate)).normal time x y =
        dilation * (shear rate).normal time (dilation ^ 2 * x) (dilation * y)

def SelectedFlowSelfSimilarAt (rate : Real) : Prop :=
  ∀ dilation x y, 0 < dilation -> 0 < x -> 0 ≤ y ->
    (shear rate).tangential 0 (dilation ^ 2 * x) (dilation * y) =
      (shear rate).tangential 0 x y ∧
    dilation * (shear rate).normal 0 (dilation ^ 2 * x) (dilation * y) =
      (shear rate).normal 0 x y

theorem the_actual_local_wall_family_is_closed_under_source_scaling :
    ScalingClosedLocalWallFamilyAt := by
  intro dilation rate _positive
  refine ⟨fun _ => every_shear_solves_the_actual_local_equations_and_wall_condition _, ?_⟩
  intro time x y
  constructor <;> dsimp [shear] <;> ring

theorem local_equation_covariance_does_not_select_a_self_similar_flow :
    (ScalingClosedLocalWallFamilyAt ∧ LocalWallFlowAt 1 ∧
      (shear 1).tangential 0 1 1 = 1 ∧ (shear 2).tangential 0 1 1 = 2) ∧
      ¬SelectedFlowSelfSimilarAt 1 := by
  refine ⟨⟨the_actual_local_wall_family_is_closed_under_source_scaling,
    every_shear_solves_the_actual_local_equations_and_wall_condition 1,
    by norm_num [shear], by norm_num [shear]⟩, ?_⟩
  intro selected
  have impossible := (selected 2 1 1 (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [shear] at impossible

theorem the_local_shear_control_does_not_match_a_constant_outer_stream :
    LocalWallFlowAt 1 ∧ ¬Tendsto ((shear 1).tangential 0 1) atTop (nhds 6) := by
  refine ⟨every_shear_solves_the_actual_local_equations_and_wall_condition 1, ?_⟩
  intro matching
  have bounded : ∀ᶠ y in atTop, (shear 1).tangential 0 1 y < 7 :=
    matching.eventually (eventually_lt_nhds (by norm_num : (6 : Real) < 7))
  obtain ⟨y, large, small⟩ := ((eventually_ge_atTop (8 : Real)).and bounded).exists
  simp only [shear, one_mul] at small
  linarith

end

end SimilaritySelectionControl

end PhysicsLogic.Papers.Blasius1908
