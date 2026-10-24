import PhysicsLogic.Framework.CollisionlessKineticPoisson
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
Independent collisionless-plasma reuse. An actual Gaussian Fourier mode
phase-mixes, while its velocity-resolved modulus is preserved and evolution
is reversible. Two identical, oppositely charged populations embed the
mode in a positive, self-consistent nonlinear Vlasov-Poisson solution.

Landau 1946, pp. 25-29, distinguishes the collective response from the
velocity-resolved disturbance. Bernstein-Greene-Kruskal 1957, equations
(1)-(4), retains dynamical species and independent Poisson closure. This
neutral free-streaming example is neither Landau's fixed-ion damping
solution nor a BGK trapped-particle wave, and proves no collisional
relaxation or entropy production.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.PlasmaPhysics

open PhysicsLogic.Framework.ElectrostaticKinetic MeasureTheory Filter
open scoped BigOperators Topology

def velocityProfile (velocity : Real) : Real := Real.exp (-Real.pi * velocity ^ 2)

theorem velocity_profile_positive (velocity : Real) : 0 < velocityProfile velocity :=
  Real.exp_pos _

theorem velocity_profile_integrable : Integrable velocityProfile :=
  integrable_exp_neg_mul_sq Real.pi_pos

theorem velocity_profile_integral : (∫ velocity : Real, velocityProfile velocity) = 1 := by
  change (∫ velocity : Real, Real.exp (-Real.pi * velocity ^ 2)) = 1
  rw [integral_gaussian]
  simp [Real.pi_ne_zero]

def mode (time velocity : Real) : Complex :=
  freeStreamingAmplitude (2 * Real.pi) (fun v => (velocityProfile v : Complex)) time velocity

theorem mode_has_derivative (time velocity : Real) :
    HasDerivAt (fun t => mode t velocity)
      (-Complex.I * (((2 * Real.pi) * velocity : Real) : Complex) * mode time velocity) time :=
  free_streaming_amplitude_has_derivative _ _ _ _

theorem mode_modulus (time velocity : Real) : ‖mode time velocity‖ = velocityProfile velocity := by
  rw [mode, free_streaming_preserves_velocity_modulus]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (velocity_profile_positive velocity)]

theorem mode_integrable (time : Real) : Integrable (mode time) := by
  apply velocity_profile_integrable.mono'
  · have continuous : Continuous (mode time) := by
      unfold mode freeStreamingAmplitude fourierPhase velocityProfile
      fun_prop
    exact continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun velocity => le_of_eq (mode_modulus time velocity)

theorem mode_velocity_integral (time : Real) :
    (∫ velocity : Real, mode time velocity) = (Real.exp (-Real.pi * time ^ 2) : Complex) := by
  have integrand (velocity : Real) : mode time velocity =
      Complex.exp (Complex.I * (-2 * (Real.pi : Complex) * (time : Complex)) * (velocity : Complex)) *
        Complex.exp (-(Real.pi : Complex) * (velocity : Complex) ^ 2) := by
    unfold mode freeStreamingAmplitude fourierPhase velocityProfile
    simp only [Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  simp_rw [integrand]
  rw [fourierIntegral_gaussian (by simpa using Real.pi_pos : 0 < (Real.pi : Complex).re)]
  rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul,
    Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring

theorem gaussian_moment_decay :
    Tendsto (fun time : Real => Real.exp (-Real.pi * time ^ 2)) atTop (nhds 0) := by
  have squareGrowth : Tendsto (fun time : Real => Real.pi * time ^ 2) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos Real.pi_pos).2 (tendsto_pow_atTop two_ne_zero)
  simpa only [neg_mul, Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp squareGrowth

theorem velocity_moment_decays :
    Tendsto (fun time => ∫ velocity : Real, mode time velocity) atTop (nhds 0) := by
  simp_rw [mode_velocity_integral]
  exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.comp gaussian_moment_decay

theorem every_velocity_mode_retains_nonzero_amplitude (velocity : Real) :
    ¬Tendsto (fun time => mode time velocity) atTop (nhds 0) := by
  intro decay
  have normDecay : Tendsto (fun time => ‖mode time velocity‖) atTop (nhds (0 : Real)) := by
    simpa only [norm_zero] using decay.norm
  simp_rw [mode_modulus] at normDecay
  have zero : velocityProfile velocity = 0 := tendsto_nhds_unique tendsto_const_nhds normDecay
  exact (ne_of_gt (velocity_profile_positive velocity)) zero

theorem reversing_streaming_recovers_the_initial_mode (time : Real) :
    freeStreamingAmplitude (2 * Real.pi) (mode time) (-time) =
      (fun velocity => (velocityProfile velocity : Complex)) :=
  free_streaming_is_reversible _ _ _

def phaseSpaceDensity (time position velocity : Real) : Real :=
  velocityProfile velocity * (1 + (1 / 2 : Real) *
    Real.cos (2 * Real.pi * (position - velocity * time)))

theorem spatial_mode_is_streamed_phase (time position velocity : Real) :
    fourierPhase (2 * Real.pi) position * mode time velocity =
      fourierPhase (2 * Real.pi) (position - velocity * time) * (velocityProfile velocity : Complex) := by
  unfold mode freeStreamingAmplitude
  rw [← mul_assoc]
  congr 1
  simp only [fourierPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem density_is_actual_fourier_perturbation (time position velocity : Real) :
    phaseSpaceDensity time position velocity = velocityProfile velocity +
      (1 / 2 : Real) * (fourierPhase (2 * Real.pi) position * mode time velocity).re := by
  rw [spatial_mode_is_streamed_phase]
  simp [phaseSpaceDensity, fourierPhase, Complex.exp_re]
  ring

theorem density_positive (time position velocity : Real) :
    0 < phaseSpaceDensity time position velocity := by
  apply mul_pos (velocity_profile_positive velocity)
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * (position - velocity * time))]

theorem density_integrable (time position : Real) : Integrable (phaseSpaceDensity time position) := by
  have reIntegrable := ((mode_integrable time).const_mul (fourierPhase (2 * Real.pi) position)).re
  have integrable := velocity_profile_integrable.add (reIntegrable.const_mul (1 / 2 : Real))
  exact integrable.congr (Eventually.of_forall fun velocity =>
    (density_is_actual_fourier_perturbation time position velocity).symm)

theorem density_velocity_integral (time position : Real) :
    (∫ velocity : Real, phaseSpaceDensity time position velocity) =
      1 + (1 / 2 : Real) * Real.exp (-Real.pi * time ^ 2) * Real.cos (2 * Real.pi * position) := by
  have complexIntegrable := (mode_integrable time).const_mul (fourierPhase (2 * Real.pi) position)
  have realIntegrable : Integrable (fun velocity =>
      (fourierPhase (2 * Real.pi) position * mode time velocity).re) :=
    Complex.reCLM.integrable_comp complexIntegrable
  have realIntegral : (∫ velocity : Real,
      (fourierPhase (2 * Real.pi) position * mode time velocity).re) =
      (∫ velocity : Real, fourierPhase (2 * Real.pi) position * mode time velocity).re :=
    Complex.reCLM.integral_comp_comm complexIntegrable
  simp_rw [density_is_actual_fourier_perturbation]
  rw [integral_add velocity_profile_integrable (realIntegrable.const_mul (1 / 2 : Real)),
    velocity_profile_integral, integral_const_mul, realIntegral,
    integral_const_mul, mode_velocity_integral]
  have phaseReal : (fourierPhase (2 * Real.pi) position).re =
      Real.cos (2 * Real.pi * position) := by
    simp [fourierPhase, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, phaseReal]
  ring

theorem initial_number_density_is_not_equilibrium :
    (∫ velocity : Real, phaseSpaceDensity 0 0 velocity) = 3 / 2 := by
  norm_num [density_velocity_integral]

theorem local_number_density_tends_to_equilibrium (position : Real) :
    Tendsto (fun time => ∫ velocity : Real, phaseSpaceDensity time position velocity)
      atTop (nhds 1) := by
  simp_rw [density_velocity_integral]
  convert tendsto_const_nhds.add
    ((gaussian_moment_decay.const_mul (1 / 2 : Real)).mul_const
      (Real.cos (2 * Real.pi * position))) using 1
  simp

theorem density_has_time_derivative (time position velocity : Real) :
    HasDerivAt (fun t => phaseSpaceDensity t position velocity)
      (velocityProfile velocity * ((1 / 2 : Real) *
        (-Real.sin (2 * Real.pi * (position - velocity * time)) * (-(2 * Real.pi) * velocity)))) time := by
  have angle := ((hasDerivAt_const time position).sub
    ((hasDerivAt_id time).const_mul velocity)).const_mul (2 * Real.pi)
  convert ((angle.cos.const_mul (1 / 2 : Real)).const_add 1).const_mul
    (velocityProfile velocity) using 1
  simp

theorem density_has_position_derivative (time position velocity : Real) :
    HasDerivAt (fun x => phaseSpaceDensity time x velocity)
      (velocityProfile velocity * ((1 / 2 : Real) *
        (-Real.sin (2 * Real.pi * (position - velocity * time)) * (2 * Real.pi)))) position := by
  have angle := ((hasDerivAt_id position).sub_const (velocity * time)).const_mul (2 * Real.pi)
  convert ((angle.cos.const_mul (1 / 2 : Real)).const_add 1).const_mul
    (velocityProfile velocity) using 1
  simp

theorem density_solves_actual_vlasov (charge time position velocity : Real) :
    CollisionlessAt ⟨charge, 1⟩ phaseSpaceDensity (fun _ _ => 0) time position velocity := by
  refine ⟨by norm_num [Species.Physical], ?_, ?_⟩
  · refine ⟨(density_has_time_derivative time position velocity).differentiableAt,
      (density_has_position_derivative time position velocity).differentiableAt,
      ?_, differentiableAt_const _⟩
    unfold phaseSpaceDensity velocityProfile
    fun_prop
  · unfold PhysicsLogic.Framework.ElectrostaticKinetic.residual
    rw [(density_has_time_derivative time position velocity).deriv,
      (density_has_position_derivative time position velocity).deriv]
    simp only [deriv_const, mul_zero, zero_mul, sub_zero]
    ring

def neutralPair : FinitePlasma (Fin 2) where
  particle := fun species => ⟨if species = 0 then -1 else 1, 1⟩
  density := fun _ => phaseSpaceDensity
  potential := fun _ _ => 0
  fixedChargeDensity := fun _ => 0

theorem neutral_pair_charge_density (time position : Real) :
    neutralPair.chargeDensity time position = 0 := by
  simp [FinitePlasma.chargeDensity, neutralPair, Fin.sum_univ_succ]

theorem neutral_pair_is_nonvacuous_vlasov_poisson (time position : Real) :
    neutralPair.NonvacuousVlasovPoissonAt time position := by
  refine ⟨⟨0, 0, density_positive time position 0⟩, ?_, ?_⟩
  · intro species
    exact ⟨density_integrable time position, fun velocity => (density_positive time position velocity).le,
      fun velocity => density_solves_actual_vlasov _ time position velocity⟩
  · refine ⟨differentiableAt_const _, ?_, ?_⟩
    · change DifferentiableAt Real (deriv (fun _ : Real => (0 : Real))) position
      simp
    · rw [neutral_pair_charge_density]
      simp [neutralPair]

theorem neutral_pair_retains_actual_poisson_equation (time position : Real) :
    deriv (deriv (neutralPair.potential time)) position =
      -4 * Real.pi * (neutralPair.fixedChargeDensity position +
        ∑ species, (neutralPair.particle species).charge *
          ∫ velocity : Real, neutralPair.density species time position velocity) :=
  neutralPair.nonvacuous_vlasov_poisson_retains_actual_charge_density time position
    (neutral_pair_is_nonvacuous_vlasov_poisson time position)

/-- Removing the dynamical positive population does not produce a solution
of Landau's fixed-ion Poisson equation with this same zero potential. -/
def fixedIonProbe : FourierKineticMode where
  particle := ⟨-1, 1⟩
  waveNumber := 2 * Real.pi
  equilibrium := velocityProfile
  distribution := mode
  potential := fun _ => 0

theorem fixed_ion_probe_solves_linear_kinetics (time velocity : Real) :
    fixedIonProbe.KineticAt time velocity := by
  refine ⟨by norm_num [fixedIonProbe, Species.Physical],
    by simp [fixedIonProbe, Real.pi_ne_zero], ?_, ?_, ?_⟩
  · unfold fixedIonProbe velocityProfile
    fun_prop
  · exact (mode_has_derivative time velocity).differentiableAt
  · unfold FourierKineticMode.residual fixedIonProbe
    change deriv (fun t => mode t velocity) time +
      Complex.I * (((2 * Real.pi) * velocity : Real) : Complex) * mode time velocity - _ = 0
    rw [(mode_has_derivative time velocity).deriv]
    simp [mode]

theorem fixed_ion_probe_has_actual_linearized_equation (time position velocity : Real) :
    complexLinearizedResidual fixedIonProbe.particle fixedIonProbe.equilibrium
      (fourierDistribution fixedIonProbe.waveNumber fixedIonProbe.distribution)
      (fourierPotential fixedIonProbe.waveNumber fixedIonProbe.potential)
      time position velocity = 0 := by
  have kinetic := fixed_ion_probe_solves_linear_kinetics time velocity
  exact (fixedIonProbe.kinetic_mode_iff_actual_linearized_equation time position velocity
    kinetic.2.2.2.1).2 kinetic.2.2.2.2

theorem fixed_ion_probe_fails_poisson (time : Real) : ¬fixedIonProbe.PoissonAt time := by
  intro poisson
  have equation := poisson.2
  simp [fixedIonProbe, mode_velocity_integral, Real.pi_ne_zero] at equation

theorem self_consistent_phase_mixing_is_not_microscopic_decay :
    (∀ time position, neutralPair.NonvacuousVlasovPoissonAt time position) /\
    (∫ velocity : Real, phaseSpaceDensity 0 0 velocity) = 3 / 2 /\
    (∀ position, Tendsto (fun time => ∫ velocity : Real, phaseSpaceDensity time position velocity)
      atTop (nhds 1)) /\
    (∀ velocity, ¬Tendsto (fun time => mode time velocity) atTop (nhds 0)) /\
    (∀ time, freeStreamingAmplitude (2 * Real.pi) (mode time) (-time) =
      (fun velocity => (velocityProfile velocity : Complex))) :=
  ⟨neutral_pair_is_nonvacuous_vlasov_poisson, initial_number_density_is_not_equilibrium,
    local_number_density_tends_to_equilibrium,
    every_velocity_mode_retains_nonzero_amplitude, reversing_streaming_recovers_the_initial_mode⟩

end PhysicsLogicConsumer.PlasmaPhysics

/-!
An ideal imposed velocity reversal of the independent neutral pair. Positive
elapsed time after the reversal follows the same collisionless equations and
refocuses the original number-density modulation. Small density contrast does
not mean erasure of the velocity phases. The reversal itself is an external
operation; no claim of autonomous recurrence, collisional relaxation, entropy
production, Landau's fixed-ion field damping, or the nonlinear plasma-echo
experiment is made. Position is measured in periods and time/velocity in the
Gaussian profile's units, as in the underlying consumer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.PhaseMixingRecovery

open PhysicsLogicConsumer.PlasmaPhysics
open PhysicsLogic.Framework.ElectrostaticKinetic MeasureTheory Filter
open scoped BigOperators Topology

def afterVelocityReversal (turn elapsed position velocity : Real) : Real :=
  phaseSpaceDensity turn (position - velocity * elapsed) (-velocity)

def reversedPair (turn : Real) : FinitePlasma (Fin 2) where
  particle := neutralPair.particle
  density := fun _ => afterVelocityReversal turn
  potential := fun _ _ => 0
  fixedChargeDensity := fun _ => 0

theorem the_operation_reverses_velocity_at_the_switch (turn position velocity : Real) :
    afterVelocityReversal turn 0 position velocity = phaseSpaceDensity turn position (-velocity) := by
  simp [afterVelocityReversal]

theorem the_reversed_density_retraces_the_original_family (turn elapsed position velocity : Real) :
    afterVelocityReversal turn elapsed position velocity =
      phaseSpaceDensity (elapsed - turn) position velocity := by
  unfold afterVelocityReversal phaseSpaceDensity velocityProfile
  have argument : position - velocity * elapsed - -velocity * turn =
      position - velocity * (elapsed - turn) := by ring
  simp only [neg_sq, argument]

theorem the_library_refocuses_the_velocity_mode (turn velocity : Real) :
    freeStreamingAmplitude (2 * Real.pi) (fun v => mode turn (-v)) turn velocity =
      (velocityProfile velocity : Complex) := by
  unfold PhysicsLogicConsumer.PlasmaPhysics.mode
  rw [velocity_reversal_and_forward_streaming_recover_reflected_initial]
  simp [velocityProfile]

theorem the_reversed_density_is_positive (turn elapsed position velocity : Real) :
    0 < afterVelocityReversal turn elapsed position velocity := by
  rw [the_reversed_density_retraces_the_original_family]
  exact density_positive _ _ _

theorem the_reversed_density_is_integrable (turn elapsed position : Real) :
    Integrable (afterVelocityReversal turn elapsed position) := by
  rw [show afterVelocityReversal turn elapsed position =
    fun velocity => phaseSpaceDensity (elapsed - turn) position velocity from
      funext (the_reversed_density_retraces_the_original_family turn elapsed position)]
  exact density_integrable _ _

theorem the_reversed_density_obeys_the_actual_kinetic_equation
    (charge turn elapsed position velocity : Real) :
    CollisionlessAt ⟨charge, 1⟩ (afterVelocityReversal turn) (fun _ _ => 0)
      elapsed position velocity := by
  have ht := (density_has_time_derivative (elapsed - turn) position velocity).comp elapsed
    ((hasDerivAt_id elapsed).sub_const turn)
  simp only [Function.comp_def, id_eq, mul_one] at ht
  have hx := density_has_position_derivative (elapsed - turn) position velocity
  have shifted : afterVelocityReversal turn =
      fun s x v => phaseSpaceDensity (s - turn) x v := by
    funext s x v
    exact the_reversed_density_retraces_the_original_family turn s x v
  rw [shifted]
  refine ⟨by norm_num [Species.Physical], ?_, ?_⟩
  · unfold RegularAt
    refine ⟨ht.differentiableAt, hx.differentiableAt, ?_, differentiableAt_const _⟩
    unfold phaseSpaceDensity velocityProfile
    fun_prop
  · unfold PhysicsLogic.Framework.ElectrostaticKinetic.residual
    rw [ht.deriv, hx.deriv]
    simp only [deriv_const, mul_zero, zero_mul, sub_zero]
    ring

theorem the_reversed_pair_has_zero_actual_charge (turn elapsed position : Real) :
    (reversedPair turn).chargeDensity elapsed position = 0 := by
  simp [FinitePlasma.chargeDensity, reversedPair, neutralPair, Fin.sum_univ_succ]

theorem the_reversed_pair_is_a_self_consistent_collisionless_solution
    (turn elapsed position : Real) :
    (reversedPair turn).NonvacuousVlasovPoissonAt elapsed position := by
  refine ⟨⟨0, 0, the_reversed_density_is_positive _ _ _ _⟩, ?_, ?_⟩
  · intro species
    exact ⟨the_reversed_density_is_integrable _ _ _,
      fun velocity => (the_reversed_density_is_positive _ _ _ _).le,
      fun velocity => the_reversed_density_obeys_the_actual_kinetic_equation _ _ _ _ _⟩
  · refine ⟨differentiableAt_const _, ?_, ?_⟩
    · change DifferentiableAt Real (deriv (fun _ : Real => (0 : Real))) position
      simp
    · rw [the_reversed_pair_has_zero_actual_charge]
      simp [reversedPair]

theorem the_reversed_readout_is_the_actual_velocity_integral (turn elapsed position : Real) :
    (∫ velocity : Real, afterVelocityReversal turn elapsed position velocity) =
      1 + (1 / 2 : Real) * Real.exp (-Real.pi * (elapsed - turn) ^ 2) *
        Real.cos (2 * Real.pi * position) := by
  simp_rw [the_reversed_density_retraces_the_original_family]
  exact density_velocity_integral _ _

theorem reversing_velocity_initially_preserves_the_number_density (turn position : Real) :
    (∫ velocity : Real, afterVelocityReversal turn 0 position velocity) =
      ∫ velocity : Real, phaseSpaceDensity turn position velocity := by
  rw [the_reversed_readout_is_the_actual_velocity_integral, density_velocity_integral]
  simp

theorem forward_evolution_recovers_the_complete_initial_density (turn position velocity : Real) :
    afterVelocityReversal turn turn position velocity = phaseSpaceDensity 0 position velocity := by
  rw [the_reversed_density_retraces_the_original_family, sub_self]

theorem the_recovered_density_contrast_is_one_half (turn : Real) :
    |(∫ velocity : Real, afterVelocityReversal turn turn 0 velocity) - 1| = 1 / 2 := by
  norm_num [the_reversed_readout_is_the_actual_velocity_integral]

theorem number_density_contrast_has_a_uniform_gaussian_bound (time position : Real) :
    |(∫ velocity : Real, phaseSpaceDensity time position velocity) - 1| ≤
      Real.exp (-Real.pi * time ^ 2) := by
  rw [density_velocity_integral, add_sub_cancel_left, abs_mul, abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  norm_num only [abs_of_nonneg (by norm_num : (0 : Real) ≤ 1 / 2)]
  have cosine := Real.abs_cos_le_one (2 * Real.pi * position)
  have scaled := mul_le_mul_of_nonneg_left cosine
    (show 0 ≤ (1 / 2 : Real) * Real.exp (-Real.pi * time ^ 2) by positivity)
  nlinarith [Real.exp_pos (-Real.pi * time ^ 2)]

theorem arbitrarily_small_density_contrast_allows_later_exact_recovery
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ turn : Real, 0 < turn ∧
      (∀ elapsed position, (reversedPair turn).NonvacuousVlasovPoissonAt elapsed position) ∧
      (∀ position, |(∫ velocity : Real, afterVelocityReversal turn 0 position velocity) - 1| < epsilon) ∧
      (∀ position velocity, afterVelocityReversal turn turn position velocity =
        phaseSpaceDensity 0 position velocity) ∧
      |(∫ velocity : Real, afterVelocityReversal turn turn 0 velocity) - 1| = 1 / 2 := by
  obtain ⟨turn, small, future⟩ :=
    ((gaussian_moment_decay.eventually (gt_mem_nhds positive)).and (eventually_gt_atTop 0)).exists
  refine ⟨turn, future, the_reversed_pair_is_a_self_consistent_collisionless_solution turn, ?_,
    forward_evolution_recovers_the_complete_initial_density turn,
    the_recovered_density_contrast_is_one_half turn⟩
  intro position
  rw [reversing_velocity_initially_preserves_the_number_density]
  exact (number_density_contrast_has_a_uniform_gaussian_bound turn position).trans_lt small

end PhysicsLogicConsumer.PhaseMixingRecovery
