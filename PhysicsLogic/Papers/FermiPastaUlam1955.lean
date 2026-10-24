import PhysicsLogic.Framework.ValidatedNumericalNearReturn
import PhysicsLogic.Framework.ValidatedNumericalPrediction
import PhysicsLogic.Paradigm.ComputationalEvidence
import PhysicsLogic.Paradigm.Dynamics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Fermi, Pasta, and Ulam 1955

This module parses the original Los Alamos report *Studies of Non Linear
Problems*. It represents the finite weakly nonlinear chain, the numerical
protocol, validation checks, modal-energy observations, near return, failure
of observed equipartition, and the paper's quasi-state conjecture.

The finite-difference integration and Fourier analysis remain explicit
proposition-valued calculation hypotheses. The reported return is formalized
as first-mode energy returning within one percent, not as componentwise
one-percent return of the whole modal profile or exact recurrence of the full
state. Finite numerical evidence is not promoted to asymptotic
nonergodicity, a universal failure of thermalization, or an exact theorem
about the continuous equations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FermiPastaUlam1955

open PhysicsLogic.Paradigm.EntropyAndIrreversibility
open PhysicsLogic.Paradigm.ComputationalEvidence
open PhysicsLogic.Framework

universe u

inductive ForceKind where
  | quadratic
  | cubic
  | brokenLinear
deriving DecidableEq, Repr

structure FPUTypes where
  System : Type u
  State : Type u
  Time : Type u
  Mode : Type u
  Run : Type u

inductive FPUValidatedNumericalTheory where
  | weaklyNonlinearChainExperiment

inductive FPUValidatedNumericalWorld where
  | selectedFiniteNonlinearChain

/-- The report-specific validated near-return derivation. -/
inductive FPUValidatedNearReturnDerivation where
  | finiteDifferenceModalEnergyValidationAndOnePercentReturn

/-- The report-specific join from checked numerical prediction to modal return. -/
inductive FPUPredictionNearReturnHandoffDerivation where
  | fixedEndpointQuadraticChainApproximateModalEnergyAndFiniteReturn

/-! ## Literal Fourier formulas and physical coordinate calibration -/

namespace SineCoordinateConvention

open Finset
noncomputable section

/-- The literal finite sum printed as equation (4); no inverse is assumed. -/
def rawSineProjection (span : Nat) (profile : Nat → Real) (mode : Nat) : Real :=
  ∑ site ∈ range span, profile (site + 1) *
    Real.sin (((site + 1 : Nat) : Real) * (mode : Real) * Real.pi / (span : Real))

def terminalProfile (span site : Nat) : Real := if site = span then 1 else 0

def InvertsAllListedCoordinatesAt (span : Nat) : Prop :=
  ∀ first second : Nat → Real,
    (∀ mode, 1 ≤ mode → mode ≤ span → rawSineProjection span first mode = rawSineProjection span second mode) →
      ∀ site, 1 ≤ site → site ≤ span → first site = second site

theorem the_terminal_site_is_invisible_to_every_printed_mode
    (span mode : Nat) (positive : 0 < span) : rawSineProjection span (terminalProfile span) mode = 0 := by
  have nonzero : (span : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  apply sum_eq_zero
  intro site _
  by_cases terminal : site + 1 = span
  · rw [terminal]
    simp only [terminalProfile, ite_true]
    have angle : (span : Real) * mode * Real.pi / span = (mode : Real) * Real.pi := by field_simp
    rw [angle, Real.sin_nat_mul_pi, mul_zero]
  · simp [terminalProfile, terminal]

theorem the_terminal_printed_mode_vanishes_for_every_profile
    (span : Nat) (positive : 0 < span) (profile : Nat → Real) : rawSineProjection span profile span = 0 := by
  have nonzero : (span : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  apply sum_eq_zero
  intro site _
  have angle : ((site + 1 : Nat) : Real) * span * Real.pi / span = ((site + 1 : Nat) : Real) * Real.pi := by field_simp
  rw [angle, Real.sin_nat_mul_pi, mul_zero]

theorem the_literal_transform_does_not_invert_all_listed_coordinates
    (span : Nat) (positive : 0 < span) : ¬InvertsAllListedCoordinatesAt span := by
  intro inverse
  have same := inverse (fun _ => 0) (terminalProfile span) (by
    intro mode _ _
    rw [the_terminal_site_is_invisible_to_every_printed_mode span mode positive]
    simp [rawSineProjection]) span positive (le_refl span)
  norm_num [terminalProfile] at same

def sineProfile (span mode site : Nat) : Real :=
  Real.sin ((site : Real) * (mode : Real) * Real.pi / (span : Real))

theorem the_fundamental_profile_distinguishes_two_endpoint_conventions
    (span : Nat) (nontrivial : 1 < span) :
    sineProfile span 1 0 = 0 ∧ sineProfile span 1 span = 0 ∧ sineProfile span 1 (span + 1) < 0 := by
  have spanGt : (1 : Real) < span := by exact_mod_cast nontrivial
  have positive : (0 : Real) < span := by linarith
  have nonzero : (span : Real) ≠ 0 := ne_of_gt positive
  have small : Real.pi / span < Real.pi := (div_lt_iff₀ positive).mpr (by nlinarith [Real.pi_pos])
  have sinePositive := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos positive) small
  have lastAngle : (span : Real) * 1 * Real.pi / span = Real.pi := by field_simp
  have nextAngle : ((span + 1 : Nat) : Real) * 1 * Real.pi / span = Real.pi + Real.pi / span := by
    push_cast
    field_simp
  refine ⟨by simp [sineProfile], ?_, ?_⟩
  · rw [sineProfile, Nat.cast_one, lastAngle, Real.sin_pi]
  · rw [sineProfile, Nat.cast_one, nextAngle, Real.sin_add]
    simpa using (neg_neg_of_pos sinePositive)

/-- A diagnostic fixed-end convention: endpoint span B, moving sites 1..B-1.
This is not an identification of the report's various meanings of N. -/
structure FixedEndPhase where
  span : Nat
  displacement : Nat → Real
  velocity : Nat → Real

namespace FixedEndPhase

def FixedEndpointsAt (phase : FixedEndPhase) : Prop :=
  1 < phase.span ∧ phase.displacement 0 = 0 ∧ phase.displacement phase.span = 0 ∧
    phase.velocity 0 = 0 ∧ phase.velocity phase.span = 0

def particleKineticEnergy (phase : FixedEndPhase) : Real :=
  ∑ site ∈ range (phase.span - 1), phase.velocity (site + 1) ^ 2 / 2

def bondPotentialEnergy (phase : FixedEndPhase) : Real :=
  ∑ bond ∈ range phase.span, (phase.displacement (bond + 1) - phase.displacement bond) ^ 2 / 2

def linearHamiltonian (phase : FixedEndPhase) : Real := phase.particleKineticEnergy + phase.bondPotentialEnergy

def printedParticleEnergy (phase : FixedEndPhase) (site : Nat) : Real :=
  phase.velocity site ^ 2 / 2 +
    ((phase.displacement (site + 1) - phase.displacement site) ^ 2 +
      (phase.displacement site - phase.displacement (site - 1)) ^ 2) / 2

def rawModalEnergy (phase : FixedEndPhase) (mode : Nat) : Real :=
  (rawSineProjection phase.span phase.velocity mode) ^ 2 / 2 +
    2 * (rawSineProjection phase.span phase.displacement mode) ^ 2 *
      Real.sin (Real.pi * mode / (2 * phase.span)) ^ 2

def rawModalTotal (phase : FixedEndPhase) : Real :=
  ∑ mode ∈ range (phase.span - 1), phase.rawModalEnergy (mode + 1)

def printedParticleTotal (phase : FixedEndPhase) : Real :=
  ∑ site ∈ range (phase.span - 1), phase.printedParticleEnergy (site + 1)

/-- Explicit mathematical calculation inputs; no global Parseval axiom. -/
def KineticParsevalCalculationAt (phase : FixedEndPhase) : Prop :=
  (∑ mode ∈ range (phase.span - 1), rawSineProjection phase.span phase.velocity (mode + 1) ^ 2) =
    (phase.span : Real) / 2 * ∑ site ∈ range (phase.span - 1), phase.velocity (site + 1) ^ 2

def SpringParsevalCalculationAt (phase : FixedEndPhase) : Prop :=
  (∑ mode ∈ range (phase.span - 1),
    4 * rawSineProjection phase.span phase.displacement (mode + 1) ^ 2 *
      Real.sin (Real.pi * (mode + 1 : Nat) / (2 * phase.span)) ^ 2) =
    (phase.span : Real) / 2 * ∑ bond ∈ range phase.span,
      (phase.displacement (bond + 1) - phase.displacement bond) ^ 2

theorem the_two_parseval_calculations_fix_the_physical_energy_conversion
    (phase : FixedEndPhase) (fixed : phase.FixedEndpointsAt)
    (kinetic : phase.KineticParsevalCalculationAt) (spring : phase.SpringParsevalCalculationAt) :
    phase.FixedEndpointsAt ∧ phase.linearHamiltonian = (2 / (phase.span : Real)) * phase.rawModalTotal := by
  refine ⟨fixed, ?_⟩
  have positive : 0 < phase.span := by have := fixed.1; omega
  have nonzero : (phase.span : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  have split : phase.rawModalTotal =
      (∑ mode ∈ range (phase.span - 1), rawSineProjection phase.span phase.velocity (mode + 1) ^ 2) / 2 +
      (∑ mode ∈ range (phase.span - 1),
        4 * rawSineProjection phase.span phase.displacement (mode + 1) ^ 2 *
          Real.sin (Real.pi * (mode + 1 : Nat) / (2 * phase.span)) ^ 2) / 2 := by
    simp only [rawModalTotal, rawModalEnergy, sum_div, ← sum_add_distrib]
    apply sum_congr rfl
    intro mode _
    ring
  rw [split, kinetic, spring]
  dsimp [linearHamiltonian, particleKineticEnergy, bondPotentialEnergy]
  simp only [← sum_div]
  field_simp

end FixedEndPhase

/-- Unit-mass fixed-end phase samples, not reconstructed nonlinear FPU runs. -/
def centralProfile (site : Nat) : Real := if site = 2 then 1 else 0

def velocityImpulse : FixedEndPhase where
  span := 4
  displacement := fun _ => 0
  velocity := centralProfile

def displacementImpulse : FixedEndPhase where
  span := 4
  displacement := centralProfile
  velocity := fun _ => 0

theorem the_central_profile_has_actual_sine_coefficients (mode : Nat) :
    rawSineProjection 4 centralProfile mode = Real.sin ((mode : Real) * Real.pi / 2) := by
  norm_num [rawSineProjection, centralProfile, sum_range_succ]
  congr 1
  ring

theorem the_two_impulses_have_fixed_endpoints_and_actual_hamiltonians :
    velocityImpulse.FixedEndpointsAt ∧ displacementImpulse.FixedEndpointsAt ∧
      velocityImpulse.linearHamiltonian = 1 / 2 ∧ displacementImpulse.linearHamiltonian = 1 := by
  norm_num [FixedEndPhase.FixedEndpointsAt, FixedEndPhase.linearHamiltonian,
    FixedEndPhase.particleKineticEnergy, FixedEndPhase.bondPotentialEnergy,
    velocityImpulse, displacementImpulse, centralProfile, sum_range_succ]

theorem the_raw_modal_sum_needs_its_four_span_normalization :
    velocityImpulse.rawModalTotal = 1 ∧ velocityImpulse.linearHamiltonian = 1 / 2 ∧
      velocityImpulse.rawModalTotal ≠ velocityImpulse.linearHamiltonian := by
  have third : Real.sin (3 * Real.pi / 2) = -1 := by
    have angle : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [angle, Real.sin_add_pi, Real.sin_pi_div_two]
  have raw : velocityImpulse.rawModalTotal = 1 := by
    simp only [FixedEndPhase.rawModalTotal, FixedEndPhase.rawModalEnergy,
      velocityImpulse, the_central_profile_has_actual_sine_coefficients]
    norm_num [rawSineProjection, sum_range_succ, third]
  have physical := the_two_impulses_have_fixed_endpoints_and_actual_hamiltonians.2.2.1
  exact ⟨raw, physical, by rw [raw, physical]; norm_num⟩

theorem the_printed_particle_sum_is_not_the_fixed_end_hamiltonian :
    displacementImpulse.printedParticleTotal = 2 ∧ displacementImpulse.linearHamiltonian = 1 ∧
      displacementImpulse.printedParticleTotal ≠ displacementImpulse.linearHamiltonian := by
  have printed : displacementImpulse.printedParticleTotal = 2 := by
    norm_num [FixedEndPhase.printedParticleTotal, FixedEndPhase.printedParticleEnergy,
      displacementImpulse, centralProfile, sum_range_succ]
    rfl
  have physical := the_two_impulses_have_fixed_endpoints_and_actual_hamiltonians.2.2.2
  exact ⟨printed, physical, by rw [printed, physical]; norm_num⟩

def combinedImpulse : FixedEndPhase where
  span := 4
  displacement := centralProfile
  velocity := centralProfile

theorem the_combined_impulse_realizes_both_parseval_calculations :
    combinedImpulse.FixedEndpointsAt ∧ combinedImpulse.KineticParsevalCalculationAt ∧
      combinedImpulse.SpringParsevalCalculationAt := by
  have third : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have thirdPotential : Real.sin (3 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.sin_pi_div_two_sub]
  refine ⟨by norm_num [FixedEndPhase.FixedEndpointsAt, combinedImpulse, centralProfile], ?_, ?_⟩
  · simp only [FixedEndPhase.KineticParsevalCalculationAt, combinedImpulse,
      the_central_profile_has_actual_sine_coefficients, Nat.reduceSub]
    simp only [sum_range_succ, sum_range_zero]
    norm_num [centralProfile, third]
    rfl
  · simp only [FixedEndPhase.SpringParsevalCalculationAt, combinedImpulse,
      the_central_profile_has_actual_sine_coefficients]
    norm_num [centralProfile, sum_range_succ, third]
    rw [show Real.pi * 3 / 8 = 3 * Real.pi / 8 by ring, thirdPotential]
    have identity := Real.sin_sq_add_cos_sq (Real.pi / 8)
    rw [Real.sin_pi_div_eight] at identity
    change (4 : Real) * (Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2 +
      4 * Real.cos (Real.pi / 8) ^ 2 = (2 : Real) * 2
    nlinarith [identity]

theorem the_actual_fixed_end_example_uses_the_derived_calibration :
    combinedImpulse.FixedEndpointsAt ∧
      combinedImpulse.linearHamiltonian = (1 / 2 : Real) * combinedImpulse.rawModalTotal := by
  obtain ⟨fixed, kinetic, spring⟩ := the_combined_impulse_realizes_both_parseval_calculations
  have calibrated := combinedImpulse.the_two_parseval_calculations_fix_the_physical_energy_conversion fixed kinetic spring
  norm_num [combinedImpulse] at calibrated ⊢
  exact calibrated

theorem a_common_energy_calibration_does_not_preserve_an_unconverted_absolute_bound :
    velocityImpulse.linearHamiltonian ≤ (3 / 4 : Real) ∧
      ¬velocityImpulse.rawModalTotal ≤ (3 / 4 : Real) := by
  obtain ⟨raw, physical, _⟩ := the_raw_modal_sum_needs_its_four_span_normalization
  rw [raw, physical]
  norm_num

def RelativeEnergyReturnAt (initial final tolerance : Real) : Prop :=
  0 < initial ∧ 0 ≤ tolerance ∧ |final - initial| ≤ tolerance * initial

theorem positive_common_calibration_preserves_relative_energy_return
    (scale initial final tolerance : Real) (positive : 0 < scale) :
    RelativeEnergyReturnAt (scale * initial) (scale * final) tolerance ↔
      RelativeEnergyReturnAt initial final tolerance := by
  simp only [RelativeEnergyReturnAt, ← mul_sub, abs_mul, abs_of_pos positive]
  have sign : 0 < scale * initial ↔ 0 < initial := mul_pos_iff_of_pos_left positive
  rw [sign]
  have comparison : scale * |final - initial| ≤ tolerance * (scale * initial) ↔
      |final - initial| ≤ tolerance * initial := by
    rw [show tolerance * (scale * initial) = scale * (tolerance * initial) by ring]
    constructor
    · intro bound
      by_contra missing
      have product : 0 < scale * (|final - initial| - tolerance * initial) :=
        mul_pos positive (by linarith)
      nlinarith
    · intro bound
      have product : 0 ≤ scale * (tolerance * initial - |final - initial|) :=
        mul_nonneg (le_of_lt positive) (by linarith)
      nlinarith
  rw [comparison]

end
end SineCoordinateConvention

/-! ## Force-derived energy and numerical readout control

LA-1940, original pp. 4-6 and 9: reconstruct the unit-mass Hamiltonian from
the same quadratic, cubic, or continuous broken-linear bond force. The
typescript labels its energy displays (5a) and (5b); the collected-papers
reprint repeats (5a). Neither edition specifies the complete numerical
energy-evaluation algorithm or a precise total-energy drift tolerance.

Coordinate identification and component evaluation bounds are explicit
representation inputs. They control the Hamiltonian of recorded phase
samples, not distance to an exact trajectory. The constructed controls below
are not reconstructions of the historical nonlinear runs.
-/

namespace HamiltonianEnergy

open PhysicsLogic.Papers.FermiPastaUlam1955
open SineCoordinateConvention Finset Filter
open scoped Topology

noncomputable section

/-- Continuous piecewise-quadratic primitive, including the threshold itself. -/
def hingePotential (value : Real) : Real := if value ≤ 0 then 0 else value ^ 2 / 2

theorem the_squared_hinge_has_its_actual_derivative (value : Real) :
    HasDerivAt hingePotential (max 0 value) value := by
  rcases lt_trichotomy value 0 with negative | zero | positive
  · have same : hingePotential =ᶠ[𝓝 value] (fun _ => (0 : Real)) := by
      filter_upwards [eventually_lt_nhds negative] with point bound
      simp [hingePotential, bound.le]
    simpa [max_eq_left negative.le] using (hasDerivAt_const value (0 : Real)).congr_of_eventuallyEq same
  · subst value
    rw [max_self, hasDerivAt_iff_tendsto_slope]
    have slopes : slope hingePotential 0 = fun point => max 0 point / 2 := by
      funext point
      by_cases nonpositive : point ≤ 0
      · simp [slope, hingePotential, nonpositive]
      · have positive : 0 < point := lt_of_not_ge nonpositive
        simp only [slope, hingePotential, nonpositive, if_false, le_refl, if_true,
          vsub_eq_sub, sub_zero, smul_eq_mul, max_eq_right positive.le]
        field_simp
    rw [slopes]
    have continuous : Continuous (fun point : Real => max 0 point / 2) :=
      (continuous_const.max continuous_id).div_const 2
    have limit : Tendsto (fun point : Real => max 0 point / 2) (𝓝 0) (𝓝 0) := by
      simpa using continuous.tendsto 0
    exact limit.mono_left nhdsWithin_le_nhds
  · have same : hingePotential =ᶠ[𝓝 value] (fun point => point ^ 2 / 2) := by
      filter_upwards [eventually_gt_nhds positive] with point bound
      simp [hingePotential, not_le.mpr bound]
    convert (((hasDerivAt_id value).pow 2).div_const 2).congr_of_eventuallyEq same using 1
    simp [max_eq_right positive.le]

structure Interaction where
  kind : ForceKind
  quadraticCoefficient : Real
  cubicCoefficient : Real
  threshold : Real
  slopeIncrement : Real

namespace Interaction

def AdmissibleAt (law : Interaction) : Prop := law.kind = .brokenLinear → 0 ≤ law.threshold

def nonlinearPotential (law : Interaction) (stretch : Real) : Real :=
  match law.kind with
  | .quadratic => law.quadraticCoefficient * stretch ^ 3 / 3
  | .cubic => law.cubicCoefficient * stretch ^ 4 / 4
  | .brokenLinear => law.slopeIncrement *
      (hingePotential (stretch - law.threshold) + hingePotential (-stretch - law.threshold))

def potential (law : Interaction) (stretch : Real) : Real :=
  stretch ^ 2 / 2 + law.nonlinearPotential stretch

def force (law : Interaction) (stretch : Real) : Real :=
  match law.kind with
  | .quadratic => stretch + law.quadraticCoefficient * stretch ^ 2
  | .cubic => stretch + law.cubicCoefficient * stretch ^ 3
  | .brokenLinear => stretch + law.slopeIncrement *
      (max 0 (stretch - law.threshold) - max 0 (-stretch - law.threshold))

theorem the_broken_linear_force_has_the_source_offsets
    (law : Interaction) (broken : law.kind = .brokenLinear) (domain : law.AdmissibleAt)
    (stretch : Real) :
    law.force stretch =
      if stretch < -law.threshold then stretch + law.slopeIncrement * (stretch + law.threshold)
      else if law.threshold < stretch then stretch + law.slopeIncrement * (stretch - law.threshold)
      else stretch := by
  have threshold := domain broken
  simp only [force, broken]
  split_ifs with left right
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

theorem the_three_bond_potentials_differentiate_to_the_same_bond_forces
    (law : Interaction) (stretch : Real) : HasDerivAt law.potential (law.force stretch) stretch := by
  have identity := hasDerivAt_id stretch
  cases kind : law.kind with
  | quadratic =>
    have calculated := ((identity.pow 2).div_const 2).add
      (((identity.pow 3).const_mul law.quadraticCoefficient).div_const 3)
    convert calculated using 1
    · funext point
      simp [potential, nonlinearPotential, kind]
    · simp only [force, kind, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
      ring
  | cubic =>
    have calculated := ((identity.pow 2).div_const 2).add
      (((identity.pow 4).const_mul law.cubicCoefficient).div_const 4)
    convert calculated using 1
    · funext point
      simp [potential, nonlinearPotential, kind]
    · simp only [force, kind, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
      ring
  | brokenLinear =>
    have first := (the_squared_hinge_has_its_actual_derivative (stretch - law.threshold)).comp stretch
      (identity.sub_const law.threshold)
    have second := (the_squared_hinge_has_its_actual_derivative (-stretch - law.threshold)).comp stretch
      (identity.neg.sub_const law.threshold)
    have calculated := ((identity.pow 2).div_const 2).add ((first.add second).const_mul law.slopeIncrement)
    convert calculated using 1
    · funext point
      simp [potential, nonlinearPotential, kind, Function.comp_def]
    · norm_num [force, kind]
      all_goals ring_nf
      all_goals simp

theorem the_potential_zero_is_fixed_at_the_unstretched_bond
    (law : Interaction) (domain : law.AdmissibleAt) : law.potential 0 = 0 := by
  cases kind : law.kind with
  | quadratic => simp [potential, nonlinearPotential, kind]
  | cubic => simp [potential, nonlinearPotential, kind]
  | brokenLinear =>
    simp [potential, nonlinearPotential, kind, hingePotential, neg_nonpos.mpr (domain kind)]

theorem moving_one_site_differentiates_its_two_actual_bond_potentials
    (law : Interaction) (leftStretch rightStretch : Real) :
    HasDerivAt (fun displacement =>
      law.potential (leftStretch + displacement) + law.potential (rightStretch - displacement))
      (law.force leftStretch - law.force rightStretch) 0 := by
  have first := (law.the_three_bond_potentials_differentiate_to_the_same_bond_forces (leftStretch + (0 : Real))).comp 0
    ((hasDerivAt_id (0 : Real)).const_add leftStretch)
  have second := (law.the_three_bond_potentials_differentiate_to_the_same_bond_forces (rightStretch - (0 : Real))).comp 0
    ((hasDerivAt_id (0 : Real)).const_sub rightStretch)
  simpa using first.add second

def bondStretch (phase : FixedEndPhase) (bond : Nat) : Real :=
  phase.displacement (bond + 1) - phase.displacement bond

def nonlinearEnergy (law : Interaction) (phase : FixedEndPhase) : Real :=
  ∑ bond ∈ range phase.span, law.nonlinearPotential (bondStretch phase bond)

/-- Unit masses and unit linear spring constant; every bond is counted once. -/
def hamiltonian (law : Interaction) (phase : FixedEndPhase) : Real :=
  phase.particleKineticEnergy + ∑ bond ∈ range phase.span, law.potential (bondStretch phase bond)

def particleForce (law : Interaction) (phase : FixedEndPhase) (site : Nat) : Real :=
  law.force (bondStretch phase site) - law.force (bondStretch phase (site - 1))

theorem the_actual_hamiltonian_retains_the_nonlinear_potential
    (law : Interaction) (phase : FixedEndPhase) :
    law.hamiltonian phase = phase.linearHamiltonian + law.nonlinearEnergy phase := by
  simp only [hamiltonian, potential, sum_add_distrib, FixedEndPhase.linearHamiltonian,
    FixedEndPhase.bondPotentialEnergy, nonlinearEnergy, bondStretch]
  ring

theorem modal_parseval_and_the_same_potential_give_the_full_energy
    (law : Interaction) (phase : FixedEndPhase) (fixed : phase.FixedEndpointsAt)
    (kinetic : phase.KineticParsevalCalculationAt) (spring : phase.SpringParsevalCalculationAt) :
    law.hamiltonian phase = (2 / (phase.span : Real)) * phase.rawModalTotal + law.nonlinearEnergy phase := by
  rw [law.the_actual_hamiltonian_retains_the_nonlinear_potential phase,
    (phase.the_two_parseval_calculations_fix_the_physical_energy_conversion fixed kinetic spring).2]

def WeakForceOnPhaseAt (law : Interaction) (phase : FixedEndPhase) (tolerance : Real) : Prop :=
  0 ≤ tolerance ∧ ∀ bond ∈ range phase.span,
    |law.force (bondStretch phase bond) - bondStretch phase bond| ≤ tolerance * |bondStretch phase bond|

end Interaction

/-- A continuous unit-mass chain, separate from the finite numerical record.
LA-1940 pp. 4-6 fixes the forces and endpoints; p. 9 uses energy as a check.
Moving endpoints are retained here to expose the work excluded by that setup. -/
structure ContinuousChain where
  interaction : Interaction
  endpointSpan : Nat
  displacement : Nat → Real → Real
  velocity : Nat → Real → Real

namespace ContinuousChain

def phase (chain : ContinuousChain) (time : Real) : FixedEndPhase where
  span := chain.endpointSpan
  displacement := fun site => chain.displacement site time
  velocity := fun site => chain.velocity site time

def energy (chain : ContinuousChain) (time : Real) : Real :=
  chain.interaction.hamiltonian (chain.phase time)

def boundaryPower (chain : ContinuousChain) (time : Real) : Real :=
  chain.interaction.force (Interaction.bondStretch (chain.phase time) (chain.endpointSpan - 1)) *
      chain.velocity chain.endpointSpan time -
    chain.interaction.force (Interaction.bondStretch (chain.phase time) 0) * chain.velocity 0 time

/-- Actual derivatives, not totalized `deriv` values or energy-conservation inputs. -/
def NewtonAt (chain : ContinuousChain) (time : Real) : Prop :=
  1 < chain.endpointSpan ∧
    (∀ site, site ≤ chain.endpointSpan →
      HasDerivAt (chain.displacement site) (chain.velocity site time) time) ∧
    ∀ site, 1 ≤ site → site < chain.endpointSpan →
      HasDerivAt (chain.velocity site)
        (chain.interaction.particleForce (chain.phase time) site) time

theorem interior_power_cancels_bond_power (force velocity : Nat → Real) (interior : Nat) :
    (∑ site ∈ range interior, velocity (site + 1) * (force (site + 1) - force site)) +
      (∑ bond ∈ range (interior + 1), force bond * (velocity (bond + 1) - velocity bond)) =
        force interior * velocity (interior + 1) - force 0 * velocity 0 := by
  induction interior with
  | zero => simp; ring
  | succ interior inductionHypothesis =>
    rw [sum_range_succ _ interior, sum_range_succ _ (interior + 1)]
    linear_combination inductionHypothesis

theorem newton_equations_give_actual_energy_balance
    (chain : ContinuousChain) (time : Real) (newton : chain.NewtonAt time) :
    HasDerivAt chain.energy (chain.boundaryPower time) time := by
  have kinetic : ∀ site ∈ range (chain.endpointSpan - 1),
      HasDerivAt (fun value => chain.velocity (site + 1) value ^ 2 / 2)
        (chain.velocity (site + 1) time *
          chain.interaction.particleForce (chain.phase time) (site + 1)) time := by
    intro site selected
    have below := mem_range.mp selected
    convert ((newton.2.2 (site + 1) (by omega) (by omega)).pow 2).div_const 2 using 1
    ring
  have potential : ∀ bond ∈ range chain.endpointSpan,
      HasDerivAt (fun value => chain.interaction.potential
          (Interaction.bondStretch (chain.phase value) bond))
        (chain.interaction.force (Interaction.bondStretch (chain.phase time) bond) *
          (chain.velocity (bond + 1) time - chain.velocity bond time)) time := by
    intro bond selected
    have below := mem_range.mp selected
    exact (chain.interaction.the_three_bond_potentials_differentiate_to_the_same_bond_forces _).comp time
      ((newton.2.1 (bond + 1) (by omega)).sub (newton.2.1 bond (by omega)))
  have derivative := (HasDerivAt.sum kinetic).add (HasDerivAt.sum potential)
  have span : chain.endpointSpan - 1 + 1 = chain.endpointSpan := by have := newton.1; omega
  have balance := interior_power_cancels_bond_power
    (fun bond => chain.interaction.force (Interaction.bondStretch (chain.phase time) bond))
    (fun site => chain.velocity site time) (chain.endpointSpan - 1)
  rw [span] at balance
  simp only [Interaction.particleForce, Nat.add_sub_cancel] at derivative
  rw [balance] at derivative
  convert derivative using 1
  funext value
  simp only [energy, Interaction.hamiltonian, FixedEndPhase.particleKineticEnergy,
    phase, Finset.sum_apply, Pi.add_apply]

theorem fixed_end_newton_motion_has_zero_energy_derivative
    (chain : ContinuousChain) (time : Real) (newton : chain.NewtonAt time)
    (fixed : (chain.phase time).FixedEndpointsAt) : HasDerivAt chain.energy 0 time := by
  have derivative := chain.newton_equations_give_actual_energy_balance time newton
  have noWork : chain.boundaryPower time = 0 := by
    simp only [boundaryPower, show chain.velocity chain.endpointSpan time = 0 from fixed.2.2.2.2,
      show chain.velocity 0 time = 0 from fixed.2.2.2.1, mul_zero, sub_self]
  exact noWork ▸ derivative

/-- Conditional on a solution throughout the interval, including boundary
regularity. This does not establish existence, numerical convergence or mixing. -/
theorem fixed_end_newton_motion_conserves_actual_hamiltonian
    (chain : ContinuousChain) (start finish : Real)
    (newton : ∀ time ∈ Set.uIcc start finish, chain.NewtonAt time)
    (fixed : ∀ time ∈ Set.uIcc start finish, (chain.phase time).FixedEndpointsAt) :
    ∀ time ∈ Set.uIcc start finish, chain.energy time = chain.energy start := by
  have derivative : ∀ time ∈ Set.uIcc start finish, HasDerivAt chain.energy 0 time :=
    fun time inside => chain.fixed_end_newton_motion_has_zero_energy_derivative time
      (newton time inside) (fixed time inside)
  have constant := constant_of_has_deriv_right_zero
    (a := min start finish) (b := max start finish)
    (fun time inside => (derivative time inside).continuousAt.continuousWithinAt)
    (fun time inside => (derivative time (Set.mem_Icc_of_Ico inside)).hasDerivWithinAt)
  intro time inside
  exact (constant time inside).trans (constant start Set.left_mem_uIcc).symm

end ContinuousChain

inductive CountConvention where
  | endpointSpan
  | movingParticles
deriving DecidableEq

def CountConvention.span (convention : CountConvention) (reportedCount : Nat) : Nat :=
  match convention with
  | .endpointSpan => reportedCount
  | .movingParticles => reportedCount + 1

theorem the_two_count_conventions_do_not_define_the_same_grid (count : Nat) :
    CountConvention.endpointSpan.span count ≠ CountConvention.movingParticles.span count := by
  simp [CountConvention.span]

structure EnergyCheckData where
  interaction : Interaction
  endpointSpan : Nat
  displacement : Nat → Nat → Real
  velocity : Nat → Nat → Real
  samples : Finset Nat
  reportedEnergy : Nat → Real
  evaluationError : Nat → Real
  driftTolerance : Real

namespace EnergyCheckData

def phase (data : EnergyCheckData) (cycle : Nat) : FixedEndPhase where
  span := data.endpointSpan
  displacement := data.displacement cycle
  velocity := data.velocity cycle

def actualEnergy (data : EnergyCheckData) (cycle : Nat) : Real :=
  data.interaction.hamiltonian (data.phase cycle)

def CoordinateDomainAt (data : EnergyCheckData) : Prop :=
  data.interaction.AdmissibleAt ∧ 1 < data.endpointSpan ∧ data.endpointSpan - 1 ≤ 64 ∧
    data.samples.Nonempty ∧ ∀ cycle ∈ insert 0 data.samples, (data.phase cycle).FixedEndpointsAt

def EvaluationAccurateAt (data : EnergyCheckData) : Prop :=
  ∀ cycle ∈ insert 0 data.samples, 0 ≤ data.evaluationError cycle ∧
    |data.reportedEnergy cycle - data.actualEnergy cycle| ≤ data.evaluationError cycle

def ComponentsAccurateAt (data : EnergyCheckData)
    (linearReadout nonlinearReadout linearError nonlinearError : Nat → Real) : Prop :=
  ∀ cycle ∈ insert 0 data.samples,
    data.reportedEnergy cycle = linearReadout cycle + nonlinearReadout cycle ∧
      0 ≤ linearError cycle ∧ 0 ≤ nonlinearError cycle ∧
        |linearReadout cycle - (data.phase cycle).linearHamiltonian| ≤ linearError cycle ∧
          |nonlinearReadout cycle - data.interaction.nonlinearEnergy (data.phase cycle)| ≤ nonlinearError cycle ∧
            data.evaluationError cycle = linearError cycle + nonlinearError cycle

theorem controlling_both_computed_energy_components_controls_the_total_readout
    (data : EnergyCheckData)
    (linearReadout nonlinearReadout linearError nonlinearError : Nat → Real)
    (components : data.ComponentsAccurateAt linearReadout nonlinearReadout linearError nonlinearError) :
    data.EvaluationAccurateAt := by
  intro cycle selected
  rcases components cycle selected with ⟨total, linearNonnegative, nonlinearNonnegative,
    linearBound, nonlinearBound, combined⟩
  refine ⟨by rw [combined]; exact add_nonneg linearNonnegative nonlinearNonnegative, ?_⟩
  rw [total, actualEnergy, data.interaction.the_actual_hamiltonian_retains_the_nonlinear_potential,
    combined]
  calc
    _ = |(linearReadout cycle - (data.phase cycle).linearHamiltonian) +
        (nonlinearReadout cycle - data.interaction.nonlinearEnergy (data.phase cycle))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add linearBound nonlinearBound)

theorem a_reported_nonlinear_fraction_retains_its_component_evaluation_error
    (data : EnergyCheckData)
    (linearReadout nonlinearReadout linearError nonlinearError : Nat → Real)
    (components : data.ComponentsAccurateAt linearReadout nonlinearReadout linearError nonlinearError)
    (cycle : Nat) (selected : cycle ∈ insert 0 data.samples) (fraction : Real)
    (reported : |nonlinearReadout cycle| ≤ fraction * |data.reportedEnergy cycle|) :
    |data.interaction.nonlinearEnergy (data.phase cycle)| ≤
      fraction * |data.reportedEnergy cycle| + nonlinearError cycle := by
  have error := (components cycle selected).2.2.2.2.1
  have triangle := abs_sub_le (data.interaction.nonlinearEnergy (data.phase cycle))
    (nonlinearReadout cycle) 0
  rw [abs_sub_comm] at error
  simp only [sub_zero] at triangle
  linarith

def ReportedConstancyAt (data : EnergyCheckData) : Prop :=
  0 < data.reportedEnergy 0 ∧ 0 ≤ data.driftTolerance ∧ data.driftTolerance < 1 ∧
    ∀ cycle ∈ data.samples, |data.reportedEnergy cycle - data.reportedEnergy 0| ≤
      data.driftTolerance * data.reportedEnergy 0

def ActualDriftBoundAt (data : EnergyCheckData) : Prop :=
  ∀ cycle ∈ data.samples, |data.actualEnergy cycle - data.actualEnergy 0| ≤
    data.driftTolerance * data.reportedEnergy 0 + data.evaluationError cycle + data.evaluationError 0

theorem a_reported_check_and_evaluation_control_bound_the_actual_hamiltonian_drift
    (data : EnergyCheckData) (reported : data.ReportedConstancyAt)
    (accurate : data.EvaluationAccurateAt) : data.ActualDriftBoundAt := by
  intro cycle selected
  have first := (accurate 0 (mem_insert_self _ _)).2
  have last := (accurate cycle (mem_insert_of_mem selected)).2
  have drift := reported.2.2.2 cycle selected
  have triangle := abs_sub_le (data.actualEnergy cycle) (data.reportedEnergy cycle) (data.actualEnergy 0)
  have remainder := abs_sub_le (data.reportedEnergy cycle) (data.reportedEnergy 0) (data.actualEnergy 0)
  rw [abs_sub_comm] at last
  linarith

theorem a_resolved_positive_reference_report_gives_positive_physical_energy
    (data : EnergyCheckData) (accurate : data.EvaluationAccurateAt)
    (resolved : data.evaluationError 0 < data.reportedEnergy 0) : 0 < data.actualEnergy 0 := by
  have lower := (abs_le.mp (accurate 0 (mem_insert_self _ _)).2).2
  linarith

theorem the_actual_fractional_drift_needs_the_reference_energy_and_both_evaluation_errors
    (data : EnergyCheckData) (reported : data.ReportedConstancyAt)
    (accurate : data.EvaluationAccurateAt)
    (resolved : data.evaluationError 0 < data.reportedEnergy 0)
    (tolerance : Real)
    (budget : ∀ cycle ∈ data.samples,
      data.driftTolerance * data.reportedEnergy 0 + data.evaluationError cycle + data.evaluationError 0 ≤
        tolerance * (data.reportedEnergy 0 - data.evaluationError 0))
    (nonnegative : 0 ≤ tolerance) :
    0 < data.actualEnergy 0 ∧ ∀ cycle ∈ data.samples,
      |data.actualEnergy cycle - data.actualEnergy 0| / data.actualEnergy 0 ≤ tolerance := by
  have positive := data.a_resolved_positive_reference_report_gives_positive_physical_energy accurate resolved
  refine ⟨positive, ?_⟩
  intro cycle selected
  have drift := data.a_reported_check_and_evaluation_control_bound_the_actual_hamiltonian_drift reported accurate cycle selected
  have lower := (abs_le.mp (accurate 0 (mem_insert_self _ _)).2).2
  have comparison := mul_le_mul_of_nonneg_left (show data.reportedEnergy 0 - data.evaluationError 0 ≤ data.actualEnergy 0 by linarith) nonnegative
  exact (div_le_iff₀ positive).mpr ((drift.trans (budget cycle selected)).trans comparison)

end EnergyCheckData

namespace Countermodels

def quadratic : Interaction where
  kind := .quadratic
  quadraticCoefficient := 1 / 20
  cubicCoefficient := 0
  threshold := 0
  slopeIncrement := 0

def oppositeProfile (orientation : Real) (site : Nat) : Real :=
  if site = 1 then orientation else if site = 2 then -orientation else 0

def oppositePhase (orientation : Real) : FixedEndPhase where
  span := 3
  displacement := oppositeProfile orientation
  velocity := fun _ => 0

theorem the_opposite_phases_have_actual_nonlinear_energies :
    (oppositePhase 1).FixedEndpointsAt ∧ (oppositePhase (-1)).FixedEndpointsAt ∧
      quadratic.nonlinearEnergy (oppositePhase 1) = -1 / 10 ∧
      quadratic.nonlinearEnergy (oppositePhase (-1)) = 1 / 10 ∧
      quadratic.hamiltonian (oppositePhase 1) = 29 / 10 ∧
      quadratic.hamiltonian (oppositePhase (-1)) = 31 / 10 := by
  norm_num [oppositePhase, oppositeProfile, FixedEndPhase.FixedEndpointsAt,
    Interaction.nonlinearEnergy, Interaction.nonlinearPotential, Interaction.hamiltonian,
    Interaction.potential, Interaction.bondStretch, FixedEndPhase.particleKineticEnergy,
    quadratic, sum_range_succ]
  constructor
  · change -(1 / 60 : Real) + 1 / 20 * (1 + 1) ^ 3 / 3 + 1 / 20 * (-1) ^ 3 / 3 = 1 / 10
    norm_num
  constructor
  · change (31 / 60 : Real) + (2 - 2 / 15) + 31 / 60 = 29 / 10
    norm_num
  · change (29 / 60 : Real) + ((1 + 1) ^ 2 / 2 + 1 / 20 * (1 + 1) ^ 3 / 3) +
      (1 ^ 2 / 2 + 1 / 20 * (-1) ^ 3 / 3) = 31 / 10
    norm_num

def signReversedRecord : EnergyCheckData where
  interaction := quadratic
  endpointSpan := 3
  displacement := fun cycle => oppositeProfile (if cycle = 0 then 1 else -1)
  velocity := fun _ _ => 0
  samples := {1}
  reportedEnergy := fun _ => 3
  evaluationError := fun _ => 1 / 10
  driftTolerance := 0

theorem the_two_recorded_hamiltonians_are_computed_from_the_actual_samples :
    signReversedRecord.actualEnergy 0 = 29 / 10 ∧ signReversedRecord.actualEnergy 1 = 31 / 10 := by
  simpa [EnergyCheckData.actualEnergy, EnergyCheckData.phase, signReversedRecord, oppositePhase] using
    the_opposite_phases_have_actual_nonlinear_energies.2.2.2.2

theorem constant_approximate_energy_has_a_nonzero_actual_drift :
    signReversedRecord.CoordinateDomainAt ∧ signReversedRecord.ReportedConstancyAt ∧
      signReversedRecord.EvaluationAccurateAt ∧ signReversedRecord.ActualDriftBoundAt ∧
      signReversedRecord.actualEnergy 1 ≠ signReversedRecord.actualEnergy 0 := by
  have values := the_two_recorded_hamiltonians_are_computed_from_the_actual_samples
  have domain : signReversedRecord.CoordinateDomainAt := by
    norm_num [EnergyCheckData.CoordinateDomainAt, EnergyCheckData.phase, signReversedRecord,
      Interaction.AdmissibleAt, quadratic, FixedEndPhase.FixedEndpointsAt, oppositeProfile]
  have reported : signReversedRecord.ReportedConstancyAt := by
    norm_num [EnergyCheckData.ReportedConstancyAt, signReversedRecord]
  have accurate : signReversedRecord.EvaluationAccurateAt := by
    intro cycle selected
    simp only [signReversedRecord, mem_insert, mem_singleton] at selected
    rcases selected with first | second
    · subst cycle
      change 0 ≤ (1 / 10 : Real) ∧ |3 - signReversedRecord.actualEnergy 0| ≤ 1 / 10
      rw [values.1]
      norm_num
    · subst cycle
      change 0 ≤ (1 / 10 : Real) ∧ |3 - signReversedRecord.actualEnergy 1| ≤ 1 / 10
      rw [values.2]
      norm_num
  refine ⟨domain, reported, accurate,
    signReversedRecord.a_reported_check_and_evaluation_control_bound_the_actual_hamiltonian_drift reported accurate, ?_⟩
  rw [values.1, values.2]
  norm_num

theorem the_constant_report_really_has_controlled_linear_and_nonlinear_components :
    signReversedRecord.ComponentsAccurateAt (fun _ => 3) (fun _ => 0)
      (fun _ => 0) (fun _ => 1 / 10) := by
  have values := the_opposite_phases_have_actual_nonlinear_energies
  have first := quadratic.the_actual_hamiltonian_retains_the_nonlinear_potential (oppositePhase 1)
  have last := quadratic.the_actual_hamiltonian_retains_the_nonlinear_potential (oppositePhase (-1))
  rw [values.2.2.1, values.2.2.2.2.1] at first
  rw [values.2.2.2.1, values.2.2.2.2.2] at last
  have firstLinear : (oppositePhase 1).linearHamiltonian = 3 := by linarith
  have lastLinear : (oppositePhase (-1)).linearHamiltonian = 3 := by linarith
  intro cycle selected
  simp only [signReversedRecord, mem_insert, mem_singleton] at selected
  rcases selected with first | last <;> subst cycle
  · change (3 : Real) = 3 + 0 ∧ 0 ≤ (0 : Real) ∧ 0 ≤ (1 / 10 : Real) ∧
      |3 - (oppositePhase 1).linearHamiltonian| ≤ 0 ∧
      |0 - quadratic.nonlinearEnergy (oppositePhase 1)| ≤ 1 / 10 ∧ (1 / 10 : Real) = 0 + 1 / 10
    rw [firstLinear, values.2.2.1]
    norm_num
  · change (3 : Real) = 3 + 0 ∧ 0 ≤ (0 : Real) ∧ 0 ≤ (1 / 10 : Real) ∧
      |3 - (oppositePhase (-1)).linearHamiltonian| ≤ 0 ∧
      |0 - quadratic.nonlinearEnergy (oppositePhase (-1))| ≤ 1 / 10 ∧ (1 / 10 : Real) = 0 + 1 / 10
    rw [lastLinear, values.2.2.2.1]
    norm_num

theorem reversing_the_phase_preserves_every_linear_modal_energy (mode : Nat) :
    (oppositePhase 1).rawModalEnergy mode = (oppositePhase (-1)).rawModalEnergy mode := by
  have opposite : oppositeProfile (-1) = fun site => -oppositeProfile 1 site := by
    funext site
    simp only [oppositeProfile]
    split_ifs <;> norm_num
  have projection : rawSineProjection 3 (oppositeProfile (-1)) mode =
      -rawSineProjection 3 (oppositeProfile 1) mode := by
    rw [opposite]
    simp [rawSineProjection, Finset.sum_neg_distrib]
  simp only [FixedEndPhase.rawModalEnergy, oppositePhase, projection, neg_sq]

theorem identical_linear_modal_energies_need_not_determine_the_nonlinear_hamiltonian :
    (oppositePhase 1).FixedEndpointsAt ∧ (oppositePhase (-1)).FixedEndpointsAt ∧
      (∀ mode, (oppositePhase 1).rawModalEnergy mode = (oppositePhase (-1)).rawModalEnergy mode) ∧
        quadratic.hamiltonian (oppositePhase 1) ≠ quadratic.hamiltonian (oppositePhase (-1)) := by
  have values := the_opposite_phases_have_actual_nonlinear_energies
  refine ⟨values.1, values.2.1, reversing_the_phase_preserves_every_linear_modal_energy, ?_⟩
  rw [values.2.2.2.2.1, values.2.2.2.2.2]
  norm_num

def oneSitePhase (amplitude : Real) : FixedEndPhase where
  span := 2
  displacement := fun site => if site = 1 then amplitude else 0
  velocity := fun _ => 0

theorem one_site_phases_have_fixed_ends_and_computed_energy (amplitude : Real) :
    (oneSitePhase amplitude).FixedEndpointsAt ∧
      quadratic.nonlinearEnergy (oneSitePhase amplitude) = 0 ∧
        quadratic.hamiltonian (oneSitePhase amplitude) = amplitude ^ 2 := by
  refine ⟨by simp [oneSitePhase, FixedEndPhase.FixedEndpointsAt], ?_, ?_⟩
  all_goals
    simp [Interaction.nonlinearEnergy, Interaction.nonlinearPotential, Interaction.hamiltonian,
      Interaction.potential, Interaction.bondStretch, FixedEndPhase.particleKineticEnergy,
      oneSitePhase, quadratic, sum_range_succ]
    ring

theorem a_static_fixed_end_curve_conserves_energy_but_fails_newtons_equation :
    (oneSitePhase 1).FixedEndpointsAt ∧
      (∀ site time, HasDerivAt (fun _ : Real => (oneSitePhase 1).displacement site) 0 time ∧
        HasDerivAt (fun _ : Real => (oneSitePhase 1).velocity site) 0 time) ∧
      (∀ _time : Real, quadratic.hamiltonian (oneSitePhase 1) = 1) ∧
        ¬(0 = quadratic.particleForce (oneSitePhase 1) 1) := by
  refine ⟨(one_site_phases_have_fixed_ends_and_computed_energy 1).1,
    fun site time => ⟨hasDerivAt_const time _, hasDerivAt_const time _⟩, ?_, ?_⟩
  · intro time
    simpa using (one_site_phases_have_fixed_ends_and_computed_energy 1).2.2
  · norm_num [Interaction.particleForce, Interaction.force, Interaction.bondStretch, oneSitePhase, quadratic]

theorem zero_net_nonlinear_energy_does_not_bound_the_actual_bond_forces :
    (oneSitePhase 40).FixedEndpointsAt ∧
      quadratic.nonlinearEnergy (oneSitePhase 40) = 0 ∧
        quadratic.hamiltonian (oneSitePhase 40) = 1600 ∧
          ¬quadratic.WeakForceOnPhaseAt (oneSitePhase 40) (1 / 10) := by
  have values := one_site_phases_have_fixed_ends_and_computed_energy 40
  refine ⟨values.1, values.2.1, ?_, ?_⟩
  · calc
      quadratic.hamiltonian (oneSitePhase 40) = (40 : Real) ^ 2 := values.2.2
      _ = 1600 := by norm_num
  · intro weak
    have bond := weak.2 0 (by simp [oneSitePhase])
    norm_num [Interaction.force, Interaction.bondStretch, oneSitePhase, quadratic] at bond
    change |(80 : Real)| ≤ 4 at bond
    norm_num at bond

theorem the_initial_phase_has_an_actual_weak_bond_force :
    quadratic.WeakForceOnPhaseAt (oneSitePhase 1) (1 / 10) := by
  refine ⟨by norm_num, ?_⟩
  intro bond selected
  have cases : bond = 0 ∨ bond = 1 := by simp [oneSitePhase] at selected; omega
  rcases cases with rfl | rfl <;>
    norm_num [Interaction.force, Interaction.bondStretch, oneSitePhase, quadratic]

def laterLargePhase (cycle : Nat) : FixedEndPhase := oneSitePhase (if cycle ≤ 1 then 1 else 40)

def checkedPrefix : EnergyCheckData where
  interaction := quadratic
  endpointSpan := 2
  displacement := fun cycle => (laterLargePhase cycle).displacement
  velocity := fun _ _ => 0
  samples := {1}
  reportedEnergy := fun cycle => quadratic.hamiltonian (laterLargePhase cycle)
  evaluationError := fun _ => 0
  driftTolerance := 0

theorem the_checked_prefix_phase_is_the_actual_selected_phase (cycle : Nat) :
    checkedPrefix.phase cycle = laterLargePhase cycle := by
  simp [EnergyCheckData.phase, checkedPrefix, laterLargePhase, oneSitePhase]

theorem the_checked_prefix_has_exact_readout_and_bounded_sampled_energy :
    checkedPrefix.CoordinateDomainAt ∧ checkedPrefix.EvaluationAccurateAt ∧
      checkedPrefix.ReportedConstancyAt ∧ checkedPrefix.ActualDriftBoundAt := by
  have domain : checkedPrefix.CoordinateDomainAt := by
    refine ⟨by simp [checkedPrefix, Interaction.AdmissibleAt, quadratic], by decide, by decide,
      by simp [checkedPrefix], ?_⟩
    intro cycle selected
    rw [the_checked_prefix_phase_is_the_actual_selected_phase]
    exact (one_site_phases_have_fixed_ends_and_computed_energy _).1
  have accurate : checkedPrefix.EvaluationAccurateAt := by
    intro cycle selected
    simp [EnergyCheckData.actualEnergy, checkedPrefix, EnergyCheckData.phase, laterLargePhase, oneSitePhase]
  have reported : checkedPrefix.ReportedConstancyAt := by
    have energy := (one_site_phases_have_fixed_ends_and_computed_energy 1).2.2
    norm_num [EnergyCheckData.ReportedConstancyAt, checkedPrefix, laterLargePhase, energy]
  exact ⟨domain, accurate, reported,
    checkedPrefix.a_reported_check_and_evaluation_control_bound_the_actual_hamiltonian_drift reported accurate⟩

theorem a_finite_energy_check_does_not_control_an_unrecorded_cycle :
    checkedPrefix.CoordinateDomainAt ∧ checkedPrefix.EvaluationAccurateAt ∧
      checkedPrefix.ReportedConstancyAt ∧ checkedPrefix.ActualDriftBoundAt ∧
        ¬(|checkedPrefix.actualEnergy 2 - checkedPrefix.actualEnergy 0| ≤
          checkedPrefix.driftTolerance * checkedPrefix.reportedEnergy 0 +
            checkedPrefix.evaluationError 2 + checkedPrefix.evaluationError 0) := by
  have verified := the_checked_prefix_has_exact_readout_and_bounded_sampled_energy
  refine ⟨verified.1, verified.2.1, verified.2.2.1, verified.2.2.2, ?_⟩
  simp only [EnergyCheckData.actualEnergy, the_checked_prefix_phase_is_the_actual_selected_phase]
  norm_num [checkedPrefix, laterLargePhase,
    (one_site_phases_have_fixed_ends_and_computed_energy 1).2.2,
    (one_site_phases_have_fixed_ends_and_computed_energy 40).2.2]
  change ¬((1599 : Real) = 0)
  norm_num

theorem initial_weak_forces_and_checked_energy_do_not_control_later_forces :
    quadratic.WeakForceOnPhaseAt (laterLargePhase 0) (1 / 10) ∧
      checkedPrefix.ActualDriftBoundAt ∧
        ¬quadratic.WeakForceOnPhaseAt (laterLargePhase 2) (1 / 10) := by
  exact ⟨by simpa [laterLargePhase] using the_initial_phase_has_an_actual_weak_bond_force,
    the_checked_prefix_has_exact_readout_and_bounded_sampled_energy.2.2.2,
    by simpa [laterLargePhase] using zero_net_nonlinear_energy_does_not_bound_the_actual_bond_forces.2.2.2⟩

def unresolvedReference : EnergyCheckData where
  interaction := quadratic
  endpointSpan := 2
  displacement := fun _ => (oneSitePhase 0).displacement
  velocity := fun _ _ => 0
  samples := {1}
  reportedEnergy := fun _ => 1
  evaluationError := fun _ => 1
  driftTolerance := 0

theorem the_unresolved_reference_has_computed_zero_hamiltonian (cycle : Nat) :
    unresolvedReference.actualEnergy cycle = 0 := by
  change quadratic.hamiltonian (oneSitePhase 0) = 0
  simpa using (one_site_phases_have_fixed_ends_and_computed_energy 0).2.2

theorem positive_reported_energy_does_not_supply_a_physical_relative_normalization :
    unresolvedReference.CoordinateDomainAt ∧ unresolvedReference.ReportedConstancyAt ∧
      unresolvedReference.EvaluationAccurateAt ∧ unresolvedReference.ActualDriftBoundAt ∧
      |unresolvedReference.actualEnergy 1 - unresolvedReference.actualEnergy 0| /
        unresolvedReference.actualEnergy 0 = 0 ∧ ¬(0 < unresolvedReference.actualEnergy 0) := by
  have domain : unresolvedReference.CoordinateDomainAt := by
    norm_num [EnergyCheckData.CoordinateDomainAt, EnergyCheckData.phase, unresolvedReference,
      Interaction.AdmissibleAt, quadratic, FixedEndPhase.FixedEndpointsAt, oneSitePhase]
  have reported : unresolvedReference.ReportedConstancyAt := by
    norm_num [EnergyCheckData.ReportedConstancyAt, unresolvedReference]
  have accurate : unresolvedReference.EvaluationAccurateAt := by
    intro cycle selected
    change 0 ≤ (1 : Real) ∧ |1 - unresolvedReference.actualEnergy cycle| ≤ 1
    rw [the_unresolved_reference_has_computed_zero_hamiltonian]
    norm_num
  refine ⟨domain, reported, accurate,
    unresolvedReference.a_reported_check_and_evaluation_control_bound_the_actual_hamiltonian_drift reported accurate,
    ?_, ?_⟩ <;> simp [the_unresolved_reference_has_computed_zero_hamiltonian]

end Countermodels

end
end HamiltonianEnergy

/-- Source-valued data for equation (4), original equations (5a)/(5b), and
the omitted nonlinear potential. The reprint repeats the label (5a). -/
structure ModalEnergyFormulaReadout
    (Run State Mode : Type u) where
  selectedRun : Run
  selectedFirstMode : Mode
  selectedInitialState : State
  selectedReturnState : State
  latticePointCountValue : Nat
  sineDenominatorValue : Nat
  sampleCycleValue : Nat
  sampleTimeValue : Real
  particleDisplacementValueAt : Nat → Real
  particleVelocityValueAt : Nat → Real
  modeAmplitudeValueAt : Nat → Real
  modeVelocityValueAt : Nat → Real
  particleEnergyValueAt : Nat → Real
  modeEnergyValueAt : Nat → Real
  selectedFirstModeInitialEnergyValue : Real
  selectedFirstModeReturnEnergyValue : Real
  reportedModalEnergyTotalValue : Real
  modalToPhysicalEnergyScaleValue : Real
  reportedTotalEnergyValue : Real
  omittedNonlinearPotentialEnergyValue : Real
  omittedPotentialFractionBoundValue : Real

namespace ModalEnergyFormulaReadout

variable {Run State Mode : Type u}

def FormulaDomainAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  0 < readout.latticePointCountValue ∧
    readout.latticePointCountValue ≤ 64 ∧
      readout.sineDenominatorValue = readout.latticePointCountValue

/-- Reprint p. 980, equation (4), including the displayed denominator 64
when the selected finite chain has 64 lattice points. -/
def EquationFourSineModeAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  ∀ mode,
    1 ≤ mode →
      mode ≤ readout.latticePointCountValue →
        readout.modeAmplitudeValueAt mode =
          (Finset.range readout.latticePointCountValue).sum
            fun site =>
              readout.particleDisplacementValueAt (site + 1) *
                Real.sin
                  (((site + 1 : Nat) : Real) * (mode : Real) * Real.pi /
                    (readout.sineDenominatorValue : Real))

/-- The time-independent linear coordinate map acts on velocities as well.
This is a separate Fourier-calculation obligation for numerical samples. -/
def EquationFourVelocityAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  ∀ mode, 1 ≤ mode → mode ≤ readout.latticePointCountValue →
    readout.modeVelocityValueAt mode =
      (Finset.range readout.latticePointCountValue).sum fun site =>
        readout.particleVelocityValueAt (site + 1) *
          Real.sin (((site + 1 : Nat) : Real) * (mode : Real) * Real.pi /
            (readout.sineDenominatorValue : Real))

/-- Equation (5a), the particle-coordinate kinetic and
linear potential energy. -/
def EquationFiveParticleEnergyAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  ∀ particle,
    1 ≤ particle →
      particle ≤ readout.latticePointCountValue →
        readout.particleEnergyValueAt particle =
          (1 / 2 : Real) * readout.particleVelocityValueAt particle ^ 2 +
            ((readout.particleDisplacementValueAt (particle + 1) -
                readout.particleDisplacementValueAt particle) ^ 2 +
              (readout.particleDisplacementValueAt particle -
                readout.particleDisplacementValueAt (particle - 1)) ^ 2) / 2

/-- Original equation (5b), repeated as (5a) in the reprint: Fourier-mode
kinetic and linear potential energy with its half-angle sine factor. -/
def EquationFiveModalEnergyAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  ∀ mode,
    1 ≤ mode →
      mode ≤ readout.latticePointCountValue →
        readout.modeEnergyValueAt mode =
          (1 / 2 : Real) * readout.modeVelocityValueAt mode ^ 2 +
            2 * readout.modeAmplitudeValueAt mode ^ 2 *
              Real.sin
                (Real.pi * (mode : Real) /
                  (2 * (readout.sineDenominatorValue : Real))) ^ 2

/-- The report says the neglected nonlinear-force contribution is at most a
few percent. The strict ten-percent domain is only a conservative admissible
bound; selected witnesses retain their actual smaller correction. The
positive energy conversion is separate from the raw sine normalization. -/
def OmittedNonlinearPotentialAccountingAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  0 ≤ readout.omittedPotentialFractionBoundValue ∧
    readout.omittedPotentialFractionBoundValue < (1 / 10 : Real) ∧
      readout.reportedModalEnergyTotalValue =
          (Finset.range readout.latticePointCountValue).sum
            (fun mode => readout.modeEnergyValueAt (mode + 1)) ∧
        readout.reportedTotalEnergyValue =
            readout.modalToPhysicalEnergyScaleValue * readout.reportedModalEnergyTotalValue +
              readout.omittedNonlinearPotentialEnergyValue ∧
          |readout.omittedNonlinearPotentialEnergyValue| ≤
            readout.omittedPotentialFractionBoundValue *
              |readout.reportedTotalEnergyValue| ∧
            0 < readout.modalToPhysicalEnergyScaleValue

def FirstModeOnePercentReturnAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  0 < readout.selectedFirstModeInitialEnergyValue ∧
    |readout.selectedFirstModeReturnEnergyValue -
        readout.selectedFirstModeInitialEnergyValue| ≤
      ((1 : Real) / 100) * readout.selectedFirstModeInitialEnergyValue

def SourceFormulaAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationFourSineModeAt ∧
      readout.EquationFiveParticleEnergyAt ∧
        readout.EquationFiveModalEnergyAt ∧
          readout.OmittedNonlinearPotentialAccountingAt ∧ readout.EquationFourVelocityAt

/-- Relative return is independent of a common positive energy calibration. -/
def CalibratedFirstModeOnePercentReturnAt
    (readout : ModalEnergyFormulaReadout Run State Mode) : Prop :=
  SineCoordinateConvention.RelativeEnergyReturnAt
    (readout.modalToPhysicalEnergyScaleValue * readout.selectedFirstModeInitialEnergyValue)
    (readout.modalToPhysicalEnergyScaleValue * readout.selectedFirstModeReturnEnergyValue) (1 / 100)

theorem a_calibrated_source_formula_preserves_the_numeric_first_mode_return
    (readout : ModalEnergyFormulaReadout Run State Mode)
    (formula : readout.SourceFormulaAt) (returned : readout.FirstModeOnePercentReturnAt) :
    readout.CalibratedFirstModeOnePercentReturnAt := by
  rcases formula.2.2.2.2.1 with ⟨_nonnegative, _smallBound, _sum, _total, _correction, positive⟩
  apply (SineCoordinateConvention.positive_common_calibration_preserves_relative_energy_return
    readout.modalToPhysicalEnergyScaleValue _ _ _ positive).mpr
  exact ⟨returned.1, by norm_num, returned.2⟩

theorem the_source_formula_retains_both_coordinate_and_velocity_projections
    (readout : ModalEnergyFormulaReadout Run State Mode) (formula : readout.SourceFormulaAt) :
    readout.EquationFourSineModeAt ∧ readout.EquationFourVelocityAt :=
  ⟨formula.2.1, formula.2.2.2.2.2⟩

end ModalEnergyFormulaReadout

namespace IntegrationClock

/-- Reprint p. 982 gives the squared step; p. 987 explicitly distinguishes
the cycle duration from the quantity printed in the captions. -/
def FigureOneStepAt (step : Real) : Prop :=
  0 < step ∧ step ^ 2 = (1 / 8 : Real)

def elapsedTime (step : Real) (cycles : Nat) : Real :=
  (cycles : Real) * step

theorem the_printed_positive_step_is_realized :
    FigureOneStepAt (Real.sqrt (1 / 8)) := by
  exact ⟨Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩

theorem the_figure_one_step_is_the_positive_square_root
    (step : Real) (printed : FigureOneStepAt step) :
    step = Real.sqrt (1 / 8) := by
  rw [← printed.2, Real.sqrt_sq_eq_abs, abs_of_pos printed.1]

theorem the_caption_does_not_give_the_unsquared_time_step
    (step : Real) (printed : FigureOneStepAt step) :
    step ≠ (1 / 8 : Real) := by
  intro mistaken
  have square := printed.2
  rw [mistaken] at square
  norm_num at square

theorem cycle_time_increases_by_the_actual_step
    (step : Real) (cycles : Nat) :
    elapsedTime step (cycles + 1) - elapsedTime step cycles = step := by
  simp only [elapsedTime, Nat.cast_add, Nat.cast_one]
  ring

theorem a_positive_cycle_count_does_not_turn_the_step_square_into_elapsed_time
    (step : Real) (printed : FigureOneStepAt step)
    (cycles : Nat) (positiveCycles : 0 < cycles) :
    elapsedTime step cycles ≠ (cycles : Real) / 8 := by
  have nonzero : (cycles : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positiveCycles
  intro mistaken
  apply the_caption_does_not_give_the_unsquared_time_step step printed
  apply (mul_left_cancel₀ nonzero)
  simpa [elapsedTime, div_eq_mul_inv] using mistaken

theorem a_positive_step_makes_the_computational_clock_strictly_increasing
    (step : Real) (positiveStep : 0 < step) :
    StrictMono (elapsedTime step) := by
  intro earlier later before
  change (earlier : Real) * step < (later : Real) * step
  have increasing : (earlier : Real) < (later : Real) := by exact_mod_cast before
  nlinarith

theorem the_squared_caption_alone_also_allows_a_backward_clock :
    (-Real.sqrt (1 / 8 : Real)) ^ 2 = (1 / 8 : Real) ∧
      ¬FigureOneStepAt (-Real.sqrt (1 / 8)) ∧
        elapsedTime (-Real.sqrt (1 / 8)) 1 < 0 := by
  have positive := Real.sqrt_pos.mpr (show (0 : Real) < 1 / 8 by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neg_sq] using Real.sq_sqrt (show (0 : Real) ≤ 1 / 8 by norm_num)
  · intro printed
    linarith [printed.1]
  · simp only [elapsedTime, Nat.cast_one, one_mul]
    exact neg_neg_of_pos positive

theorem interpreting_the_squared_caption_as_the_step_is_rejected :
    (0 : Real) < 1 / 8 ∧ ¬FigureOneStepAt (1 / 8) := by
  norm_num [FigureOneStepAt]

theorem a_reported_rounded_count_does_not_fix_the_actual_elapsed_time :
    elapsedTime (Real.sqrt (1 / 8)) 30000 <
      elapsedTime (Real.sqrt (1 / 8)) 30017 := by
  exact a_positive_step_makes_the_computational_clock_strictly_increasing
    _ the_printed_positive_step_is_realized.1 (by norm_num)

end IntegrationClock

open Finset Filter
open scoped Topology

abbrev ModalPhase := Real × Real

/-- Numerical phase samples, not an assertion that an exact ODE is solved. -/
structure ModalHistory where
  activeModes : Finset Nat
  sineDenominator : Nat
  phase : Nat → Nat → ModalPhase

namespace ModalHistory

noncomputable section

def kineticEnergy (history : ModalHistory) (cycle mode : Nat) : Real :=
  (history.phase cycle mode).2 ^ 2 / 2

/-- The second display labeled (5a), on the actual recorded phase sample. -/
def modeEnergy (history : ModalHistory) (cycle mode : Nat) : Real :=
  history.kineticEnergy cycle mode +
    2 * (history.phase cycle mode).1 ^ 2 *
      Real.sin (Real.pi * (mode : Real) / (2 * (history.sineDenominator : Real))) ^ 2

def totalModalEnergy (history : ModalHistory) (cycle : Nat) : Real :=
  ∑ mode ∈ history.activeModes, history.modeEnergy cycle mode

def meanModalEnergy (history : ModalHistory) (cycle : Nat) : Real :=
  history.totalModalEnergy cycle / (history.activeModes.card : Real)

/-- Figure 9 averages kinetic energy over cycles 1 through the actual
cutoff, not the total modal energy or an infinite-time limit. -/
def kineticAverage (history : ModalHistory) (cycles mode : Nat) : Real :=
  (∑ sample ∈ range cycles, history.kineticEnergy (sample + 1) mode) / (cycles : Real)

def ModeDomainAt (history : ModalHistory) : Prop :=
  history.activeModes.Nonempty ∧ history.activeModes.card ≤ 64 ∧
    ∀ mode ∈ history.activeModes, 0 < mode ∧ mode < history.sineDenominator

def ModalEquipartitionAt (history : ModalHistory) (tolerance : Real) (cycle : Nat) : Prop :=
  0 ≤ tolerance ∧ ∀ mode ∈ history.activeModes,
    |history.modeEnergy cycle mode - history.meanModalEnergy cycle| ≤ tolerance

def KineticAverageAgreementAt (history : ModalHistory) (modes : Finset Nat)
    (tolerance : Real) (cycles : Nat) : Prop :=
  0 < cycles ∧ 0 ≤ tolerance ∧ modes.Nonempty ∧ modes ⊆ history.activeModes ∧
    ∀ first ∈ modes, ∀ second ∈ modes,
      |history.kineticAverage cycles first - history.kineticAverage cycles second| ≤ tolerance

def tailEnergy (history : ModalHistory) (lowModes cycle : Nat) : Real :=
  ∑ mode ∈ history.activeModes.filter (lowModes < ·), history.modeEnergy cycle mode

def LowModeConcentrationAt (history : ModalHistory) (lowModes : Nat)
    (tolerance : Real) (cycle : Nat) : Prop :=
  (history.activeModes.filter (· ≤ lowModes)).Nonempty ∧
    (history.activeModes.filter (lowModes < ·)).Nonempty ∧ 0 ≤ tolerance ∧
    0 < history.totalModalEnergy cycle ∧
      history.tailEnergy lowModes cycle + (history.activeModes.filter (lowModes < ·)).card * tolerance <
        (history.activeModes.filter (lowModes < ·)).card * history.meanModalEnergy cycle

def ModeEnergyReturnAt (history : ModalHistory) (mode cycles : Nat) (tolerance : Real) : Prop :=
  0 < cycles ∧ mode ∈ history.activeModes ∧
    0 < history.modeEnergy 0 mode ∧ 0 ≤ tolerance ∧
      |history.modeEnergy cycles mode - history.modeEnergy 0 mode| ≤
        tolerance * history.modeEnergy 0 mode

def SameFiniteRecordAt (first second : ModalHistory) (cycles : Nat) : Prop :=
  first.activeModes = second.activeModes ∧ first.sineDenominator = second.sineDenominator ∧
    ∀ cycle, cycle ≤ cycles → ∀ mode ∈ first.activeModes,
      first.phase cycle mode = second.phase cycle mode

theorem actual_kinetic_and_modal_energies_are_nonnegative
    (history : ModalHistory) (cycle mode : Nat) :
    0 ≤ history.kineticEnergy cycle mode ∧ 0 ≤ history.modeEnergy cycle mode := by
  constructor <;> dsimp [modeEnergy, kineticEnergy] <;> positivity

theorem a_nonempty_kinetic_average_is_an_actual_finite_sum
    (history : ModalHistory) (cycles mode : Nat) (positive : 0 < cycles) :
    (cycles : Real) * history.kineticAverage cycles mode =
      ∑ sample ∈ range cycles, history.kineticEnergy (sample + 1) mode := by
  unfold kineticAverage
  field_simp

theorem the_next_cycle_updates_the_actual_kinetic_average
    (history : ModalHistory) (cycles mode : Nat) :
    ((cycles + 1 : Nat) : Real) * history.kineticAverage (cycles + 1) mode =
      (cycles : Real) * history.kineticAverage cycles mode + history.kineticEnergy (cycles + 1) mode := by
  rw [history.a_nonempty_kinetic_average_is_an_actual_finite_sum _ _ (Nat.succ_pos cycles), sum_range_succ]
  by_cases zero : cycles = 0
  · simp [zero, kineticAverage]
  · rw [history.a_nonempty_kinetic_average_is_an_actual_finite_sum _ _ (Nat.pos_of_ne_zero zero)]

theorem a_measured_kinetic_average_gap_rejects_agreement
    (history : ModalHistory) (modes : Finset Nat) (tolerance : Real)
    (cycles first second : Nat) (firstSelected : first ∈ modes) (secondSelected : second ∈ modes)
    (separated : tolerance < |history.kineticAverage cycles first - history.kineticAverage cycles second|) :
    ¬history.KineticAverageAgreementAt modes tolerance cycles := by
  intro agreement
  exact (not_le_of_gt separated) (agreement.2.2.2.2 first firstSelected second secondSelected)

theorem actual_low_mode_concentration_excludes_modal_equipartition
    (history : ModalHistory) (lowModes : Nat) (tolerance : Real) (cycle : Nat)
    (concentrated : history.LowModeConcentrationAt lowModes tolerance cycle) :
    ¬history.ModalEquipartitionAt tolerance cycle := by
  intro equal
  have lower : ∀ mode ∈ history.activeModes.filter (lowModes < ·),
      history.meanModalEnergy cycle - tolerance ≤ history.modeEnergy cycle mode := by
    intro mode member
    have bound := equal.2 mode (mem_filter.mp member).1
    have inequality := (abs_le.mp bound).1
    linarith
  have summed := sum_le_sum lower
  simp only [sum_const, nsmul_eq_mul] at summed
  change (history.activeModes.filter (lowModes < ·)).card *
    (history.meanModalEnergy cycle - tolerance) ≤ history.tailEnergy lowModes cycle at summed
  nlinarith [concentrated.2.2.2.2]

theorem identical_phase_records_give_identical_recorded_mode_energies
    (first second : ModalHistory) (cycles : Nat) (same : first.SameFiniteRecordAt second cycles)
    (cycle mode : Nat) (inWindow : cycle ≤ cycles) (selected : mode ∈ first.activeModes) :
    first.modeEnergy cycle mode = second.modeEnergy cycle mode := by
  simp only [modeEnergy, kineticEnergy, same.2.1, same.2.2 cycle inWindow mode selected]

theorem identical_phase_prefixes_give_identical_finite_kinetic_averages
    (first second : ModalHistory) (cycles : Nat) (same : first.SameFiniteRecordAt second cycles)
    (cutoff mode : Nat) (inWindow : cutoff ≤ cycles) (selected : mode ∈ first.activeModes) :
    first.kineticAverage cutoff mode = second.kineticAverage cutoff mode := by
  unfold kineticAverage
  congr 1
  apply sum_congr rfl
  intro sample member
  have below := mem_range.mp member
  simp only [kineticEnergy, same.2.2 (sample + 1) (by omega) mode selected]

end
end ModalHistory

/-- The plotted sample set and the finite kinetic-average cutoff have
different meanings. Figure 9 is separately selected, not attached to every run. -/
structure ModalObservationWindow where
  lastCycle : Nat
  samples : Finset Nat
  lowModeCutoff : Nat
  modalTolerance : Real
  kineticTolerance : Real
  onsetTolerance : Real
  kineticAverageCutoff : Nat
  firstTransferCycle : Nat
  secondTransferCycle : Nat

namespace ModalObservationWindow

def ValidAt (window : ModalObservationWindow) (history : ModalHistory) : Prop :=
  history.ModeDomainAt ∧ 0 < window.lastCycle ∧ 0 ∈ window.samples ∧
    window.lastCycle ∈ window.samples ∧
    (∀ cycle ∈ window.samples, cycle ≤ window.lastCycle) ∧
    0 ≤ window.modalTolerance ∧ 0 ≤ window.kineticTolerance

def ObservedModalEquipartitionAt (window : ModalObservationWindow) (history : ModalHistory) : Prop :=
  window.ValidAt history ∧ ∃ cycle ∈ window.samples,
    history.ModalEquipartitionAt window.modalTolerance cycle

def ObservedLowModeConcentrationAt (window : ModalObservationWindow) (history : ModalHistory) : Prop :=
  window.ValidAt history ∧ ∀ cycle ∈ window.samples,
    history.LowModeConcentrationAt window.lowModeCutoff window.modalTolerance cycle

theorem recorded_concentration_excludes_recorded_modal_equipartition
    (window : ModalObservationWindow) (history : ModalHistory)
    (recorded : window.ObservedLowModeConcentrationAt history) :
    ¬window.ObservedModalEquipartitionAt history := by
  rintro ⟨_, cycle, selected, equal⟩
  exact history.actual_low_mode_concentration_excludes_modal_equipartition
    _ _ cycle (recorded.2 cycle selected) equal

end ModalObservationWindow

def figureNineModeIndices : Finset Nat := {1, 3, 5, 7}

/-- A selected linear-mode diagnostic. The report supplies no universal
per-run control log or exact error norm; the observable and scale stay explicit. -/
structure LinearModeControl where
  modeNumber : Nat
  step : Real
  lastCycle : Nat
  samples : Finset Nat
  frequency : Real
  initialAmplitude : Real
  numericalDisplacement : Nat → Real
  tolerance : Real
  percentageRoundingBudget : Real

namespace LinearModeControl

noncomputable def referenceDisplacement (control : LinearModeControl) (time : Real) : Real :=
  control.initialAmplitude * Real.cos (control.frequency * time)

def CheckedAt (control : LinearModeControl) : Prop :=
  0 < control.step ∧ 0 < control.frequency ∧ control.initialAmplitude ≠ 0 ∧
    10000 ≤ control.lastCycle ∧ control.lastCycle ∈ control.samples ∧
    (∀ cycle ∈ control.samples, cycle ≤ control.lastCycle) ∧
    0 ≤ control.tolerance ∧ control.tolerance < 1 ∧
    0 ≤ control.percentageRoundingBudget ∧
    |control.tolerance - (1 / 100 : Real)| ≤ control.percentageRoundingBudget ∧
    ∀ cycle ∈ control.samples,
      |control.numericalDisplacement cycle - control.referenceDisplacement ((cycle : Real) * control.step)| ≤
        control.tolerance * |control.initialAmplitude|

theorem the_reference_displacement_has_the_actual_linear_mode_derivatives
    (control : LinearModeControl) (time : Real) :
    HasDerivAt control.referenceDisplacement
        (-control.initialAmplitude * control.frequency * Real.sin (control.frequency * time)) time ∧
      HasDerivAt (fun value => -control.initialAmplitude * control.frequency * Real.sin (control.frequency * value))
        (-control.frequency ^ 2 * control.referenceDisplacement time) time := by
  constructor
  · convert ((Real.hasDerivAt_cos (control.frequency * time)).comp time
      ((hasDerivAt_id time).const_mul control.frequency)).const_mul control.initialAmplitude using 1
    dsimp [referenceDisplacement]
    ring
  · convert ((Real.hasDerivAt_sin (control.frequency * time)).comp time
      ((hasDerivAt_id time).const_mul control.frequency)).const_mul (-control.initialAmplitude * control.frequency) using 1
    dsimp [referenceDisplacement]
    ring

end LinearModeControl

/-!
## Linear Periods and the Conjectural Long-Time Picture

The report, pp. 986-987, compares the observation clock to a characteristic
linear period, then invokes a positive-matrix direction theorem as an analogy.
Normalized eigenrays, raw vectors, finite cone-wise sets of limiting occupation
values, and a single finite partition valid for every cone are different claims.

The quadratic proposal uses actual iterates and finite occupation sums. Its
general direction-space assertions range over every nonvanishing initial orbit;
the separate declared nearlinear regime does not silently restrict that range.
The relative norm bound makes the interpretation of "approximately linear"
explicit, rather than claiming that the report supplied a particular bound.
These auxiliary dynamical models are not identified with an FPU time-step or
return map without an additional physical realization.
-/

section

open Finset Filter
open scoped Topology Classical

structure LinearPeriodObservation where
  step : Real
  cycles : Nat
  frequency : Real
  minimumPeriods : Real

namespace LinearPeriodObservation

noncomputable def elapsedTime (observation : LinearPeriodObservation) : Real := observation.cycles * observation.step
noncomputable def referencePeriod (observation : LinearPeriodObservation) : Real := 2 * Real.pi / observation.frequency
noncomputable def periodCount (observation : LinearPeriodObservation) : Real :=
  observation.elapsedTime * observation.frequency / (2 * Real.pi)

def ManyPeriodsAt (observation : LinearPeriodObservation) : Prop :=
  0 < observation.step ∧ 0 < observation.frequency ∧ 1 < observation.minimumPeriods ∧
    observation.minimumPeriods ≤ observation.periodCount

theorem the_reference_period_is_a_period_of_the_actual_linear_oscillator
    (observation : LinearPeriodObservation) (positive : 0 < observation.frequency) (time : Real) :
    Real.cos (observation.frequency * (time + observation.referencePeriod)) =
      Real.cos (observation.frequency * time) := by
  have phase : observation.frequency * (time + observation.referencePeriod) =
      observation.frequency * time + 2 * Real.pi := by
    unfold referencePeriod
    field_simp
  rw [phase, Real.cos_add_two_pi]

theorem a_long_observation_has_the_actual_elapsed_time_bound
    (observation : LinearPeriodObservation) (many : observation.ManyPeriodsAt) :
    0 < observation.referencePeriod ∧
      observation.minimumPeriods * observation.referencePeriod ≤ observation.elapsedTime := by
  refine ⟨div_pos (by positivity) many.2.1, ?_⟩
  have product := (le_div_iff₀ (show (0 : Real) < 2 * Real.pi by positivity)).mp many.2.2.2
  calc
    observation.minimumPeriods * observation.referencePeriod =
        (observation.minimumPeriods * (2 * Real.pi)) / observation.frequency := by
      unfold referencePeriod
      ring
    _ ≤ observation.elapsedTime := (div_le_iff₀ many.2.1).mpr product

noncomputable def changeTimeUnit (observation : LinearPeriodObservation) (scale : Real) : LinearPeriodObservation :=
  { observation with step := scale * observation.step, frequency := observation.frequency / scale }

theorem a_consistent_clock_unit_change_preserves_the_number_of_periods
    (observation : LinearPeriodObservation) (scale : Real) (positive : 0 < scale) :
    (observation.changeTimeUnit scale).periodCount = observation.periodCount := by
  unfold periodCount elapsedTime changeTimeUnit
  field_simp

noncomputable def shortObservation : LinearPeriodObservation where
  step := 1 / 1000000
  cycles := 30000
  frequency := 1
  minimumPeriods := 100

theorem many_computational_cycles_do_not_supply_many_linear_periods :
    10000 ≤ shortObservation.cycles ∧ 0 < shortObservation.step ∧
      shortObservation.elapsedTime = 3 / 100 ∧ ¬shortObservation.ManyPeriodsAt := by
  refine ⟨by norm_num [shortObservation], by norm_num [shortObservation],
    by norm_num [elapsedTime, shortObservation], ?_⟩
  intro many
  have impossible := (a_long_observation_has_the_actual_elapsed_time_bound shortObservation many).2
  norm_num [shortObservation, referencePeriod, elapsedTime] at impossible
  nlinarith [Real.two_le_pi]

end LinearPeriodObservation

structure PositiveMatrixComparison where
  dimension : Nat
  coefficient : Fin dimension → Fin dimension → Real

namespace PositiveMatrixComparison

abbrev Vector (comparison : PositiveMatrixComparison) := Fin comparison.dimension → Real

noncomputable def action (comparison : PositiveMatrixComparison) (vector : comparison.Vector) : comparison.Vector :=
  fun coordinate => ∑ index, comparison.coefficient coordinate index * vector index

noncomputable def direction (comparison : PositiveMatrixComparison) (vector : comparison.Vector) : comparison.Vector :=
  fun coordinate => vector coordinate / ∑ index, vector index

def PositiveAt (comparison : PositiveMatrixComparison) : Prop :=
  0 < comparison.dimension ∧ ∀ coordinate index, 0 < comparison.coefficient coordinate index

def PositiveVectorAt (comparison : PositiveMatrixComparison) (vector : comparison.Vector) : Prop :=
  ∀ coordinate, 0 < vector coordinate

def NormalizedEigenvectorAt (comparison : PositiveMatrixComparison) (eigenvalue : Real)
    (vector : comparison.Vector) : Prop :=
  0 < eigenvalue ∧ comparison.PositiveVectorAt vector ∧ (∑ coordinate, vector coordinate) = 1 ∧
    comparison.action vector = eigenvalue • vector

def DirectionConclusionAt (comparison : PositiveMatrixComparison) : Prop :=
  ∃ eigenvalue vector, comparison.NormalizedEigenvectorAt eigenvalue vector ∧
    (∀ other : comparison.Vector, (∀ coordinate, 0 ≤ other coordinate) → other ≠ 0 →
      (∃ otherValue : Real, comparison.action other = otherValue • other) → comparison.direction other = vector) ∧
    ∀ initial, comparison.PositiveVectorAt initial → ∀ coordinate,
      Tendsto (fun cycles => comparison.direction (comparison.action^[cycles] initial) coordinate) atTop (𝓝 (vector coordinate))

def PerronDirectionInputAt (comparison : PositiveMatrixComparison) : Prop :=
  comparison.PositiveAt → comparison.DirectionConclusionAt

theorem the_imported_positive_matrix_result_supplies_a_normalized_attracting_eigenray
    (comparison : PositiveMatrixComparison) (positive : comparison.PositiveAt)
    (perron : comparison.PerronDirectionInputAt) : comparison.DirectionConclusionAt :=
  perron positive

end PositiveMatrixComparison

namespace PerronCountermodels

open PositiveMatrixComparison

noncomputable abbrev allOnes : PositiveMatrixComparison where
  dimension := 2
  coefficient _ _ := 1

theorem the_matrix_has_strictly_positive_entries : allOnes.PositiveAt := by
  norm_num [PositiveAt, allOnes]

theorem the_positive_matrix_has_computed_iterates (initial : Fin 2 → Real) (cycles : Nat) :
    allOnes.action^[cycles + 1] initial = fun _ => (initial 0 + initial 1) * 2 ^ cycles := by
  induction cycles with
  | zero =>
      ext coordinate
      simp [action, allOnes, Fin.sum_univ_two]
  | succ cycles previous =>
      rw [show cycles.succ + 1 = (cycles + 1).succ by omega, Function.iterate_succ_apply', previous]
      ext coordinate
      simp only [action, allOnes, Fin.sum_univ_two, one_mul, pow_succ]
      ring

theorem the_positive_matrix_has_computed_normalized_directions
    (initial : Fin 2 → Real) (positive : allOnes.PositiveVectorAt initial)
    (cycles : Nat) (coordinate : Fin 2) :
    allOnes.direction (allOnes.action^[cycles + 1] initial) coordinate = 1 / 2 := by
  rw [the_positive_matrix_has_computed_iterates]
  simp only [direction, Fin.sum_univ_two]
  have weight : (initial 0 + initial 1) * (2 : Real) ^ cycles ≠ 0 :=
    (mul_pos (by linarith [positive 0, positive 1]) (by positivity)).ne'
  have sumNonzero : initial 0 + initial 1 ≠ 0 := by linarith [positive 0, positive 1]
  field_simp [sumNonzero]
  ring

theorem the_positive_matrix_directions_actually_converge
    (initial : Fin 2 → Real) (positive : allOnes.PositiveVectorAt initial) (coordinate : Fin 2) :
    Tendsto (fun cycles => allOnes.direction (allOnes.action^[cycles] initial) coordinate) atTop (𝓝 (1 / 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : Nat)] with cycles beyond
  cases cycles with
  | zero => omega
  | succ cycles => exact (the_positive_matrix_has_computed_normalized_directions initial positive cycles coordinate).symm

theorem the_positive_matrix_has_only_one_normalized_nonnegative_eigenvector
    (other : Fin 2 → Real) (nonnegative : ∀ coordinate, 0 ≤ other coordinate)
    (nonzero : other ≠ 0) (eigenvalue : Real) (eigen : allOnes.action other = eigenvalue • other) :
    allOnes.direction other = fun _ => (1 / 2 : Real) := by
  have sumPositive : 0 < other 0 + other 1 := by
    by_contra notPositive
    have zeroFirst : other 0 = 0 := by linarith [nonnegative 0, nonnegative 1]
    have zeroSecond : other 1 = 0 := by linarith [nonnegative 0, nonnegative 1]
    apply nonzero
    ext coordinate
    fin_cases coordinate <;> simp [zeroFirst, zeroSecond]
  have first := congrFun eigen 0
  have second := congrFun eigen 1
  simp only [action, allOnes, Fin.sum_univ_two, one_mul, Pi.smul_apply, smul_eq_mul] at first second
  have valueNonzero : eigenvalue ≠ 0 := by intro zero; rw [zero, zero_mul] at first; linarith
  have equal : other 0 = other 1 := mul_left_cancel₀ valueNonzero (first.symm.trans second)
  have otherNonzero : other 1 ≠ 0 := by intro zero; rw [equal, zero] at sumPositive; norm_num at sumPositive
  ext coordinate
  have same : other coordinate = other 1 := by fin_cases coordinate; exact equal; rfl
  simp only [direction, Fin.sum_univ_two]
  change other coordinate / (other 0 + other 1) = 1 / 2
  rw [same, equal]
  field_simp [otherNonzero]
  norm_num

theorem the_positive_matrix_comparison_is_fully_inhabited : allOnes.DirectionConclusionAt := by
  refine ⟨2, (fun _ => (1 / 2 : Real)), ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, by norm_num [allOnes], ?_⟩
    · intro coordinate
      fin_cases coordinate <;> norm_num
    · ext coordinate
      fin_cases coordinate <;> norm_num [action, allOnes, Fin.sum_univ_two]
  · rintro other nonnegative nonzero ⟨eigenvalue, eigen⟩
    exact the_positive_matrix_has_only_one_normalized_nonnegative_eigenvector other nonnegative nonzero eigenvalue eigen
  · intro initial positive coordinate
    exact the_positive_matrix_directions_actually_converge initial positive coordinate

theorem positive_eigenvectors_are_unique_only_after_normalization :
    allOnes.PositiveAt ∧
      allOnes.action (fun _ => 1) = (2 : Real) • (fun _ : Fin 2 => (1 : Real)) ∧
      allOnes.action (fun _ => 2) = (2 : Real) • (fun _ : Fin 2 => (2 : Real)) ∧
      allOnes.direction (fun _ => 1) = allOnes.direction (fun _ => 2) ∧
      (fun _ : Fin 2 => (1 : Real)) ≠ (fun _ => 2) := by
  refine ⟨the_matrix_has_strictly_positive_entries, ?_, ?_, ?_, ?_⟩
  · ext coordinate; fin_cases coordinate <;> norm_num [action, allOnes, Fin.sum_univ_two]
  · ext coordinate; fin_cases coordinate <;> norm_num [action, allOnes, Fin.sum_univ_two]
  · ext coordinate; fin_cases coordinate <;> norm_num [direction, allOnes, Fin.sum_univ_two]
  · intro equal
    have coordinate := congrFun equal 0
    norm_num at coordinate

theorem normalized_direction_convergence_does_not_supply_a_finite_vector_limit :
    allOnes.PositiveAt ∧ allOnes.DirectionConclusionAt ∧
      (∀ coordinate : Fin 2,
        Tendsto (fun cycles => allOnes.direction (allOnes.action^[cycles] ![1, 2]) coordinate) atTop (𝓝 (1 / 2))) ∧
      ¬∃ value : Real, Tendsto (fun cycles => allOnes.action^[cycles + 1] ![1, 2] 0) atTop (𝓝 value) := by
  refine ⟨the_matrix_has_strictly_positive_entries, the_positive_matrix_comparison_is_fully_inhabited, ?_, ?_⟩
  · intro coordinate
    apply the_positive_matrix_directions_actually_converge
    intro index
    fin_cases index <;> norm_num
  · have unbounded : Tendsto (fun cycles => allOnes.action^[cycles + 1] ![1, 2] 0) atTop atTop := by
      simp only [the_positive_matrix_has_computed_iterates, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : Real) < 2)).const_mul_atTop (by norm_num)
    rintro ⟨value, converges⟩
    exact not_tendsto_nhds_of_tendsto_atTop unbounded value converges

end PerronCountermodels
end

namespace QuasiState

open Finset Filter
open scoped Topology Classical

abbrev Vector (dimension : Nat) := Fin dimension → Real

/-- A cone is a nonzero region invariant under positive real rescaling.
No probability measure or angular averaging is supplied by this definition. -/
def IsDirectionConeAt {dimension : Nat} (cone : Set (Vector dimension)) : Prop :=
  (0 : Vector dimension) ∉ cone ∧
    ∀ vector (scale : Real), 0 < scale → (scale • vector ∈ cone ↔ vector ∈ cone)

noncomputable def occupationAverage {State : Type} (step : State → State)
    (cone : Set State) (initial : State) (cycles : Nat) : Real :=
  (∑ sample ∈ range cycles, if step^[sample + 1] initial ∈ cone then (1 : Real) else 0) / cycles

structure QuadraticModel where
  dimension : Nat
  linearCoefficient : Fin dimension → Fin dimension → Real
  quadraticCoefficient : Fin dimension → Fin dimension → Fin dimension → Real
  domain : Set (Vector dimension)
  relativeBound : Real

namespace QuadraticModel

noncomputable def linearImage (model : QuadraticModel) (vector : Vector model.dimension) :
    Vector model.dimension :=
  fun coordinate => ∑ index, model.linearCoefficient coordinate index * vector index

noncomputable def quadraticImage (model : QuadraticModel) (vector : Vector model.dimension) :
    Vector model.dimension :=
  fun coordinate => ∑ first, ∑ second,
    model.quadraticCoefficient coordinate first second * vector first * vector second

noncomputable def step (model : QuadraticModel) (vector : Vector model.dimension) :
    Vector model.dimension := model.linearImage vector + model.quadraticImage vector

def dynamics (model : QuadraticModel) :
    PhysicsLogic.Paradigm.Dynamics.Dynamics (Vector model.dimension) Nat where
  evolves cycles initial final := final = model.step^[cycles] initial

theorem the_actual_quadratic_iterates_have_total_deterministic_evolution
    (model : QuadraticModel) : model.dynamics.TotalDeterministicEvolution :=
  ⟨fun cycles initial => ⟨model.step^[cycles] initial, rfl⟩,
    fun _ _ _ _ first second => first.trans second.symm⟩

theorem the_public_dynamics_interface_gives_unique_quadratic_evolution
    (model : QuadraticModel) (cycles : Nat) (initial : Vector model.dimension) :
    model.dynamics.UniqueForwardEvolutionAt cycles initial :=
  PhysicsLogic.Paradigm.Dynamics.total_deterministic_evolution_is_unique_everywhere model.dynamics
    model.the_actual_quadratic_iterates_have_total_deterministic_evolution cycles initial

noncomputable def size {dimension : Nat} (vector : Vector dimension) : Real :=
  ∑ coordinate, |vector coordinate|

def ForwardDomainAt (model : QuadraticModel) : Prop :=
  model.domain.Nonempty ∧ ∀ vector ∈ model.domain, vector ≠ 0 ∧ model.step vector ∈ model.domain

def ApproximatelyLinearAt (model : QuadraticModel) : Prop :=
  0 ≤ model.relativeBound ∧ model.relativeBound < 1 ∧
    ∀ vector ∈ model.domain,
      size (model.quadraticImage vector) ≤ model.relativeBound * size (model.linearImage vector)

def GenuinelyNonlinearAt (model : QuadraticModel) : Prop :=
  ∃ first ∈ model.domain, ∃ second ∈ model.domain, first + second ∈ model.domain ∧
    model.step (first + second) ≠ model.step first + model.step second

def SetupAt (model : QuadraticModel) : Prop :=
  0 < model.dimension ∧ model.ForwardDomainAt ∧ model.ApproximatelyLinearAt ∧ model.GenuinelyNonlinearAt

/-- The general proposal quantifies over every initial vector with defined
directions along its entire orbit, not just the chosen nearlinear regime. -/
def nonvanishingOrbitDomain (model : QuadraticModel) : Set (Vector model.dimension) :=
  {initial | ∀ cycles : Nat, model.step^[cycles] initial ≠ 0}

def FiniteValuesForEachConeOn (model : QuadraticModel) (domain : Set (Vector model.dimension)) : Prop :=
  ∀ cone, IsDirectionConeAt cone → ∃ values : Finset Real,
    ∀ initial ∈ domain, ∃ value ∈ values,
      Tendsto (occupationAverage model.step cone initial) atTop (𝓝 value)

def UniformFiniteDirectionClassesOn (model : QuadraticModel) (domain : Set (Vector model.dimension)) : Prop :=
  ∃ count : Nat, 0 < count ∧ ∃ classOf : Vector model.dimension → Fin count,
    (∀ vector ∈ domain, ∀ scale : Real, 0 < scale → scale • vector ∈ domain →
      classOf (scale • vector) = classOf vector) ∧
    (∀ label, ∃ vector ∈ domain, classOf vector = label) ∧
    ∃ values : Fin count → Set (Vector model.dimension) → Real,
      ∀ initial ∈ domain, ∀ cone, IsDirectionConeAt cone →
        Tendsto (occupationAverage model.step cone initial) atTop (𝓝 (values (classOf initial) cone))

abbrev FiniteValuesForEachConeAt (model : QuadraticModel) : Prop := model.FiniteValuesForEachConeOn model.domain
abbrev UniformFiniteDirectionClassesAt (model : QuadraticModel) : Prop := model.UniformFiniteDirectionClassesOn model.domain

theorem uniform_finite_direction_classes_supply_conewise_finite_limits
    (model : QuadraticModel) (domain : Set (Vector model.dimension))
    (partition : model.UniformFiniteDirectionClassesOn domain) : model.FiniteValuesForEachConeOn domain := by
  classical
  obtain ⟨count, _positive, classOf, _rays, _inhabited, values, limits⟩ := partition
  intro cone coneLaw
  refine ⟨univ.image (fun label => values label cone), ?_⟩
  intro initial inside
  exact ⟨values (classOf initial) cone, mem_image.mpr ⟨classOf initial, mem_univ _, rfl⟩,
    limits initial inside cone coneLaw⟩

theorem the_actual_iterates_remain_in_the_declared_nonzero_domain
    (model : QuadraticModel) (forward : model.ForwardDomainAt)
    (initial : Vector model.dimension) (inside : initial ∈ model.domain) (cycles : Nat) :
    model.step^[cycles] initial ∈ model.domain ∧ model.step^[cycles] initial ≠ 0 := by
  have stays : ∀ cycles : Nat, model.step^[cycles] initial ∈ model.domain := by
    intro cycles
    induction cycles with
    | zero => exact inside
    | succ cycles previous =>
        rw [Function.iterate_succ_apply']
        exact (forward.2 _ previous).2
  exact ⟨stays cycles, (forward.2 _ (stays cycles)).1⟩

def PreservesDirectionsAt (model : QuadraticModel) : Prop :=
  ∀ vector ∈ model.domain, ∃ scale : Real, 0 < scale ∧ model.step vector = scale • vector

theorem direction_preserving_iterates_keep_actual_cone_membership
    (model : QuadraticModel) (forward : model.ForwardDomainAt)
    (rays : model.PreservesDirectionsAt) (initial : Vector model.dimension)
    (inside : initial ∈ model.domain) (cone : Set (Vector model.dimension))
    (coneLaw : IsDirectionConeAt cone) (cycles : Nat) :
    model.step^[cycles] initial ∈ cone ↔ initial ∈ cone := by
  induction cycles with
  | zero => rfl
  | succ cycles previous =>
      obtain ⟨scale, positive, scaled⟩ := rays _
        (model.the_actual_iterates_remain_in_the_declared_nonzero_domain forward initial inside cycles).1
      rw [Function.iterate_succ_apply', scaled, coneLaw.2 _ scale positive, previous]

theorem direction_preserving_orbits_have_computed_occupation_fractions
    (model : QuadraticModel) (forward : model.ForwardDomainAt)
    (rays : model.PreservesDirectionsAt) (initial : Vector model.dimension)
    (inside : initial ∈ model.domain) (cone : Set (Vector model.dimension))
    (coneLaw : IsDirectionConeAt cone) (cycles : Nat) (positive : 0 < cycles) :
    occupationAverage model.step cone initial cycles = if initial ∈ cone then 1 else 0 := by
  classical
  unfold occupationAverage
  have same : (∑ sample ∈ range cycles, if model.step^[sample + 1] initial ∈ cone then (1 : Real) else 0) =
      ∑ _sample ∈ range cycles, if initial ∈ cone then (1 : Real) else 0 := by
    apply sum_congr rfl
    intro sample _
    rw [model.direction_preserving_iterates_keep_actual_cone_membership forward rays initial inside cone coneLaw]
  rw [same]
  have nonzero : (cycles : Real) ≠ 0 := by exact_mod_cast positive.ne'
  by_cases member : initial ∈ cone <;> simp [member, nonzero]

theorem direction_preserving_orbits_have_actual_zero_or_one_limits
    (model : QuadraticModel) (forward : model.ForwardDomainAt)
    (rays : model.PreservesDirectionsAt) (initial : Vector model.dimension)
    (inside : initial ∈ model.domain) (cone : Set (Vector model.dimension))
    (coneLaw : IsDirectionConeAt cone) :
    Tendsto (occupationAverage model.step cone initial) atTop (𝓝 (if initial ∈ cone then 1 else 0)) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : Nat)] with cycles positive
  exact (model.direction_preserving_orbits_have_computed_occupation_fractions
    forward rays initial inside cone coneLaw cycles positive).symm

theorem direction_preserving_dynamics_supply_conewise_finite_limits
    (model : QuadraticModel) (forward : model.ForwardDomainAt)
    (rays : model.PreservesDirectionsAt) : model.FiniteValuesForEachConeAt := by
  classical
  intro cone coneLaw
  refine ⟨{0, 1}, ?_⟩
  intro initial inside
  refine ⟨if initial ∈ cone then 1 else 0, ?_,
    model.direction_preserving_orbits_have_actual_zero_or_one_limits forward rays initial inside cone coneLaw⟩
  split_ifs <;> simp

end QuadraticModel

namespace Countermodels

open QuadraticModel

/-- A planar diagnostic, not an FPU return map: a weak quadratic radial
correction preserves a bounded wedge and a continuum of distinct directions.
Its linear part is not the strictly positive matrix in the separate analogy. -/
noncomputable abbrev radialQuadratic : QuadraticModel where
  dimension := 2
  linearCoefficient coordinate index := if coordinate = index then 17 / 16 else 0
  quadraticCoefficient coordinate first second := if first = 0 ∧ second = coordinate then -(1 / 16) else 0
  domain := {vector | 0 < vector 0 ∧ vector 0 ≤ 1 ∧ 0 ≤ vector 1 ∧ vector 1 ≤ vector 0}
  relativeBound := 1 / 8

theorem the_radial_quadratic_map_has_computed_coordinate_action (vector : Vector 2) :
    radialQuadratic.linearImage vector = (17 / 16 : Real) • vector ∧
      radialQuadratic.quadraticImage vector = (-(1 / 16 : Real) * vector 0) • vector ∧
        radialQuadratic.step vector = (17 / 16 - vector 0 / 16) • vector := by
  have linear : radialQuadratic.linearImage vector = (17 / 16 : Real) • vector := by
    ext coordinate
    fin_cases coordinate <;> simp [linearImage, radialQuadratic]
  have quadratic : radialQuadratic.quadraticImage vector = (-(1 / 16 : Real) * vector 0) • vector := by
    ext coordinate
    fin_cases coordinate <;> simp [quadraticImage, radialQuadratic, Fin.sum_univ_two]
  refine ⟨linear, quadratic, ?_⟩
  rw [step, linear, quadratic]
  ext coordinate
  change (17 / 16 : Real) * vector coordinate + (-(1 / 16 : Real) * vector 0) * vector coordinate =
    (17 / 16 - vector 0 / 16) * vector coordinate
  ring

theorem the_radial_quadratic_map_preserves_an_inhabited_nonzero_domain : radialQuadratic.ForwardDomainAt := by
  refine ⟨⟨![1, 0], by norm_num [radialQuadratic]⟩, ?_⟩
  intro vector inside
  change 0 < vector 0 ∧ vector 0 ≤ 1 ∧ 0 ≤ vector 1 ∧ vector 1 ≤ vector 0 at inside
  have factor : 0 < 17 / 16 - vector 0 / 16 := by linarith [inside.2.1]
  refine ⟨?_, ?_⟩
  · intro zero
    have impossible := congrFun zero 0
    change vector 0 = 0 at impossible
    linarith [inside.1]
  · rw [(the_radial_quadratic_map_has_computed_coordinate_action vector).2.2]
    change 0 < (17 / 16 - vector 0 / 16) * vector 0 ∧
      (17 / 16 - vector 0 / 16) * vector 0 ≤ 1 ∧
      0 ≤ (17 / 16 - vector 0 / 16) * vector 1 ∧
      (17 / 16 - vector 0 / 16) * vector 1 ≤ (17 / 16 - vector 0 / 16) * vector 0
    refine ⟨mul_pos factor inside.1, ?_, mul_nonneg factor.le inside.2.2.1, ?_⟩
    · nlinarith [mul_nonneg (show 0 ≤ 1 - vector 0 by linarith [inside.2.1])
        (show 0 ≤ 1 - vector 0 / 16 by linarith [inside.2.1])]
    · nlinarith [mul_nonneg factor.le (show 0 ≤ vector 0 - vector 1 by linarith [inside.2.2.2])]

theorem the_radial_quadratic_remainder_is_uniformly_small : radialQuadratic.ApproximatelyLinearAt := by
  refine ⟨by norm_num [radialQuadratic], by norm_num [radialQuadratic], ?_⟩
  intro vector inside
  change 0 < vector 0 ∧ vector 0 ≤ 1 ∧ 0 ≤ vector 1 ∧ vector 1 ≤ vector 0 at inside
  rw [(the_radial_quadratic_map_has_computed_coordinate_action vector).1,
    (the_radial_quadratic_map_has_computed_coordinate_action vector).2.1]
  simp only [size, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  change |-(1 / 16 : Real) * vector 0 * vector 0| + |-(1 / 16 : Real) * vector 0 * vector 1| ≤
    (1 / 8 : Real) * (|(17 / 16 : Real) * vector 0| + |(17 / 16 : Real) * vector 1|)
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (vector 0)]),
    abs_of_nonpos (by nlinarith [mul_nonneg inside.1.le inside.2.2.1]),
    abs_of_nonneg (mul_nonneg (by norm_num) inside.1.le),
    abs_of_nonneg (mul_nonneg (by norm_num) inside.2.2.1)]
  nlinarith [mul_nonneg (show 0 ≤ 1 - vector 0 by linarith [inside.2.1])
    (show 0 ≤ vector 0 + vector 1 by linarith [inside.1, inside.2.2.1])]

theorem the_radial_quadratic_map_is_genuinely_nonlinear_on_its_domain : radialQuadratic.GenuinelyNonlinearAt := by
  refine ⟨![1 / 4, 0], by norm_num [radialQuadratic], ![1 / 4, 0], by norm_num [radialQuadratic], ?_, ?_⟩
  · norm_num [radialQuadratic]
  · intro additive
    have coordinate := congrFun additive 0
    simp only [(the_radial_quadratic_map_has_computed_coordinate_action _).2.2,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.cons_val_zero] at coordinate
    norm_num at coordinate

theorem the_radial_quadratic_dynamics_realizes_the_actual_nearlinear_setup : radialQuadratic.SetupAt :=
  ⟨by norm_num [radialQuadratic], the_radial_quadratic_map_preserves_an_inhabited_nonzero_domain,
    the_radial_quadratic_remainder_is_uniformly_small,
    the_radial_quadratic_map_is_genuinely_nonlinear_on_its_domain⟩

theorem the_radial_quadratic_dynamics_preserves_directions : radialQuadratic.PreservesDirectionsAt := by
  intro vector inside
  refine ⟨17 / 16 - vector 0 / 16, ?_, (the_radial_quadratic_map_has_computed_coordinate_action vector).2.2⟩
  change 0 < vector 0 ∧ vector 0 ≤ 1 ∧ 0 ≤ vector 1 ∧ vector 1 ≤ vector 0 at inside
  linarith [inside.2.1]

theorem the_radial_quadratic_dynamics_has_only_zero_or_one_cone_limits :
    radialQuadratic.FiniteValuesForEachConeAt :=
  radialQuadratic.direction_preserving_dynamics_supply_conewise_finite_limits
    the_radial_quadratic_map_preserves_an_inhabited_nonzero_domain
    the_radial_quadratic_dynamics_preserves_directions

def slopeCone (slope : Real) : Set (Vector 2) :=
  {vector | 0 < vector 0 ∧ slope * vector 0 < vector 1}

theorem slope_regions_are_actual_direction_cones (slope : Real) : IsDirectionConeAt (slopeCone slope) := by
  refine ⟨by simp [slopeCone], ?_⟩
  intro vector scale positive
  change (0 < scale * vector 0 ∧ slope * (scale * vector 0) < scale * vector 1) ↔
    (0 < vector 0 ∧ slope * vector 0 < vector 1)
  constructor
  · rintro ⟨first, second⟩
    constructor
    · nlinarith
    · have normalized : scale * (vector 1 - slope * vector 0) > 0 := by nlinarith
      nlinarith
  · rintro ⟨first, second⟩
    refine ⟨mul_pos positive first, ?_⟩
    nlinarith [mul_pos positive (show 0 < vector 1 - slope * vector 0 by linarith)]

def slopePoint (slope : Real) : Vector 2 := ![1, slope]

theorem the_unit_segment_has_actual_admissible_direction_representatives
    (slope : Real) (lower : 0 ≤ slope) (upper : slope ≤ 1) : slopePoint slope ∈ radialQuadratic.domain := by
  change 0 < (1 : Real) ∧ (1 : Real) ≤ 1 ∧ 0 ≤ slope ∧ slope ≤ 1
  exact ⟨by norm_num, le_refl _, lower, upper⟩

theorem a_domain_containing_the_unit_segment_has_no_uniform_finite_direction_partition
    (domain : Set (Vector 2))
    (contains : ∀ slope, 0 ≤ slope → slope ≤ 1 → slopePoint slope ∈ domain) :
    ¬radialQuadratic.UniformFiniteDirectionClassesOn domain := by
  classical
  rintro ⟨count, _positive, classOf, _rayLaw, _inhabited, values, limits⟩
  have separated (first second : Real) (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
      (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) (strict : first < second) :
      classOf (slopePoint first) ≠ classOf (slopePoint second) := by
    intro equal
    have firstDomain := the_unit_segment_has_actual_admissible_direction_representatives first firstLower firstUpper
    have secondDomain := the_unit_segment_has_actual_admissible_direction_representatives second secondLower secondUpper
    have coneLaw := slope_regions_are_actual_direction_cones first
    have firstLimit := radialQuadratic.direction_preserving_orbits_have_actual_zero_or_one_limits
      the_radial_quadratic_map_preserves_an_inhabited_nonzero_domain the_radial_quadratic_dynamics_preserves_directions
      (slopePoint first) firstDomain (slopeCone first) coneLaw
    have secondLimit := radialQuadratic.direction_preserving_orbits_have_actual_zero_or_one_limits
      the_radial_quadratic_map_preserves_an_inhabited_nonzero_domain the_radial_quadratic_dynamics_preserves_directions
      (slopePoint second) secondDomain (slopeCone first) coneLaw
    simp only [slopeCone, slopePoint, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, lt_self_iff_false, and_false, if_false] at firstLimit
    simp only [slopeCone, slopePoint, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, strict, and_true, show (0 : Real) < 1 by norm_num, if_true] at secondLimit
    have zero := tendsto_nhds_unique (limits _ (contains first firstLower firstUpper) _ coneLaw) firstLimit
    have one := tendsto_nhds_unique (limits _ (contains second secondLower secondUpper) _ coneLaw) secondLimit
    rw [equal] at zero
    linarith
  let direction (index : Fin (count + 1)) : Real := (index : Real) / (count + 1 : Nat)
  have denominator : (0 : Real) < (count + 1 : Nat) := by exact_mod_cast Nat.succ_pos count
  have lower (index : Fin (count + 1)) : 0 ≤ direction index := by dsimp [direction]; positivity
  have upper (index : Fin (count + 1)) : direction index ≤ 1 := by
    apply (div_le_one denominator).mpr
    exact_mod_cast index.isLt.le
  have strict {first second : Fin (count + 1)} (ordered : first < second) : direction first < direction second := by
    apply (div_lt_div_iff_of_pos_right denominator).mpr
    exact_mod_cast ordered
  have injective : Function.Injective (fun index : Fin (count + 1) => classOf (slopePoint (direction index))) := by
    intro first second equal
    by_contra different
    rcases lt_or_gt_of_ne different with ordered | ordered
    · exact separated _ _ (lower first) (upper first) (lower second) (upper second) (strict ordered) equal
    · exact separated _ _ (lower second) (upper second) (lower first) (upper first) (strict ordered) equal.symm
  have impossible := Fintype.card_le_of_injective _ injective
  simp only [Fintype.card_fin] at impossible
  omega

theorem the_radial_quadratic_dynamics_has_no_uniform_finite_direction_partition :
    ¬radialQuadratic.UniformFiniteDirectionClassesAt :=
  a_domain_containing_the_unit_segment_has_no_uniform_finite_direction_partition
    radialQuadratic.domain the_unit_segment_has_actual_admissible_direction_representatives

theorem conewise_finite_limits_do_not_supply_one_finite_partition_for_all_cones :
    radialQuadratic.SetupAt ∧ radialQuadratic.FiniteValuesForEachConeAt ∧
      ¬radialQuadratic.UniformFiniteDirectionClassesAt :=
  ⟨the_radial_quadratic_dynamics_realizes_the_actual_nearlinear_setup,
    the_radial_quadratic_dynamics_has_only_zero_or_one_cone_limits,
    the_radial_quadratic_dynamics_has_no_uniform_finite_direction_partition⟩

theorem the_radial_quadratic_image_has_a_bounded_first_coordinate (vector : Vector 2) :
    radialQuadratic.step vector 0 < 17 := by
  rw [(the_radial_quadratic_map_has_computed_coordinate_action vector).2.2]
  change (17 / 16 - vector 0 / 16) * vector 0 < 17
  nlinarith [sq_nonneg (vector 0 - 17 / 2)]

theorem every_radial_quadratic_orbit_keeps_its_direction_after_the_first_step
    (initial : Vector 2) (cone : Set (Vector 2)) (coneLaw : IsDirectionConeAt cone) (cycles : Nat) :
    radialQuadratic.step^[cycles + 1] initial ∈ cone ↔ radialQuadratic.step initial ∈ cone := by
  induction cycles with
  | zero => simp
  | succ cycles previous =>
      have bounded : (radialQuadratic.step^[cycles + 1] initial) 0 < 17 := by
        rw [Function.iterate_succ_apply']
        exact the_radial_quadratic_image_has_a_bounded_first_coordinate _
      have factor : 0 < 17 / 16 - (radialQuadratic.step^[cycles + 1] initial) 0 / 16 := by linarith
      rw [show cycles.succ + 1 = (cycles + 1).succ by omega, Function.iterate_succ_apply',
        (the_radial_quadratic_map_has_computed_coordinate_action _).2.2, coneLaw.2 _ _ factor, previous]

theorem all_radial_quadratic_occupation_fractions_are_computed_after_the_first_step
    (initial : Vector 2) (cone : Set (Vector 2)) (coneLaw : IsDirectionConeAt cone)
    (cycles : Nat) (positive : 0 < cycles) :
    occupationAverage radialQuadratic.step cone initial cycles = if radialQuadratic.step initial ∈ cone then 1 else 0 := by
  unfold occupationAverage
  have same : (∑ sample ∈ range cycles, if radialQuadratic.step^[sample + 1] initial ∈ cone then (1 : Real) else 0) =
      ∑ _sample ∈ range cycles, if radialQuadratic.step initial ∈ cone then (1 : Real) else 0 := by
    apply sum_congr rfl
    intro sample _
    rw [every_radial_quadratic_orbit_keeps_its_direction_after_the_first_step initial cone coneLaw]
  rw [same]
  have nonzero : (cycles : Real) ≠ 0 := by exact_mod_cast positive.ne'
  by_cases member : radialQuadratic.step initial ∈ cone <;> simp [member, nonzero]

theorem the_radial_quadratic_conewise_limits_exist_for_all_nonvanishing_initial_orbits :
    radialQuadratic.FiniteValuesForEachConeOn radialQuadratic.nonvanishingOrbitDomain := by
  intro cone coneLaw
  refine ⟨{0, 1}, ?_⟩
  intro initial _nonvanishing
  refine ⟨if radialQuadratic.step initial ∈ cone then 1 else 0, ?_, ?_⟩
  · split_ifs <;> simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : Nat)] with cycles positive
    exact (all_radial_quadratic_occupation_fractions_are_computed_after_the_first_step
      initial cone coneLaw cycles positive).symm

theorem the_radial_quadratic_dynamics_has_no_finite_partition_of_all_initial_directions :
    ¬radialQuadratic.UniformFiniteDirectionClassesOn radialQuadratic.nonvanishingOrbitDomain := by
  apply a_domain_containing_the_unit_segment_has_no_uniform_finite_direction_partition
  intro slope lower upper cycles
  exact (radialQuadratic.the_actual_iterates_remain_in_the_declared_nonzero_domain
    the_radial_quadratic_map_preserves_an_inhabited_nonzero_domain (slopePoint slope)
    (the_unit_segment_has_actual_admissible_direction_representatives slope lower upper) cycles).2

theorem the_all_initial_direction_quantifiers_are_not_equivalent_even_for_weak_quadratic_dynamics :
    radialQuadratic.SetupAt ∧
      radialQuadratic.FiniteValuesForEachConeOn radialQuadratic.nonvanishingOrbitDomain ∧
        ¬radialQuadratic.UniformFiniteDirectionClassesOn radialQuadratic.nonvanishingOrbitDomain :=
  ⟨the_radial_quadratic_dynamics_realizes_the_actual_nearlinear_setup,
    the_radial_quadratic_conewise_limits_exist_for_all_nonvanishing_initial_orbits,
    the_radial_quadratic_dynamics_has_no_finite_partition_of_all_initial_directions⟩

theorem infinitely_many_direction_classes_do_not_require_indeterministic_evolution :
    (∀ cycles initial, radialQuadratic.dynamics.UniqueForwardEvolutionAt cycles initial) ∧
      radialQuadratic.FiniteValuesForEachConeOn radialQuadratic.nonvanishingOrbitDomain ∧
        ¬radialQuadratic.UniformFiniteDirectionClassesOn radialQuadratic.nonvanishingOrbitDomain :=
  ⟨radialQuadratic.the_public_dynamics_interface_gives_unique_quadratic_evolution,
    the_radial_quadratic_conewise_limits_exist_for_all_nonvanishing_initial_orbits,
    the_radial_quadratic_dynamics_has_no_finite_partition_of_all_initial_directions⟩

end Countermodels
end QuasiState


structure NonlinearChainFramework (T : FPUTypes) where
  selectedSystem : T.System
  quadraticPureModeRun : T.Run
  cubicRun : T.Run
  brokenLinearRun : T.Run
  initialTime : T.Time
  reportedReturnTime : T.Time
  firstMode : T.Mode
  secondMode : T.Mode
  thirdMode : T.Mode
  modalEnergyFormulaReadout :
    ModalEnergyFormulaReadout T.Run T.State T.Mode
  observationWindow : T.Run → ModalObservationWindow
  activeModeIndices : T.Run → Finset Nat
  plottedModeIndices : T.Run → Finset Nat
  modeIndex : T.Mode → Nat
  cycleTime : T.Run → Nat → T.Time
  linearControl : T.Run → Option LinearModeControl
  energyDriftToleranceValue : T.Run → Real
  numericalCountConvention : T.Run → HamiltonianEnergy.CountConvention
  linearEnergyEvaluationErrorValueAt : T.Run → Nat → Real
  nonlinearEnergyEvaluationErrorValueAt : T.Run → Nat → Real
  maximumInitialBondStretchValue : T.Run → Real
  relativeNonlinearityBoundValue : T.Run → Real
  reportedEffectiveNValue : T.Run → Nat
  modalToPhysicalEnergyScaleValue : T.Run → Real
  linearReferenceModeIndex : T.Run → Nat
  minimumObservedLinearPeriods : T.Run → Real
  linearComparison : PositiveMatrixComparison
  quasiStateModel : QuasiState.QuadraticModel

  stateAt : T.Run → T.Time → T.State
  numericalParticleDisplacementValueAt : T.Run → Nat → Nat → Real
  numericalParticleVelocityValueAt : T.Run → Nat → Nat → Real
  particleDisplacementValueAt : T.Run → Nat → ℝ → ℝ
  indexedModeAmplitudeValueAt : T.Run → Nat → ℝ → ℝ
  indexedModeVelocityValueAt : T.Run → Nat → ℝ → ℝ
  indexedParticleEnergyValueAt : T.Run → Nat → ℝ → ℝ
  indexedModeEnergyValueAt : T.Run → Nat → ℝ → ℝ
  modalEnergyValueAt : T.Mode → T.State → Real
  reportedModalEnergyTotalValueAt : T.Run → ℝ → Real
  reportedTotalEnergyValueAt : T.Run → ℝ → Real
  omittedNonlinearPotentialEnergyValueAt : T.Run → ℝ → Real
  quadraticForceCoefficientValue : T.Run → ℝ
  cubicForceCoefficientValue : T.Run → Real
  brokenLinearThresholdValue : T.Run → Real
  brokenLinearSlopeIncrementValue : T.Run → Real
  integrationTimeStepValue : T.Run → Real
  reportedApproximateCycleCountValue : T.Run → Nat
  plottedModeCountValue : T.Run → Nat
  higherModeEnergyBoundValue : T.Run → Real
  evolves : T.Time → T.State → T.State → Prop
  positiveTime : T.Time → Prop
  forceKind : T.Run → ForceKind
  particleCount : T.Run → Nat

  finiteOneDimensionalChain : T.System → Prop
  fixedEndpoints : T.System → Prop
  nearestNeighborForces : T.System → Prop
  primarilyLinearDynamics : T.System → Prop
  nonlinearPerturbationPresent : T.Run → Prop

  finiteDifferenceEvolutionUsed : T.Run → Prop
  displacementEvolvedInParticleCoordinates : T.Run → Prop
  periodicallyFourierAnalyzed : T.Run → Prop
  nonlinearPotentialContributionNeglectedInModalEnergy : T.Run → Prop
  numericallyReliableForReportedModalObservables : T.Run → Prop

  mixingObservedOverRun : T.Run → Prop
  rapidThermalizationObservedOverRun : T.Run → Prop

  exactContinuousTrajectoryEstablished : T.Run → Prop
  exactFullStateRecurrenceEstablished : T.Run → Prop
  eventualEquipartitionExcluded : T.Run → Prop
  ergodicityDisproved : T.Run → Prop
  universalRapidThermalizationExcluded : T.System → Prop


namespace NonlinearChainFramework

variable {T : FPUTypes}

/-! ## Printed quadratic-chain equation -/

/-- Velocity of the selected particle displacement as a function of the
report's continuous time variable. -/
noncomputable def particleVelocityValueAt
    (framework : NonlinearChainFramework T)
    (run : T.Run) (particle : Nat) (time : ℝ) : ℝ :=
  deriv (framework.particleDisplacementValueAt run particle) time

/-- Acceleration appearing on the left side of FPU equation (1). -/
noncomputable def particleAccelerationValueAt
    (framework : NonlinearChainFramework T)
    (run : T.Run) (particle : Nat) (time : ℝ) : ℝ :=
  deriv
    (fun time' => framework.particleVelocityValueAt run particle time')
    time

/-- Regularity required for the printed double-dot displacement to denote an
actual second time derivative for every interior particle. -/
def QuadraticChainTimeRegularityAt
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  ∀ particle time,
    1 ≤ particle →
      particle ≤ framework.particleCount run →
        DifferentiableAt ℝ
            (framework.particleDisplacementValueAt run particle) time ∧
          DifferentiableAt ℝ
            (fun time' =>
              framework.particleVelocityValueAt run particle time') time

/-- The chosen interior-count convention places fixed endpoints at 0 and
N+1. The report does not print these endpoint indices; compatibility with
the literal sine denominator N is a separate coordinate obligation. -/
def FixedEndpointDisplacementFormulaAt
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  ∀ time,
    framework.particleDisplacementValueAt run 0 time = 0 ∧
      framework.particleDisplacementValueAt run
        (framework.particleCount run + 1) time = 0

/-- Reprint p. 979, equation (1): the quadratic nearest-neighbor chain obeys
x_i'' = (x_{i+1} + x_{i-1} - 2 x_i) +
alpha ((x_{i+1} - x_i)^2 - (x_i - x_{i-1})^2) for the selected finite
interior particles. This states the simulated dynamical law, not a numerical
solution or a recurrence claim. -/
def EquationOneQuadraticChainFormulaAt
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.forceKind run = .quadratic ∧
    0 < framework.particleCount run ∧
      framework.particleCount run ≤ 64 ∧
        framework.QuadraticChainTimeRegularityAt run ∧
          framework.FixedEndpointDisplacementFormulaAt run ∧
            ∀ particle time,
              1 ≤ particle →
                particle ≤ framework.particleCount run →
                  framework.particleAccelerationValueAt run particle time =
                    (framework.particleDisplacementValueAt run
                        (particle + 1) time +
                      framework.particleDisplacementValueAt run
                        (particle - 1) time -
                      2 * framework.particleDisplacementValueAt run
                        particle time) +
                      framework.quadraticForceCoefficientValue run *
                        ((framework.particleDisplacementValueAt run
                              (particle + 1) time -
                            framework.particleDisplacementValueAt run
                              particle time) ^ 2 -
                          (framework.particleDisplacementValueAt run
                              particle time -
                            framework.particleDisplacementValueAt run
                              (particle - 1) time) ^ 2)

def toEvolutionReturnContext
    (framework : NonlinearChainFramework T) :
    EvolutionReturnContext T.State T.Time where
  evolves := framework.evolves
  positiveTime := framework.positiveTime

def SelectedRun
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  run = framework.quadraticPureModeRun ∨
    run = framework.cubicRun ∨
      run = framework.brokenLinearRun

noncomputable section

/-- Numerical modal coordinates and velocities sampled at the actual cycle
clock. Their Fourier interpretation remains an explicit calculation input;
they are not identified with the exact continuous solution of equation (1). -/
def modalHistory (framework : NonlinearChainFramework T) (run : T.Run) : ModalHistory where
  activeModes := framework.activeModeIndices run
  sineDenominator := framework.particleCount run
  phase := fun cycle mode =>
    let time := IntegrationClock.elapsedTime (framework.integrationTimeStepValue run) cycle
    (framework.indexedModeAmplitudeValueAt run mode time,
      framework.indexedModeVelocityValueAt run mode time)

/-- Reported energy readout at the actual clock, not the force-derived
Hamiltonian; their agreement requires controlled evaluation inputs. -/
def numericalTotalEnergy (framework : NonlinearChainFramework T) (run : T.Run) (cycle : Nat) : Real :=
  framework.reportedTotalEnergyValueAt run
    (IntegrationClock.elapsedTime (framework.integrationTimeStepValue run) cycle)

/-- The bond interaction uses the same force kind and coefficients as the
selected run, not an independent energy model. -/
def numericalBondInteraction (framework : NonlinearChainFramework T) (run : T.Run) :
    HamiltonianEnergy.Interaction where
  kind := framework.forceKind run
  quadraticCoefficient := framework.quadraticForceCoefficientValue run
  cubicCoefficient := framework.cubicForceCoefficientValue run
  threshold := framework.brokenLinearThresholdValue run
  slopeIncrement := framework.brokenLinearSlopeIncrementValue run

/-- The selected count dictionary fixes the actual sampled grid. It does not
resolve the report's literal sine denominator or identify these samples with
the separately stated continuous equation-(1) trajectory. -/
def numericalEnergyCheck (framework : NonlinearChainFramework T) (run : T.Run) :
    HamiltonianEnergy.EnergyCheckData where
  interaction := framework.numericalBondInteraction run
  endpointSpan := (framework.numericalCountConvention run).span (framework.particleCount run)
  displacement := fun cycle particle => framework.numericalParticleDisplacementValueAt run particle cycle
  velocity := fun cycle particle => framework.numericalParticleVelocityValueAt run particle cycle
  samples := (framework.observationWindow run).samples
  reportedEnergy := framework.numericalTotalEnergy run
  evaluationError := fun cycle => framework.linearEnergyEvaluationErrorValueAt run cycle +
    framework.nonlinearEnergyEvaluationErrorValueAt run cycle
  driftTolerance := framework.energyDriftToleranceValue run

def numericalLinearEnergyReadout (framework : NonlinearChainFramework T) (run : T.Run) (cycle : Nat) : Real :=
  framework.modalToPhysicalEnergyScaleValue run * (framework.modalHistory run).totalModalEnergy cycle

def numericalNonlinearEnergyReadout (framework : NonlinearChainFramework T) (run : T.Run) (cycle : Nat) : Real :=
  framework.omittedNonlinearPotentialEnergyValueAt run
    (IntegrationClock.elapsedTime (framework.integrationTimeStepValue run) cycle)

/-- Required evaluation inputs: the calibrated modal sum and omitted
nonlinear component approximate the two force-derived energies separately.
These budgets are not values reported in LA-1940 or ODE error estimates. -/
def NumericalEnergyRepresentationAt (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (framework.numericalEnergyCheck run).CoordinateDomainAt ∧
    (framework.numericalEnergyCheck run).ComponentsAccurateAt
      (framework.numericalLinearEnergyReadout run) (framework.numericalNonlinearEnergyReadout run)
      (framework.linearEnergyEvaluationErrorValueAt run) (framework.nonlinearEnergyEvaluationErrorValueAt run)

/-- A qualified absolute drift bound. Positive physical reference energy and
prescribed relative precision need the additional resolved-budget conditions. -/
def HamiltonianEnergyValidationAt (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (framework.numericalEnergyCheck run).CoordinateDomainAt ∧
    (framework.numericalEnergyCheck run).EvaluationAccurateAt ∧
      (framework.numericalEnergyCheck run).ReportedConstancyAt ∧
        (framework.numericalEnergyCheck run).ActualDriftBoundAt

/-- A representation dictionary, not a result field: every recorded mode
and selected state readout must agree with the computed phase energies. -/
def RecordedModalRepresentationAt (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (framework.observationWindow run).ValidAt (framework.modalHistory run) ∧
    0 < framework.integrationTimeStepValue run ∧
    framework.modeIndex framework.firstMode = 1 ∧
    framework.modeIndex framework.secondMode = 2 ∧
    framework.modeIndex framework.thirdMode = 3 ∧
    framework.cycleTime run 0 = framework.initialTime ∧
    framework.cycleTime run (framework.observationWindow run).lastCycle = framework.reportedReturnTime ∧
    ∀ cycle, cycle ≤ (framework.observationWindow run).lastCycle →
      let time := IntegrationClock.elapsedTime (framework.integrationTimeStepValue run) cycle
      (∀ mode, 1 ≤ mode → mode ≤ framework.particleCount run →
        framework.indexedModeAmplitudeValueAt run mode time = ((framework.modalHistory run).phase cycle mode).1 ∧
        framework.indexedModeVelocityValueAt run mode time = ((framework.modalHistory run).phase cycle mode).2 ∧
        framework.indexedModeEnergyValueAt run mode time = (framework.modalHistory run).modeEnergy cycle mode) ∧
      (∀ mode, 1 ≤ framework.modeIndex mode → framework.modeIndex mode ≤ framework.particleCount run →
        framework.modalEnergyValueAt mode (framework.stateAt run (framework.cycleTime run cycle)) =
          (framework.modalHistory run).modeEnergy cycle (framework.modeIndex mode)) ∧
      framework.reportedModalEnergyTotalValueAt run time = (framework.modalHistory run).totalModalEnergy cycle ∧
      framework.numericalTotalEnergy run cycle =
        framework.modalToPhysicalEnergyScaleValue run * (framework.modalHistory run).totalModalEnergy cycle +
        framework.omittedNonlinearPotentialEnergyValueAt run time ∧
      (∀ mode, 1 ≤ mode → mode ≤ framework.particleCount run → mode ∉ framework.activeModeIndices run →
        (framework.modalHistory run).phase cycle mode = (0, 0)) ∧
      0 < framework.modalToPhysicalEnergyScaleValue run

def kineticAndPotentialModalEnergyComputed (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.RecordedModalRepresentationAt run

def startsFromRest (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  ∀ particle, 1 ≤ particle → particle < (framework.numericalEnergyCheck run).endpointSpan →
    framework.numericalParticleVelocityValueAt run particle 0 = 0

def startsFromSingleMode (framework : NonlinearChainFramework T) (run : T.Run) (mode : T.Mode) : Prop :=
  framework.modeIndex mode ∈ framework.activeModeIndices run ∧
    0 < (framework.modalHistory run).modeEnergy 0 (framework.modeIndex mode) ∧
    ∀ other ∈ framework.activeModeIndices run, other ≠ framework.modeIndex mode →
      (framework.modalHistory run).phase 0 other = (0, 0)

def startsFromFewLowModes (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  ((framework.activeModeIndices run).filter (· ≤ (framework.observationWindow run).lowModeCutoff)).Nonempty ∧
    ((framework.activeModeIndices run).filter ((framework.observationWindow run).lowModeCutoff < ·)).Nonempty ∧
    ∀ mode ∈ framework.activeModeIndices run, (framework.observationWindow run).lowModeCutoff < mode →
      (framework.modalHistory run).phase 0 mode = (0, 0)

/-- Actual bond forces for the three cases on pp. 979-980. The broken-linear
offset makes the two outer slopes join the central segment continuously. -/
def bondForce (framework : NonlinearChainFramework T) (run : T.Run) (stretch : Real) : Real :=
  match framework.forceKind run with
  | .quadratic => stretch + framework.quadraticForceCoefficientValue run * stretch ^ 2
  | .cubic => stretch + framework.cubicForceCoefficientValue run * stretch ^ 3
  | .brokenLinear =>
      if stretch < -framework.brokenLinearThresholdValue run then
        stretch + framework.brokenLinearSlopeIncrementValue run * (stretch + framework.brokenLinearThresholdValue run)
      else if framework.brokenLinearThresholdValue run < stretch then
        stretch + framework.brokenLinearSlopeIncrementValue run * (stretch - framework.brokenLinearThresholdValue run)
      else stretch

theorem the_energy_primitive_differentiates_to_the_selected_run_force
    (framework : NonlinearChainFramework T) (run : T.Run)
    (domain : (framework.numericalBondInteraction run).AdmissibleAt) (stretch : Real) :
    HasDerivAt (framework.numericalBondInteraction run).potential
      (framework.bondForce run stretch) stretch := by
  have derivative := (framework.numericalBondInteraction run).the_three_bond_potentials_differentiate_to_the_same_bond_forces stretch
  have same : (framework.numericalBondInteraction run).force stretch = framework.bondForce run stretch := by
    cases kind : framework.forceKind run with
    | quadratic => simp [numericalBondInteraction, HamiltonianEnergy.Interaction.force, bondForce, kind]
    | cubic => simp [numericalBondInteraction, HamiltonianEnergy.Interaction.force, bondForce, kind]
    | brokenLinear =>
      rw [(framework.numericalBondInteraction run).the_broken_linear_force_has_the_source_offsets
        (by simpa [numericalBondInteraction] using kind) domain]
      simp [bondForce, kind, numericalBondInteraction]
  exact same ▸ derivative

theorem equation_one_acceleration_is_the_negative_local_potential_gradient
    (framework : NonlinearChainFramework T) (run : T.Run)
    (equation : framework.EquationOneQuadraticChainFormulaAt run)
    (particle : Nat) (time : Real) (first : 1 ≤ particle) (last : particle ≤ framework.particleCount run) :
    HasDerivAt (fun displacement =>
      (framework.numericalBondInteraction run).potential
        (framework.particleDisplacementValueAt run particle time -
          framework.particleDisplacementValueAt run (particle - 1) time + displacement) +
      (framework.numericalBondInteraction run).potential
        (framework.particleDisplacementValueAt run (particle + 1) time -
          framework.particleDisplacementValueAt run particle time - displacement))
      (-framework.particleAccelerationValueAt run particle time) 0 := by
  have derivative := (framework.numericalBondInteraction run).moving_one_site_differentiates_its_two_actual_bond_potentials
    (framework.particleDisplacementValueAt run particle time - framework.particleDisplacementValueAt run (particle - 1) time)
    (framework.particleDisplacementValueAt run (particle + 1) time - framework.particleDisplacementValueAt run particle time)
  have acceleration := equation.2.2.2.2.2 particle time first last
  convert derivative using 1
  rw [acceleration]
  simp only [numericalBondInteraction, HamiltonianEnergy.Interaction.force, equation.1]
  ring

/-- The exact equation-(1) history uses the same interaction parameters as
the energy check, but not its sampled coordinates or count dictionary. -/
noncomputable def continuousChain (framework : NonlinearChainFramework T) (run : T.Run) :
    HamiltonianEnergy.ContinuousChain where
  interaction := framework.numericalBondInteraction run
  endpointSpan := framework.particleCount run + 1
  displacement := framework.particleDisplacementValueAt run
  velocity := framework.particleVelocityValueAt run

theorem equation_one_realizes_actual_newton_motion
    (framework : NonlinearChainFramework T) (run : T.Run)
    (equation : framework.EquationOneQuadraticChainFormulaAt run) (time : Real) :
    (framework.continuousChain run).NewtonAt time ∧
      ((framework.continuousChain run).phase time).FixedEndpointsAt := by
  have left : framework.particleDisplacementValueAt run 0 = fun _ => 0 :=
    funext fun value => (equation.2.2.2.2.1 value).1
  have right : framework.particleDisplacementValueAt run (framework.particleCount run + 1) = fun _ => 0 :=
    funext fun value => (equation.2.2.2.2.1 value).2
  have leftVelocity : ∀ value, framework.particleVelocityValueAt run 0 value = 0 := by
    intro value
    simp [particleVelocityValueAt, left]
  have rightVelocity : ∀ value,
      framework.particleVelocityValueAt run (framework.particleCount run + 1) value = 0 := by
    intro value
    simp [particleVelocityValueAt, right]
  have positive := equation.2.1
  constructor
  · refine ⟨by simpa [continuousChain] using positive, ?_, ?_⟩
    · intro site below
      change site ≤ framework.particleCount run + 1 at below
      change HasDerivAt (framework.particleDisplacementValueAt run site)
        (framework.particleVelocityValueAt run site time) time
      by_cases first : site = 0
      · subst site
        rw [left, leftVelocity]
        exact hasDerivAt_const time 0
      by_cases last : site = framework.particleCount run + 1
      · subst site
        rw [right, rightVelocity]
        exact hasDerivAt_const time 0
      exact (equation.2.2.2.1 site time (by omega) (by omega)).1.hasDerivAt
    · intro site first last
      change site < framework.particleCount run + 1 at last
      have derivative := (equation.2.2.2.1 site time first (by omega)).2.hasDerivAt
      have acceleration := equation.2.2.2.2.2 site time first (by omega)
      have force : framework.particleAccelerationValueAt run site time =
          (framework.continuousChain run).interaction.particleForce
            ((framework.continuousChain run).phase time) site := by
        rw [acceleration]
        simp only [continuousChain, numericalBondInteraction, HamiltonianEnergy.Interaction.particleForce,
          HamiltonianEnergy.Interaction.force, equation.1, HamiltonianEnergy.Interaction.bondStretch,
          HamiltonianEnergy.ContinuousChain.phase]
        rw [show site - 1 + 1 = site by omega]
        ring
      exact force ▸ derivative
  · refine ⟨?_, (equation.2.2.2.2.1 time).1, (equation.2.2.2.2.1 time).2,
      leftVelocity time, rightVelocity time⟩
    change 1 < framework.particleCount run + 1
    omega

theorem equation_one_conserves_the_actual_nonlinear_hamiltonian
    (framework : NonlinearChainFramework T) (run : T.Run)
    (equation : framework.EquationOneQuadraticChainFormulaAt run) (start finish : Real) :
    (framework.continuousChain run).energy finish = (framework.continuousChain run).energy start := by
  exact (framework.continuousChain run).fixed_end_newton_motion_conserves_actual_hamiltonian start finish
    (fun time _ => (framework.equation_one_realizes_actual_newton_motion run equation time).1)
    (fun time _ => (framework.equation_one_realizes_actual_newton_motion run equation time).2)
    finish Set.right_mem_uIcc

def InitialBondStretchScaleAt (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  0 < framework.maximumInitialBondStretchValue run ∧
    (∀ bond, bond < (framework.numericalEnergyCheck run).endpointSpan →
      |framework.numericalParticleDisplacementValueAt run (bond + 1) 0 -
        framework.numericalParticleDisplacementValueAt run bond 0| ≤ framework.maximumInitialBondStretchValue run) ∧
    ∃ bond, bond < (framework.numericalEnergyCheck run).endpointSpan ∧
      |framework.numericalParticleDisplacementValueAt run (bond + 1) 0 -
        framework.numericalParticleDisplacementValueAt run bond 0| = framework.maximumInitialBondStretchValue run

def nonlinearToLinearForceRatioAtMaximum (framework : NonlinearChainFramework T) (run : T.Run) : Real :=
  |framework.bondForce run (framework.maximumInitialBondStretchValue run) -
    framework.maximumInitialBondStretchValue run| / framework.maximumInitialBondStretchValue run

/-- The report says small, for example of order one tenth. It supplies no
exact common ratio. A declared weak-force bound is checked on actual forces. -/
def WeakNonlinearityAtMaximum (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.InitialBondStretchScaleAt run ∧
    0 < framework.nonlinearToLinearForceRatioAtMaximum run ∧
    framework.nonlinearToLinearForceRatioAtMaximum run ≤ framework.relativeNonlinearityBoundValue run ∧
    framework.relativeNonlinearityBoundValue run < 1 ∧
    (framework.forceKind run = .brokenLinear → 0 ≤ framework.brokenLinearThresholdValue run) ∧
    ∀ stretch, |stretch| ≤ framework.maximumInitialBondStretchValue run →
      |framework.bondForce run stretch - stretch| ≤ framework.relativeNonlinearityBoundValue run * |stretch|

/-- Total energy has its own declared drift tolerance. The report does not
assign the linear-control one-percent figure to this conservation check. -/
def totalEnergyNumericallyConstant (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  0 < framework.numericalTotalEnergy run 0 ∧ 0 ≤ framework.energyDriftToleranceValue run ∧
    framework.energyDriftToleranceValue run < 1 ∧
    ∀ cycle ∈ (framework.observationWindow run).samples,
      |framework.numericalTotalEnergy run cycle - framework.numericalTotalEnergy run 0| ≤
        framework.energyDriftToleranceValue run * framework.numericalTotalEnergy run 0

/-- At least one selected case has a linear control. Only controls actually
available for this run are required to pass; absence is not a failed test. -/
def availableLinearControlsPass (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (∃ selected control, framework.SelectedRun selected ∧ framework.linearControl selected = some control) ∧
    ∀ control, framework.linearControl run = some control →
      control.CheckedAt ∧ control.step = framework.integrationTimeStepValue run ∧
      control.modeNumber ∈ framework.activeModeIndices run ∧
      control.frequency = 2 * Real.sin (Real.pi * (control.modeNumber : Real) / (2 * (framework.particleCount run : Real)))

def modeEnergyNearWithin (framework : NonlinearChainFramework T) (mode : T.Mode)
    (tolerance : Real) (initial final : T.State) : Prop :=
  0 < framework.modalEnergyValueAt mode initial ∧ 0 ≤ tolerance ∧
    |framework.modalEnergyValueAt mode final - framework.modalEnergyValueAt mode initial| ≤
      tolerance * framework.modalEnergyValueAt mode initial

/-- Recorded onset order, not an assertion of a microscopic two-mode
transfer mechanism. The third mode's earlier unresolved energy uses the
declared observation threshold. -/
def modeEnergyInitiallyTransfersSuccessively (framework : NonlinearChainFramework T)
    (run : T.Run) (source target : T.Mode) : Prop :=
  let history := framework.modalHistory run
  let window := framework.observationWindow run
  framework.modeIndex source ∈ history.activeModes ∧ framework.modeIndex target ∈ history.activeModes ∧
    0 ≤ window.onsetTolerance ∧ 0 < window.firstTransferCycle ∧
    window.firstTransferCycle < window.secondTransferCycle ∧ window.secondTransferCycle ≤ window.lastCycle ∧
    window.firstTransferCycle ∈ window.samples ∧ window.secondTransferCycle ∈ window.samples ∧
    ((framework.modeIndex source = 1 ∧ framework.modeIndex target = 2 ∧
      window.onsetTolerance < history.modeEnergy 0 1 ∧ history.modeEnergy 0 2 = 0 ∧
      window.onsetTolerance < history.modeEnergy window.firstTransferCycle 2) ∨
      (framework.modeIndex source = 2 ∧ framework.modeIndex target = 3 ∧
      window.onsetTolerance < history.modeEnergy window.firstTransferCycle 2 ∧
      history.modeEnergy window.firstTransferCycle 3 ≤ window.onsetTolerance ∧
      window.onsetTolerance < history.modeEnergy window.secondTransferCycle 3))

def energyExchangeConfinedToFewModes (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (framework.observationWindow run).ObservedLowModeConcentrationAt (framework.modalHistory run) ∧
    ∃ earlier ∈ (framework.observationWindow run).samples, ∃ later ∈ (framework.observationWindow run).samples,
      earlier < later ∧ ∃ first second, 1 ≤ first ∧ 1 ≤ second ∧ first ≠ second ∧
        first ∈ framework.activeModeIndices run ∧ second ∈ framework.activeModeIndices run ∧
        first ≤ (framework.observationWindow run).lowModeCutoff ∧ second ≤ (framework.observationWindow run).lowModeCutoff ∧
        (framework.modalHistory run).modeEnergy later first < (framework.modalHistory run).modeEnergy earlier first ∧
        (framework.modalHistory run).modeEnergy earlier second < (framework.modalHistory run).modeEnergy later second

def higherModesRemainSmallOverReportedRun (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (framework.plottedModeIndices run).Nonempty ∧
    framework.plottedModeIndices run ⊆ framework.activeModeIndices run ∧
    (framework.plottedModeIndices run).card = framework.plottedModeCountValue run ∧
    (framework.activeModeIndices run \ framework.plottedModeIndices run).Nonempty ∧
    0 ≤ framework.higherModeEnergyBoundValue run ∧
    ∀ cycle ∈ (framework.observationWindow run).samples, ∀ mode ∈ framework.activeModeIndices run,
      mode ∉ framework.plottedModeIndices run →
        (framework.modalHistory run).modeEnergy cycle mode ≤ framework.higherModeEnergyBoundValue run

def oneModeTemporarilyDominates (framework : NonlinearChainFramework T) (run : T.Run) (mode : T.Mode) : Prop :=
  framework.modeIndex mode ∈ framework.activeModeIndices run ∧
    ∃ cycle ∈ (framework.observationWindow run).samples,
      (framework.modalHistory run).totalModalEnergy cycle < 2 * (framework.modalHistory run).modeEnergy cycle (framework.modeIndex mode)

def firstModeEnergyReturnsWithin (framework : NonlinearChainFramework T) (run : T.Run) (tolerance : Real) : Prop :=
  (framework.modalHistory run).ModeEnergyReturnAt 1 (framework.observationWindow run).lastCycle tolerance

def equipartitionObservedOverRun (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (framework.observationWindow run).ObservedModalEquipartitionAt (framework.modalHistory run)

def InitialUnitDisplacementAmplitudeAt (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  (∀ particle, 1 ≤ particle → particle ≤ framework.particleCount run →
    |framework.numericalParticleDisplacementValueAt run particle 0| ≤ 1) ∧
    ∃ particle, 1 ≤ particle ∧ particle ≤ framework.particleCount run ∧
      |framework.numericalParticleDisplacementValueAt run particle 0| = 1

/-- Figure 6 on p. 984 supplies the run used by Figure 9: reported effective
N=16, squared step 2^-6, and a 25-percent outer slope increase beyond
(2^-5 + 2^-7) of the unit displacement amplitude specified on p. 988. -/
def FigureSixBrokenLinearRunParameters (framework : NonlinearChainFramework T) : Prop :=
  let run := framework.brokenLinearRun
  framework.forceKind run = .brokenLinear ∧ framework.reportedEffectiveNValue run = 16 ∧
    0 < framework.integrationTimeStepValue run ∧ framework.integrationTimeStepValue run ^ 2 = 1 / 64 ∧
    framework.brokenLinearThresholdValue run = 5 / 128 ∧
    framework.brokenLinearSlopeIncrementValue run = 1 / 4 ∧
    framework.InitialUnitDisplacementAmplitudeAt run ∧ framework.startsFromSingleMode run framework.firstMode

/-- Figure 9 belongs to the Figure 6 broken-linear case. Its four curves
use mode indices 1,3,5,7 and average kinetic energy over cycles 1..nu. -/
def FigureNineKineticAverageEvidenceAt (framework : NonlinearChainFramework T) : Prop :=
  let run := framework.brokenLinearRun
  let history := framework.modalHistory run
  let window := framework.observationWindow run
  framework.FigureSixBrokenLinearRunParameters ∧ window.ValidAt history ∧ figureNineModeIndices ⊆ history.activeModes ∧
    0 < window.kineticAverageCutoff ∧ window.kineticAverageCutoff ≤ window.lastCycle ∧
    ∃ first ∈ figureNineModeIndices, ∃ second ∈ figureNineModeIndices,
      window.kineticTolerance < |history.kineticAverage window.kineticAverageCutoff first -
        history.kineticAverage window.kineticAverageCutoff second|

end

/-- A characteristic mode period in the printed modal-energy convention,
not an asserted common period of an arbitrary multimode trajectory. The
operational threshold for "many" is declared, not an exact source numeral. -/
noncomputable def linearPeriodObservation
    (framework : NonlinearChainFramework T) (run : T.Run) : LinearPeriodObservation where
  step := framework.integrationTimeStepValue run
  cycles := (framework.observationWindow run).lastCycle
  frequency := 2 * Real.sin (Real.pi * (framework.linearReferenceModeIndex run : Real) /
    (2 * (framework.particleCount run : Real)))
  minimumPeriods := framework.minimumObservedLinearPeriods run

def observedForManyLinearPeriods
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.linearReferenceModeIndex run ∈ framework.activeModeIndices run ∧
    0 < framework.linearReferenceModeIndex run ∧
      framework.linearReferenceModeIndex run < framework.particleCount run ∧
        (framework.linearPeriodObservation run).ManyPeriodsAt

def FiniteNonlinearChainSetup
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.finiteOneDimensionalChain framework.selectedSystem ∧
    framework.fixedEndpoints framework.selectedSystem ∧
      framework.nearestNeighborForces framework.selectedSystem ∧
        framework.primarilyLinearDynamics framework.selectedSystem ∧
          framework.nonlinearPerturbationPresent run ∧
            0 < framework.particleCount run ∧
              framework.particleCount run ≤ 64 ∧
                framework.WeakNonlinearityAtMaximum run ∧
                  framework.startsFromRest run ∧
                    framework.startsFromFewLowModes run ∧
                      framework.observedForManyLinearPeriods run ∧
                        framework.positiveTime
                          framework.reportedReturnTime

theorem the_selected_run_spans_its_declared_linear_period_threshold
    (framework : NonlinearChainFramework T) (run : T.Run)
    (setup : framework.FiniteNonlinearChainSetup run) :
    1 < framework.minimumObservedLinearPeriods run ∧
      0 < (framework.linearPeriodObservation run).referencePeriod ∧
        framework.minimumObservedLinearPeriods run * (framework.linearPeriodObservation run).referencePeriod ≤
          ((framework.observationWindow run).lastCycle : Real) * framework.integrationTimeStepValue run := by
  rcases setup with ⟨_, _, _, _, _, _, _, _, _, _, periods, _⟩
  have many := periods.2.2.2
  exact ⟨many.2.2.1,
    (framework.linearPeriodObservation run).a_long_observation_has_the_actual_elapsed_time_bound many⟩

def SelectedRunFamilySetup
    (framework : NonlinearChainFramework T) : Prop :=
  framework.FiniteNonlinearChainSetup framework.quadraticPureModeRun ∧
    framework.FiniteNonlinearChainSetup framework.cubicRun ∧
      framework.FiniteNonlinearChainSetup framework.brokenLinearRun ∧
        framework.forceKind framework.quadraticPureModeRun = .quadratic ∧
          framework.forceKind framework.cubicRun = .cubic ∧
            framework.forceKind framework.brokenLinearRun = .brokenLinear

def NumericalProtocol
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.finiteDifferenceEvolutionUsed run ∧
    framework.displacementEvolvedInParticleCoordinates run ∧
      framework.periodicallyFourierAnalyzed run ∧
        framework.kineticAndPotentialModalEnergyComputed run ∧
          framework.NumericalEnergyRepresentationAt run

theorem the_numerical_protocol_retains_recorded_phase_energy_and_clock
    (framework : NonlinearChainFramework T) (run : T.Run)
    (protocol : framework.NumericalProtocol run) :
    framework.RecordedModalRepresentationAt run :=
  protocol.2.2.2.1

theorem the_numerical_protocol_controls_the_actual_hamiltonian_evaluation
    (framework : NonlinearChainFramework T) (run : T.Run)
    (protocol : framework.NumericalProtocol run) :
    (framework.numericalEnergyCheck run).CoordinateDomainAt ∧
      (framework.numericalEnergyCheck run).EvaluationAccurateAt := by
  have representation := protocol.2.2.2.2
  exact ⟨representation.1, (framework.numericalEnergyCheck run).controlling_both_computed_energy_components_controls_the_total_readout
      _ _ _ _ representation.2⟩

theorem the_protocol_and_reported_constancy_bound_actual_hamiltonian_drift
    (framework : NonlinearChainFramework T) (run : T.Run)
    (protocol : framework.NumericalProtocol run)
    (reported : framework.totalEnergyNumericallyConstant run) :
    framework.HamiltonianEnergyValidationAt run := by
  have represented := framework.the_numerical_protocol_controls_the_actual_hamiltonian_evaluation run protocol
  have checked : (framework.numericalEnergyCheck run).ReportedConstancyAt := reported
  exact ⟨represented.1, represented.2, checked,
    (framework.numericalEnergyCheck run).a_reported_check_and_evaluation_control_bound_the_actual_hamiltonian_drift checked represented.2⟩

theorem the_validated_check_retains_both_endpoint_component_errors
    (framework : NonlinearChainFramework T) (run : T.Run)
    (validated : framework.HamiltonianEnergyValidationAt run)
    (cycle : Nat) (selected : cycle ∈ (framework.observationWindow run).samples) :
    |(framework.numericalEnergyCheck run).actualEnergy cycle -
        (framework.numericalEnergyCheck run).actualEnergy 0| ≤
      framework.energyDriftToleranceValue run * framework.numericalTotalEnergy run 0 +
        (framework.linearEnergyEvaluationErrorValueAt run cycle + framework.nonlinearEnergyEvaluationErrorValueAt run cycle) +
        (framework.linearEnergyEvaluationErrorValueAt run 0 + framework.nonlinearEnergyEvaluationErrorValueAt run 0) :=
  validated.2.2.2 cycle selected

theorem the_reported_nonlinear_fraction_needs_its_actual_component_error
    (framework : NonlinearChainFramework T) (run : T.Run)
    (protocol : framework.NumericalProtocol run) (cycle : Nat)
    (selected : cycle ∈ insert 0 (framework.observationWindow run).samples) (fraction : Real)
    (reported : |framework.numericalNonlinearEnergyReadout run cycle| ≤
      fraction * |framework.numericalTotalEnergy run cycle|) :
    |(framework.numericalBondInteraction run).nonlinearEnergy ((framework.numericalEnergyCheck run).phase cycle)| ≤
      fraction * |framework.numericalTotalEnergy run cycle| + framework.nonlinearEnergyEvaluationErrorValueAt run cycle :=
  (framework.numericalEnergyCheck run).a_reported_nonlinear_fraction_retains_its_component_evaluation_error
    _ _ _ _ protocol.2.2.2.2.2 cycle selected fraction reported

def NumericalValidationCalculation
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.NumericalProtocol run →
    framework.totalEnergyNumericallyConstant run ∧
      framework.availableLinearControlsPass run

def NumericalReliabilityBridge
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.NumericalProtocol run →
    framework.HamiltonianEnergyValidationAt run →
      framework.availableLinearControlsPass run →
        framework.numericallyReliableForReportedModalObservables run

def toValidatedNumericalNearReturnContext
    (framework : NonlinearChainFramework T) :
    ValidatedNumericalNearReturnContext
      T.System T.Run T.State T.Time where
  selectedSystem := framework.selectedSystem
  selectedRun := framework.quadraticPureModeRun
  selectedFinalState :=
    framework.stateAt framework.quadraticPureModeRun
      framework.reportedReturnTime
  selectedReturnObservableNeighborhood :=
    framework.modeEnergyNearWithin
      framework.firstMode ((1 : Real) / 100)
  evolution := fun _ => framework.toEvolutionReturnContext
  runForSystem := fun system run =>
    system = framework.selectedSystem ∧ framework.SelectedRun run
  regimeValidForRun := fun system run =>
    system = framework.selectedSystem ∧
      framework.FiniteNonlinearChainSetup run
  initialState := fun run =>
    framework.stateAt run framework.initialTime
  returnTime := fun _ => framework.reportedReturnTime
  returnObservableNeighborhoodSelectedForRun := fun run observable =>
    framework.SelectedRun run ∧
      observable = framework.modeEnergyNearWithin
        framework.firstMode ((1 : Real) / 100)
  numericalProtocol := framework.NumericalProtocol
  validationChecksPass := fun run =>
    framework.HamiltonianEnergyValidationAt run ∧
      framework.availableLinearControlsPass run
  reliableForReturnObservable := fun run observable =>
    observable = framework.modeEnergyNearWithin
        framework.firstMode ((1 : Real) / 100) ∧
      framework.numericallyReliableForReportedModalObservables run

def toValidatedNumericalPredictionContext
    (framework : NonlinearChainFramework T) :
    ValidatedNumericalPredictionContext
      T.System T.Run T.Run (T.State → T.State → Prop) T.State :=
  framework.toValidatedNumericalNearReturnContext
    |>.toValidatedNumericalPredictionContext

def validatedNumericalNearReturnModel
    (framework : NonlinearChainFramework T) :
    ValidatedNumericalNearReturnCalculationModel
      T.System T.Run T.State T.Time :=
  framework.toValidatedNumericalNearReturnContext.selectedModel

theorem validated_near_return_model_retains_paper_semantics
    (framework : NonlinearChainFramework T) :
    framework.toValidatedNumericalNearReturnContext
      |>.SelectedValidatedNumericalNearReturnSemanticsAt
        framework.validatedNumericalNearReturnModel :=
  rfl

/--
The finite quadratic-chain setup realizes the exact pre-calculation setup of
the shared near-return model, before protocol checks or a return output are
used.
-/
theorem finite_quadratic_chain_realizes_selected_near_return_setup
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun) :
    framework.toValidatedNumericalNearReturnContext
      |>.SelectedValidatedNumericalNearReturnSetupAt
        framework.validatedNumericalNearReturnModel :=
  ⟨framework.validated_near_return_model_retains_paper_semantics,
    ⟨rfl, rfl, ⟨rfl, Or.inl rfl⟩, ⟨rfl, setup⟩,
      ⟨Or.inl rfl, rfl⟩,
      setup.2.2.2.2.2.2.2.2.2.2.2⟩⟩

def validatedNumericalModel
    (framework : NonlinearChainFramework T) :
    ValidatedNumericalCalculationModel
      T.System T.Run T.Run (T.State → T.State → Prop) T.State :=
  framework.toValidatedNumericalPredictionContext.selectedModel

theorem validated_numerical_model_retains_paper_semantics
    (framework : NonlinearChainFramework T) :
    framework.toValidatedNumericalPredictionContext
      |>.SelectedValidatedNumericalSemanticsAt
        framework.validatedNumericalModel :=
  rfl

theorem validated_numerical_prediction_selects_first_mode_energy_criterion
    (framework : NonlinearChainFramework T) :
    framework.validatedNumericalModel.observable =
      framework.modeEnergyNearWithin
        framework.firstMode ((1 : Real) / 100) :=
  rfl

def toValidatedNumericalInterpretation
    (framework : NonlinearChainFramework T) :
    ValidatedNumericalInterpretation
      FPUValidatedNumericalTheory FPUValidatedNumericalWorld
      T.System T.Run T.Run (T.State → T.State → Prop) T.State where
  theoryUsesValidatedNumericalModel := fun theory calculation =>
    theory = .weaklyNonlinearChainExperiment ∧
      calculation = framework.validatedNumericalModel ∧
        framework.FiniteNonlinearChainSetup
          framework.quadraticPureModeRun
  validatedNumericalModelRepresentsWorld := fun calculation world =>
    calculation = framework.validatedNumericalModel ∧
      world = .selectedFiniteNonlinearChain ∧
        framework.FiniteNonlinearChainSetup
          framework.quadraticPureModeRun
  theoryClaim := fun _ calculation claim =>
    framework.toValidatedNumericalPredictionContext
      |>.ValidatedNumericalClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toValidatedNumericalPredictionContext
      |>.ValidatedNumericalClaimHoldsAt calculation claim

def toValidatedNumericalNearReturnInterpretation
    (framework : NonlinearChainFramework T) :
    ValidatedNumericalNearReturnInterpretation
      FPUValidatedNumericalTheory FPUValidatedNumericalWorld
      T.System T.Run T.State T.Time where
  theoryUsesValidatedNearReturnModel := fun theory calculation =>
    theory = .weaklyNonlinearChainExperiment ∧
      calculation = framework.validatedNumericalNearReturnModel ∧
        framework.FiniteNonlinearChainSetup
          framework.quadraticPureModeRun
  validatedNearReturnModelRepresentsWorld := fun calculation world =>
    calculation = framework.validatedNumericalNearReturnModel ∧
      world = .selectedFiniteNonlinearChain ∧
        framework.FiniteNonlinearChainSetup
          framework.quadraticPureModeRun
  theoryClaim := fun _ calculation claim =>
    framework.toValidatedNumericalNearReturnContext
      |>.ValidatedNumericalNearReturnClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toValidatedNumericalNearReturnContext
      |>.ValidatedNumericalNearReturnClaimHoldsAt calculation claim

def ValidatedNumericalExperiment
    (framework : NonlinearChainFramework T) (run : T.Run) : Prop :=
  framework.FiniteNonlinearChainSetup run ∧
    framework.NumericalProtocol run ∧
      framework.HamiltonianEnergyValidationAt run ∧
        framework.availableLinearControlsPass run ∧
          framework.numericallyReliableForReportedModalObservables run

theorem setup_validation_and_bridge_establish_reliable_numerical_experiment
    (framework : NonlinearChainFramework T) (run : T.Run)
    (setup : framework.FiniteNonlinearChainSetup run)
    (protocol : framework.NumericalProtocol run)
    (validation : framework.NumericalValidationCalculation run)
    (bridge : framework.NumericalReliabilityBridge run) :
    framework.ValidatedNumericalExperiment run := by
  have checks := validation protocol
  have physical := framework.the_protocol_and_reported_constancy_bound_actual_hamiltonian_drift run protocol checks.1
  exact
    ⟨setup, protocol, physical, checks.2,
      bridge protocol physical checks.2⟩

def ValidatedRunFamily
    (framework : NonlinearChainFramework T) : Prop :=
  framework.ValidatedNumericalExperiment
      framework.quadraticPureModeRun ∧
    framework.ValidatedNumericalExperiment framework.cubicRun ∧
      framework.ValidatedNumericalExperiment framework.brokenLinearRun

def FamilyHamiltonianEnergyValidationAt (framework : NonlinearChainFramework T) : Prop :=
  framework.HamiltonianEnergyValidationAt framework.quadraticPureModeRun ∧
    framework.HamiltonianEnergyValidationAt framework.cubicRun ∧
      framework.HamiltonianEnergyValidationAt framework.brokenLinearRun

theorem the_validated_run_family_retains_force_derived_energy_checks
    (framework : NonlinearChainFramework T) (validated : framework.ValidatedRunFamily) :
    framework.FamilyHamiltonianEnergyValidationAt :=
  ⟨validated.1.2.2.1, validated.2.1.2.2.1, validated.2.2.2.2.1⟩

def RunFamilyValidationPremises
    (framework : NonlinearChainFramework T) : Prop :=
  framework.NumericalProtocol framework.quadraticPureModeRun ∧
    framework.NumericalValidationCalculation
        framework.quadraticPureModeRun ∧
      framework.NumericalReliabilityBridge
          framework.quadraticPureModeRun ∧
        framework.NumericalProtocol framework.cubicRun ∧
          framework.NumericalValidationCalculation framework.cubicRun ∧
            framework.NumericalReliabilityBridge framework.cubicRun ∧
              framework.NumericalProtocol framework.brokenLinearRun ∧
                framework.NumericalValidationCalculation
                    framework.brokenLinearRun ∧
                  framework.NumericalReliabilityBridge
                    framework.brokenLinearRun

theorem three_protocols_and_validation_bridges_establish_validated_run_family
    (framework : NonlinearChainFramework T)
    (quadraticSetup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (quadraticProtocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (quadraticValidation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (quadraticBridge :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (cubicSetup :
      framework.FiniteNonlinearChainSetup framework.cubicRun)
    (cubicProtocol :
      framework.NumericalProtocol framework.cubicRun)
    (cubicValidation :
      framework.NumericalValidationCalculation framework.cubicRun)
    (cubicBridge :
      framework.NumericalReliabilityBridge framework.cubicRun)
    (brokenSetup :
      framework.FiniteNonlinearChainSetup framework.brokenLinearRun)
    (brokenProtocol :
      framework.NumericalProtocol framework.brokenLinearRun)
    (brokenValidation :
      framework.NumericalValidationCalculation framework.brokenLinearRun)
    (brokenBridge :
      framework.NumericalReliabilityBridge framework.brokenLinearRun) :
    framework.ValidatedRunFamily :=
  ⟨framework.setup_validation_and_bridge_establish_reliable_numerical_experiment
      framework.quadraticPureModeRun quadraticSetup quadraticProtocol
        quadraticValidation quadraticBridge,
    framework.setup_validation_and_bridge_establish_reliable_numerical_experiment
      framework.cubicRun cubicSetup cubicProtocol cubicValidation cubicBridge,
    framework.setup_validation_and_bridge_establish_reliable_numerical_experiment
      framework.brokenLinearRun brokenSetup brokenProtocol brokenValidation
        brokenBridge⟩

theorem run_family_validation_premises_establish_validated_family
    (framework : NonlinearChainFramework T)
    (familySetup : framework.SelectedRunFamilySetup)
    (premises : framework.RunFamilyValidationPremises) :
    framework.ValidatedRunFamily := by
  rcases familySetup with
    ⟨quadraticSetup, cubicSetup, brokenSetup, _quadraticForce,
      _cubicForce, _brokenForce⟩
  rcases premises with
    ⟨quadraticProtocol, quadraticValidation, quadraticBridge,
      cubicProtocol, cubicValidation, cubicBridge, brokenProtocol,
      brokenValidation, brokenBridge⟩
  exact
    framework.three_protocols_and_validation_bridges_establish_validated_run_family
      quadraticSetup quadraticProtocol quadraticValidation quadraticBridge
      cubicSetup cubicProtocol cubicValidation cubicBridge
      brokenSetup brokenProtocol brokenValidation brokenBridge

def QuadraticPureModeSetup
    (framework : NonlinearChainFramework T) : Prop :=
  framework.forceKind framework.quadraticPureModeRun = .quadratic ∧
    framework.startsFromSingleMode
      framework.quadraticPureModeRun framework.firstMode ∧
      framework.EquationOneQuadraticChainFormulaAt
        framework.quadraticPureModeRun

/-- Tie every selected formula value to the actual quadratic run rather than
allowing an unrelated Fourier-energy readout to certify the source claim. -/
def ModalFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : NonlinearChainFramework T) : Prop :=
  let readout := framework.modalEnergyFormulaReadout
  readout.selectedRun = framework.quadraticPureModeRun ∧
    readout.selectedFirstMode = framework.firstMode ∧
      readout.selectedInitialState =
          framework.stateAt framework.quadraticPureModeRun
            framework.initialTime ∧
        readout.selectedReturnState =
            framework.stateAt framework.quadraticPureModeRun
              framework.reportedReturnTime ∧
          readout.latticePointCountValue =
              framework.particleCount framework.quadraticPureModeRun ∧
            readout.particleDisplacementValueAt =
                (fun particle =>
                  framework.numericalParticleDisplacementValueAt
                    framework.quadraticPureModeRun particle
                      readout.sampleCycleValue) ∧
              readout.particleVelocityValueAt =
                  (fun particle =>
                    framework.numericalParticleVelocityValueAt
                      framework.quadraticPureModeRun particle
                        readout.sampleCycleValue) ∧
                readout.modeAmplitudeValueAt =
                    (fun mode =>
                      framework.indexedModeAmplitudeValueAt
                        framework.quadraticPureModeRun mode
                          readout.sampleTimeValue) ∧
                  readout.modeVelocityValueAt =
                      (fun mode =>
                        framework.indexedModeVelocityValueAt
                          framework.quadraticPureModeRun mode
                            readout.sampleTimeValue) ∧
                    readout.particleEnergyValueAt =
                        (fun particle =>
                          framework.indexedParticleEnergyValueAt
                            framework.quadraticPureModeRun particle
                              readout.sampleTimeValue) ∧
                      readout.modeEnergyValueAt =
                          (fun mode =>
                            framework.indexedModeEnergyValueAt
                              framework.quadraticPureModeRun mode
                                readout.sampleTimeValue) ∧
                        readout.reportedModalEnergyTotalValue =
                            framework.reportedModalEnergyTotalValueAt
                              framework.quadraticPureModeRun
                                readout.sampleTimeValue ∧
                          readout.reportedTotalEnergyValue =
                              framework.reportedTotalEnergyValueAt
                                framework.quadraticPureModeRun
                                  readout.sampleTimeValue ∧
                            readout.omittedNonlinearPotentialEnergyValue =
                                framework.omittedNonlinearPotentialEnergyValueAt
                                  framework.quadraticPureModeRun
                                    readout.sampleTimeValue ∧
                              readout.selectedFirstModeInitialEnergyValue =
                                  framework.modalEnergyValueAt framework.firstMode
                                    (framework.stateAt
                                      framework.quadraticPureModeRun
                                        framework.initialTime) ∧
                                readout.selectedFirstModeReturnEnergyValue =
                                  framework.modalEnergyValueAt framework.firstMode
                                    (framework.stateAt
                                      framework.quadraticPureModeRun
                                        framework.reportedReturnTime) ∧
                                  readout.sampleCycleValue ≤
                                    (framework.observationWindow framework.quadraticPureModeRun).lastCycle ∧
                                  readout.sampleTimeValue = IntegrationClock.elapsedTime
                                    (framework.integrationTimeStepValue framework.quadraticPureModeRun) readout.sampleCycleValue ∧
                                  readout.modalToPhysicalEnergyScaleValue =
                                    framework.modalToPhysicalEnergyScaleValue framework.quadraticPureModeRun

def SelectedModalEnergyFormulaAt
    (framework : NonlinearChainFramework T) : Prop :=
  framework.ModalFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.modalEnergyFormulaReadout.SourceFormulaAt

/-- Figure 1 gives N = 32, alpha = 1/4, (delta-t)^2 = 1/8, the first five
plotted modes, higher-mode energies below 20, and about 30,000 cycles.
Reprint p. 987 explicitly distinguishes cycle duration from its square. -/
def FigureOneQuadraticRunParameters
    (framework : NonlinearChainFramework T) : Prop :=
  framework.particleCount framework.quadraticPureModeRun = 32 ∧
    framework.quadraticForceCoefficientValue
        framework.quadraticPureModeRun = (1 : Real) / 4 ∧
      IntegrationClock.FigureOneStepAt
          (framework.integrationTimeStepValue framework.quadraticPureModeRun) ∧
        framework.reportedApproximateCycleCountValue
            framework.quadraticPureModeRun = 30000 ∧
          framework.plottedModeCountValue
              framework.quadraticPureModeRun = 5 ∧
            framework.higherModeEnergyBoundValue
              framework.quadraticPureModeRun = 20 ∧
            framework.plottedModeIndices framework.quadraticPureModeRun = {1, 2, 3, 4, 5}

/-- The selected run's clock uses the positive step, not the squared value
printed in Figure 1. No exact executed count is inferred from "about 30,000". -/
theorem figure_one_parameters_fix_the_actual_step_and_clock
    (framework : NonlinearChainFramework T)
    (parameters : framework.FigureOneQuadraticRunParameters) :
    let step := framework.integrationTimeStepValue framework.quadraticPureModeRun
    step = Real.sqrt (1 / 8) ∧ step ≠ (1 / 8 : Real) ∧
      ∀ cycles : Nat, 0 < cycles ->
        IntegrationClock.elapsedTime step cycles ≠ (cycles : Real) / 8 := by
  have printed := parameters.2.2.1
  exact ⟨IntegrationClock.the_figure_one_step_is_the_positive_square_root _ printed,
    IntegrationClock.the_caption_does_not_give_the_unsquared_time_step _ printed,
    IntegrationClock.a_positive_cycle_count_does_not_turn_the_step_square_into_elapsed_time _ printed⟩

/-- The sourced modal calculation both establishes the printed formulas and
identifies the paper-local near-return predicate with its numeric meaning. -/
def ModalEnergyFormulaCalculation
    (framework : NonlinearChainFramework T) : Prop :=
  framework.QuadraticPureModeSetup →
    framework.SelectedModalEnergyFormulaAt ∧
      (framework.modeEnergyNearWithin
          framework.firstMode ((1 : Real) / 100)
          (framework.stateAt framework.quadraticPureModeRun
            framework.initialTime)
          (framework.stateAt framework.quadraticPureModeRun
            framework.reportedReturnTime) ↔
        framework.modalEnergyFormulaReadout.FirstModeOnePercentReturnAt)

theorem quadratic_setup_and_modal_calculation_retain_printed_fourier_energy_formulas
    (framework : NonlinearChainFramework T)
    (setup : framework.QuadraticPureModeSetup)
    (calculation : framework.ModalEnergyFormulaCalculation) :
    framework.SelectedModalEnergyFormulaAt :=
  (calculation setup).1

def QuadraticRunCalculation
    (framework : NonlinearChainFramework T) : Prop :=
  framework.ValidatedNumericalExperiment framework.quadraticPureModeRun →
    framework.QuadraticPureModeSetup →
      framework.evolves framework.reportedReturnTime
          (framework.stateAt framework.quadraticPureModeRun
            framework.initialTime)
          (framework.stateAt framework.quadraticPureModeRun
            framework.reportedReturnTime) ∧
        framework.modeEnergyInitiallyTransfersSuccessively
            framework.quadraticPureModeRun framework.firstMode
              framework.secondMode ∧
          framework.modeEnergyInitiallyTransfersSuccessively
              framework.quadraticPureModeRun framework.secondMode
                framework.thirdMode ∧
            framework.energyExchangeConfinedToFewModes
                framework.quadraticPureModeRun ∧
              framework.higherModesRemainSmallOverReportedRun
                  framework.quadraticPureModeRun ∧
                framework.oneModeTemporarilyDominates
                    framework.quadraticPureModeRun framework.secondMode ∧
                  framework.firstModeEnergyReturnsWithin
                      framework.quadraticPureModeRun ((1 : Real) / 100) ∧
                    framework.modeEnergyNearWithin
                      framework.firstMode ((1 : Real) / 100)
                      (framework.stateAt framework.quadraticPureModeRun
                        framework.initialTime)
                      (framework.stateAt framework.quadraticPureModeRun
                        framework.reportedReturnTime)

/-- The reported one-percent return is the actual inequality on first-mode
energy values; it needs no equipartition or quasi-state interpretation. -/
theorem validated_quadratic_run_proves_numeric_one_percent_energy_return
    (framework : NonlinearChainFramework T)
    (validated :
      framework.ValidatedNumericalExperiment framework.quadraticPureModeRun)
    (setup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation)
    (modal : framework.ModalEnergyFormulaCalculation) :
    framework.modalEnergyFormulaReadout.FirstModeOnePercentReturnAt := by
  rcases calculation validated setup with
    ⟨_evolution, _firstTransfer, _secondTransfer, _fewModes,
      _higherSmall, _dominance, _firstReturn, selectedNear⟩
  exact (modal setup).2.mp selectedNear

/-- The one-percent claim survives the explicitly retained positive conversion
from reported modal-energy units; no absolute energy bound is transferred. -/
theorem validated_quadratic_run_proves_calibrated_one_percent_energy_return
    (framework : NonlinearChainFramework T)
    (validated : framework.ValidatedNumericalExperiment framework.quadraticPureModeRun)
    (setup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation)
    (modal : framework.ModalEnergyFormulaCalculation) :
    framework.modalEnergyFormulaReadout.CalibratedFirstModeOnePercentReturnAt :=
  framework.modalEnergyFormulaReadout.a_calibrated_source_formula_preserves_the_numeric_first_mode_return
    (modal setup).1.2
    (framework.validated_quadratic_run_proves_numeric_one_percent_energy_return validated setup calculation modal)

/-!
The source relation retains the original report's finite-chain setup,
particle-coordinate finite-difference protocol, modal-energy analysis,
total-energy and linear-control checks, pure first-mode initial condition, and
the one-percent first-mode return calculation on reprint pp. 981 and 986.
-/
def fpuValidatedNearReturnDerivationObtains
    (framework : NonlinearChainFramework T) :
    FPUValidatedNearReturnDerivation -> Prop
  | .finiteDifferenceModalEnergyValidationAndOnePercentReturn =>
      framework.FiniteNonlinearChainSetup
          framework.quadraticPureModeRun ∧
        framework.NumericalProtocol framework.quadraticPureModeRun ∧
          framework.NumericalValidationCalculation
              framework.quadraticPureModeRun ∧
            framework.NumericalReliabilityBridge
                framework.quadraticPureModeRun ∧
              framework.QuadraticPureModeSetup ∧
                framework.QuadraticRunCalculation

def EquipartitionInterpretationBridge
    (framework : NonlinearChainFramework T) : Prop :=
  ∀ run,
    framework.energyExchangeConfinedToFewModes run →
      framework.higherModesRemainSmallOverReportedRun run →
        ¬framework.equipartitionObservedOverRun run

/-- Once concentration is a strict inequality on the actual modal tail,
the finite observation bridge is a deduction, not a further physics premise. -/
theorem actual_modal_histories_supply_the_equipartition_bridge
    (framework : NonlinearChainFramework T) : framework.EquipartitionInterpretationBridge := by
  intro run concentrated _higherSmall
  exact (framework.observationWindow run).recorded_concentration_excludes_recorded_modal_equipartition
    (framework.modalHistory run) concentrated.1

def QuadraticModalReturnResult
    (framework : NonlinearChainFramework T) : Prop :=
  framework.EquationOneQuadraticChainFormulaAt
      framework.quadraticPureModeRun ∧
    framework.modeEnergyInitiallyTransfersSuccessively
        framework.quadraticPureModeRun framework.firstMode
          framework.secondMode ∧
      framework.modeEnergyInitiallyTransfersSuccessively
          framework.quadraticPureModeRun framework.secondMode
            framework.thirdMode ∧
        framework.energyExchangeConfinedToFewModes
            framework.quadraticPureModeRun ∧
          framework.higherModesRemainSmallOverReportedRun
              framework.quadraticPureModeRun ∧
            framework.firstModeEnergyReturnsWithin
                framework.quadraticPureModeRun ((1 : Real) / 100) ∧
              framework.toEvolutionReturnContext.NearRecursAt
                (framework.modeEnergyNearWithin
                  framework.firstMode ((1 : Real) / 100))
                framework.reportedReturnTime
                (framework.stateAt framework.quadraticPureModeRun
                  framework.initialTime) ∧
                ¬framework.equipartitionObservedOverRun
                  framework.quadraticPureModeRun

theorem quadratic_run_establishes_few_mode_exchange_and_modal_near_return
    (framework : NonlinearChainFramework T)
    (validated :
      framework.ValidatedNumericalExperiment
        framework.quadraticPureModeRun)
    (setup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation)
    (interpretation : framework.EquipartitionInterpretationBridge) :
    framework.QuadraticModalReturnResult := by
  rcases calculation validated setup with
    ⟨evolution, firstTransfer, secondTransfer, fewModes, higherSmall,
      _dominance, firstReturn, nearProfile⟩
  rcases validated.1 with
    ⟨_finite, _fixed, _neighbor, _linear, _nonlinear, _positiveCount,
      _countBound, _forceRatio, _rest, _lowModes, _manyPeriods,
      positiveReturn⟩
  have nearRecurrence :
      framework.toEvolutionReturnContext.NearRecursAt
        (framework.modeEnergyNearWithin
          framework.firstMode ((1 : Real) / 100))
        framework.reportedReturnTime
        (framework.stateAt framework.quadraticPureModeRun
          framework.initialTime) :=
    ⟨positiveReturn,
      ⟨framework.stateAt framework.quadraticPureModeRun
          framework.reportedReturnTime, evolution, nearProfile⟩⟩
  exact
    ⟨setup.2.2, firstTransfer, secondTransfer, fewModes, higherSmall,
      firstReturn, nearRecurrence, interpretation _ fewModes higherSmall⟩

/-- The checked quadratic near-return branch retains the actual equation (1)
chain dynamics, not merely a quadratic-run label. -/
theorem quadratic_modal_return_result_retains_equation_one_formula
    (framework : NonlinearChainFramework T)
    (result : framework.QuadraticModalReturnResult) :
    framework.EquationOneQuadraticChainFormulaAt
      framework.quadraticPureModeRun :=
  result.1

theorem the_quadratic_result_retains_an_actual_finite_cycle_energy_return
    (framework : NonlinearChainFramework T) (result : framework.QuadraticModalReturnResult) :
    (framework.modalHistory framework.quadraticPureModeRun).ModeEnergyReturnAt 1
      (framework.observationWindow framework.quadraticPureModeRun).lastCycle (1 / 100) :=
  result.2.2.2.2.2.1

theorem near_modal_return_realizes_shared_near_recurrence
    (framework : NonlinearChainFramework T)
    (result : framework.QuadraticModalReturnResult) :
    framework.toEvolutionReturnContext.NearRecursAt
      (framework.modeEnergyNearWithin
        framework.firstMode ((1 : Real) / 100))
      framework.reportedReturnTime
      (framework.stateAt framework.quadraticPureModeRun
        framework.initialTime) :=
  result.2.2.2.2.2.2.1

theorem quadratic_run_makes_shared_near_return_route_applicable
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.NearReturnRouteApplicableAt
        framework.validatedNumericalNearReturnModel := by
  let shared := framework.toValidatedNumericalNearReturnContext
  let nearReturnModel := framework.validatedNumericalNearReturnModel
  have sharedSetup :
      shared.NumericalNearReturnSetupAt
        nearReturnModel :=
    ⟨rfl, rfl, ⟨rfl, Or.inl rfl⟩, ⟨rfl, setup⟩,
      ⟨Or.inl rfl, rfl⟩,
      setup.2.2.2.2.2.2.2.2.2.2.2⟩
  have sharedValidation :
      shared.ValidationCalculationAt nearReturnModel := by
    intro actualProtocol
    have selectedProtocol : framework.NumericalProtocol framework.quadraticPureModeRun := by
      simpa [shared, nearReturnModel, validatedNumericalNearReturnModel,
        toValidatedNumericalNearReturnContext, ValidatedNumericalNearReturnContext.calculationModelAt]
        using actualProtocol
    have checks := validation selectedProtocol
    exact ⟨framework.the_protocol_and_reported_constancy_bound_actual_hamiltonian_drift
      framework.quadraticPureModeRun selectedProtocol checks.1, checks.2⟩
  have sharedInterpretation :
      shared.ValidationInterpretationBridgeAt
        nearReturnModel := by
    intro actualProtocol checks
    exact ⟨rfl,
      reliability
        (by
          simpa [shared, nearReturnModel,
            validatedNumericalNearReturnModel,
            toValidatedNumericalNearReturnContext,
            ValidatedNumericalNearReturnContext.calculationModelAt]
            using actualProtocol)
        checks.1 checks.2⟩
  have sharedReturn :
      shared.NearReturnCalculationAt
        nearReturnModel := by
    intro reliable
    have checks := validation protocol
    have validated :
      framework.ValidatedNumericalExperiment
          framework.quadraticPureModeRun :=
      ⟨setup, protocol, framework.the_protocol_and_reported_constancy_bound_actual_hamiltonian_drift
        framework.quadraticPureModeRun protocol checks.1, checks.2, reliable.2⟩
    rcases calculation validated quadraticSetup with
      ⟨evolution, _firstTransfer, _secondTransfer, _fewModes,
        _higherSmall, _dominance, _firstReturn, nearProfile⟩
    exact ⟨evolution, nearProfile⟩
  exact
    shared.setup_validation_and_return_calculation_make_route_applicable
      (by
        simpa [shared, nearReturnModel,
          validatedNumericalNearReturnModel] using
            framework.validated_near_return_model_retains_paper_semantics)
      sharedSetup
      (by
        simpa [shared, nearReturnModel,
          validatedNumericalNearReturnModel,
          toValidatedNumericalNearReturnContext,
          ValidatedNumericalNearReturnContext.calculationModelAt]
          using protocol)
      sharedValidation sharedInterpretation sharedReturn

/--
The same raw near-return route realizes the narrower shared validated
numerical-prediction route without first packaging an established endpoint.
-/
theorem quadratic_run_makes_shared_validated_numerical_prediction_route_applicable
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.RouteApplicableAt framework.validatedNumericalModel := by
  have nearRoute :=
    framework.quadratic_run_makes_shared_near_return_route_applicable
      setup protocol validation reliability quadraticSetup calculation
  simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
    ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
    using
      (framework.toValidatedNumericalNearReturnContext
        |>.near_return_route_realizes_validated_numerical_prediction_route
          nearRoute)

/-- The raw FPU route structurally explains its selected finite near return. -/
theorem
    quadratic_run_realizes_structural_validated_numerical_near_return_explanation
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.DirectStructuralValidatedNumericalNearReturnExplanationAt
        framework.validatedNumericalNearReturnModel :=
  framework.toValidatedNumericalNearReturnContext
    |>.applicable_route_realizes_structural_validated_numerical_near_return_explanation
      (framework.quadratic_run_makes_shared_near_return_route_applicable
        setup protocol validation reliability quadraticSetup calculation)

/-!
The report's finite-difference modal-energy calculation realizes the
source-sensitive explanation without consuming an established near-return
endpoint or the ordinary explanation.
-/
theorem
    finite_difference_modal_energy_inputs_realize_source_structural_validated_near_return_explanation
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
        framework.validatedNumericalNearReturnModel
          .finiteDifferenceModalEnergyValidationAndOnePercentReturn
            framework.fpuValidatedNearReturnDerivationObtains :=
  framework.toValidatedNumericalNearReturnContext
    |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_near_return_explanation
      .finiteDifferenceModalEnergyValidationAndOnePercentReturn
        framework.fpuValidatedNearReturnDerivationObtains
          ⟨setup, protocol, validation, reliability, quadraticSetup,
            calculation⟩
          (framework.quadratic_run_makes_shared_near_return_route_applicable
            setup protocol validation reliability quadraticSetup calculation)

/--
The report-specific finite-difference source contract reconstructs the shared
validated-prediction route rather than storing it as provenance.
-/
theorem
    fpu_validated_numerical_prediction_source_derivation_makes_shared_route_applicable
    (framework : NonlinearChainFramework T)
    (source :
      framework.fpuValidatedNearReturnDerivationObtains
        .finiteDifferenceModalEnergyValidationAndOnePercentReturn) :
    framework.toValidatedNumericalPredictionContext
      |>.RouteApplicableAt framework.validatedNumericalModel := by
  rcases source with
    ⟨setup, protocol, validation, reliability, quadraticSetup,
      calculation⟩
  exact
    framework
      |>.quadratic_run_makes_shared_validated_numerical_prediction_route_applicable
        setup protocol validation reliability quadraticSetup calculation

/--
FPU's checked modal-energy calculation realizes the source-sensitive shared
prediction explanation without consuming either established endpoint.
-/
theorem
    finite_difference_modal_energy_inputs_realize_source_structural_validated_numerical_prediction_explanation
    (framework : NonlinearChainFramework T)
    (source :
      framework.fpuValidatedNearReturnDerivationObtains
        .finiteDifferenceModalEnergyValidationAndOnePercentReturn) :
    framework.toValidatedNumericalPredictionContext
      |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
        framework.validatedNumericalModel
        FPUValidatedNearReturnDerivation.finiteDifferenceModalEnergyValidationAndOnePercentReturn
        framework.fpuValidatedNearReturnDerivationObtains :=
  framework.toValidatedNumericalPredictionContext
    |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_prediction_explanation
      .finiteDifferenceModalEnergyValidationAndOnePercentReturn
      framework.fpuValidatedNearReturnDerivationObtains source
      (framework
        |>.fpu_validated_numerical_prediction_source_derivation_makes_shared_route_applicable
          source)

theorem quadratic_run_establishes_shared_validated_near_return
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.EstablishedValidatedNumericalNearReturnAt
        framework.validatedNumericalNearReturnModel :=
  framework.toValidatedNumericalNearReturnContext
    |>.applicable_route_establishes_validated_numerical_near_return
      (framework.quadratic_run_makes_shared_near_return_route_applicable
        setup protocol validation reliability quadraticSetup calculation)

theorem quadratic_run_establishes_first_mode_energy_return_criterion
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.validatedNumericalNearReturnModel
      |>.returnObservableNeighborhoodSelectedForRun
        framework.quadraticPureModeRun
        (framework.modeEnergyNearWithin
          framework.firstMode ((1 : Real) / 100)) := by
  have established :=
    framework.quadratic_run_establishes_shared_validated_near_return
      setup protocol validation reliability quadraticSetup calculation
  simpa [validatedNumericalNearReturnModel,
    toValidatedNumericalNearReturnContext,
    ValidatedNumericalNearReturnContext.selectedModel,
    ValidatedNumericalNearReturnContext.calculationModelAt] using
      (framework.toValidatedNumericalNearReturnContext
        |>.established_near_return_exposes_selected_return_observable
          established)

theorem quadratic_run_realizes_selected_near_return_result
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.SelectedNearReturnResultAt
        framework.validatedNumericalNearReturnModel := by
  exact
    framework.toValidatedNumericalNearReturnContext
      |>.established_near_return_exposes_selected_result_at
        (framework.quadratic_run_establishes_shared_validated_near_return
          setup protocol validation reliability quadraticSetup calculation)

theorem quadratic_run_exhibits_nonvacuous_shared_validated_near_return
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.validatedNumericalNearReturnModel
      |>.NonvacuousValidatedNumericalNearReturnAt :=
  framework.toValidatedNumericalNearReturnContext
    |>.established_near_return_exhibits_nonvacuous_validated_numerical_near_return
      (framework.quadratic_run_establishes_shared_validated_near_return
        setup protocol validation reliability quadraticSetup calculation)

theorem quadratic_run_realizes_every_shared_near_return_claim
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    ∀ claim,
      framework.toValidatedNumericalNearReturnContext
        |>.ValidatedNumericalNearReturnClaimHoldsAt
          framework.validatedNumericalNearReturnModel
          claim := by
  have established :=
    framework.quadratic_run_establishes_shared_validated_near_return
      setup protocol validation reliability quadraticSetup calculation
  exact
    framework.toValidatedNumericalNearReturnContext
      |>.established_near_return_realizes_every_shared_claim established

theorem fpu_near_return_model_inputs_establish_theory_model_grounding
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun) :
    framework.toValidatedNumericalNearReturnContext
      |>.TheoryModelGroundingAt
        framework.toValidatedNumericalNearReturnInterpretation
        .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
        framework.validatedNumericalNearReturnModel := by
  let nearReturnModel := framework.validatedNumericalNearReturnModel
  have theoryUse :
      framework.toValidatedNumericalNearReturnInterpretation
        |>.theoryUsesValidatedNearReturnModel
          .weaklyNonlinearChainExperiment nearReturnModel :=
    ⟨rfl, rfl, setup⟩
  have represents :
      framework.toValidatedNumericalNearReturnInterpretation
        |>.validatedNearReturnModelRepresentsWorld
          nearReturnModel .selectedFiniteNonlinearChain :=
    ⟨rfl, rfl, setup⟩
  apply
    framework.toValidatedNumericalNearReturnContext
      |>.theory_model_inputs_establish_grounding
        framework.toValidatedNumericalNearReturnInterpretation
  · exact
      framework.finite_quadratic_chain_realizes_selected_near_return_setup
        setup
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem quadratic_run_establishes_theory_model_grounded_near_return
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.TheoryModelGroundedValidatedNumericalNearReturnAt
        framework.toValidatedNumericalNearReturnInterpretation
        .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
        framework.validatedNumericalNearReturnModel := by
  have established :=
    framework.quadratic_run_establishes_shared_validated_near_return
      setup protocol validation reliability quadraticSetup calculation
  exact
    framework.toValidatedNumericalNearReturnContext
      |>.established_result_and_grounding_establish_grounded_near_return
        framework.toValidatedNumericalNearReturnInterpretation
        established
        (framework
          |>.fpu_near_return_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_quadratic_run_transfers_every_shared_near_return_claim
    (framework : NonlinearChainFramework T)
    (grounded :
      framework.toValidatedNumericalNearReturnContext
        |>.TheoryModelGroundedValidatedNumericalNearReturnAt
          framework.toValidatedNumericalNearReturnInterpretation
          .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
          framework.validatedNumericalNearReturnModel) :
    ∀ claim,
      (framework.toValidatedNumericalNearReturnContext
        |>.toTheoryModelContext
          framework.toValidatedNumericalNearReturnInterpretation
        |>.theoryEntails
          (validatedNumericalNearReturnTheoryAt
            FPUValidatedNumericalTheory.weaklyNonlinearChainExperiment
            framework.validatedNumericalNearReturnModel)
          claim ()) ∧
        (framework.toValidatedNumericalNearReturnContext
          |>.toTheoryModelContext
            framework.toValidatedNumericalNearReturnInterpretation
          |>.trueIn
            (validatedNumericalNearReturnWorldAt
              FPUValidatedNumericalWorld.selectedFiniteNonlinearChain
              framework.validatedNumericalNearReturnModel)
            claim ()) :=
  framework.toValidatedNumericalNearReturnContext
    |>.grounded_near_return_transfers_all_claims_to_theory_and_world
      grounded

theorem quadratic_run_realizes_validated_numerical_near_return
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalNearReturnContext
      |>.ValidatedNumericalNearReturnAt
        framework.validatedNumericalNearReturnModel :=
  framework.toValidatedNumericalNearReturnContext
    |>.established_near_return_exposes_validated_result
      (framework.quadratic_run_establishes_shared_validated_near_return
        setup protocol validation reliability quadraticSetup calculation)

theorem quadratic_run_realizes_validated_numerical_prediction
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.EstablishedValidatedNumericalPredictionAt
        framework.validatedNumericalModel := by
  have nearReturnEstablished :=
    framework.quadratic_run_establishes_shared_validated_near_return
      setup protocol validation reliability quadraticSetup calculation
  have established :
      framework.toValidatedNumericalPredictionContext
        |>.EstablishedValidatedNumericalPredictionAt
          framework.validatedNumericalModel := by
    simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
      ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
      using
        (framework.toValidatedNumericalNearReturnContext
          |>.established_near_return_realizes_validated_numerical_prediction_output
            nearReturnEstablished).1
  exact
    ⟨⟨framework.validated_numerical_model_retains_paper_semantics,
        established.1.2⟩,
      established.2⟩

theorem quadratic_run_realizes_selected_validated_numerical_result
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.SelectedNumericalResultAt
        framework.validatedNumericalModel := by
  simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
    ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
    using
      (framework.toValidatedNumericalNearReturnContext
        |>.established_near_return_realizes_validated_numerical_prediction_output
          (framework.quadratic_run_establishes_shared_validated_near_return
            setup protocol validation reliability quadraticSetup calculation)).2

/--
The selected quadratic run on reprint p. 981 and the total-energy and linear-
control checks on reprint p. 986 realize every direct relation in the shared
validated numerical-prediction model at the reported return state.
-/
theorem quadratic_run_exhibits_nonvacuous_shared_validated_numerical_prediction
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.validatedNumericalModel
      |>.NonvacuousValidatedNumericalPredictionAt := by
  simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
      ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
    using
      (framework.toValidatedNumericalNearReturnContext
        |>.established_near_return_exhibits_nonvacuous_validated_numerical_prediction
          (framework.quadratic_run_establishes_shared_validated_near_return
            setup protocol validation reliability quadraticSetup calculation))

theorem quadratic_run_realizes_scoped_computational_evidence
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    (framework.toValidatedNumericalPredictionContext
      |>.toComputationalEvidenceContext
      |>.ScopedComputationalEvidenceAt
        ValidatedNumericalPredictionContext.selectedValidatedNumericalCheck
          framework.validatedNumericalModel.run
            framework.validatedNumericalModel
              framework.validatedNumericalModel.reportedValue
                framework.validatedNumericalModel.reportedValue
                  framework.validatedNumericalModel.regime) :=
  framework.toValidatedNumericalPredictionContext
    |>.established_prediction_realizes_scoped_computational_evidence
      (framework.quadratic_run_realizes_validated_numerical_prediction
        setup protocol validation reliability quadraticSetup calculation)

theorem quadratic_run_realizes_every_shared_validated_numerical_claim
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    ∀ claim,
      framework.toValidatedNumericalPredictionContext
        |>.ValidatedNumericalClaimHoldsAt
          framework.validatedNumericalModel
          claim := by
  exact
    framework.toValidatedNumericalPredictionContext
      |>.established_prediction_realizes_every_shared_claim
        (framework.quadratic_run_realizes_validated_numerical_prediction
          setup protocol validation reliability quadraticSetup calculation)

theorem fpu_numerical_model_inputs_establish_theory_model_grounding
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun) :
    framework.toValidatedNumericalPredictionContext
      |>.TheoryModelGroundingAt
        framework.toValidatedNumericalInterpretation
        .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
        framework.validatedNumericalModel := by
  let numericalModel := framework.validatedNumericalModel
  have theoryUse :
      framework.toValidatedNumericalInterpretation
        |>.theoryUsesValidatedNumericalModel
          .weaklyNonlinearChainExperiment numericalModel :=
    ⟨rfl, rfl, setup⟩
  have represents :
      framework.toValidatedNumericalInterpretation
        |>.validatedNumericalModelRepresentsWorld
          numericalModel .selectedFiniteNonlinearChain :=
    ⟨rfl, rfl, setup⟩
  apply
    framework.toValidatedNumericalPredictionContext
      |>.theory_model_inputs_establish_grounding
        framework.toValidatedNumericalInterpretation
          .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
            numericalModel
  · exact
      ⟨rfl,
        ⟨⟨rfl, ⟨rfl, Or.inl rfl⟩, ⟨rfl, setup⟩⟩,
          ⟨Or.inl rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem quadratic_run_establishes_theory_model_grounded_numerical_prediction
    (framework : NonlinearChainFramework T)
    (setup :
      framework.FiniteNonlinearChainSetup
        framework.quadraticPureModeRun)
    (protocol :
      framework.NumericalProtocol framework.quadraticPureModeRun)
    (validation :
      framework.NumericalValidationCalculation
        framework.quadraticPureModeRun)
    (reliability :
      framework.NumericalReliabilityBridge
        framework.quadraticPureModeRun)
    (quadraticSetup : framework.QuadraticPureModeSetup)
    (calculation : framework.QuadraticRunCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.TheoryModelGroundedValidatedNumericalPredictionAt
        framework.toValidatedNumericalInterpretation
        .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
        framework.validatedNumericalModel := by
  have established :=
    framework.quadratic_run_realizes_validated_numerical_prediction
      setup protocol validation reliability quadraticSetup calculation
  exact
    framework.toValidatedNumericalPredictionContext
      |>.established_prediction_and_grounding_establish_grounded_prediction
        framework.toValidatedNumericalInterpretation
        established
        (framework
          |>.fpu_numerical_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_quadratic_run_transfers_every_shared_validated_numerical_claim
    (framework : NonlinearChainFramework T)
    (grounded :
      framework.toValidatedNumericalPredictionContext
        |>.TheoryModelGroundedValidatedNumericalPredictionAt
          framework.toValidatedNumericalInterpretation
          .weaklyNonlinearChainExperiment .selectedFiniteNonlinearChain
          framework.validatedNumericalModel) :
    ∀ claim,
      (framework.toValidatedNumericalPredictionContext
        |>.toTheoryModelContext framework.toValidatedNumericalInterpretation
        |>.theoryEntails
          (validatedNumericalTheoryAt
            FPUValidatedNumericalTheory.weaklyNonlinearChainExperiment
            framework.validatedNumericalModel)
          claim ()) ∧
        (framework.toValidatedNumericalPredictionContext
          |>.toTheoryModelContext
            framework.toValidatedNumericalInterpretation
          |>.trueIn
            (validatedNumericalWorldAt
              FPUValidatedNumericalWorld.selectedFiniteNonlinearChain
              framework.validatedNumericalModel)
            claim ()) :=
  framework.toValidatedNumericalPredictionContext
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world
      grounded

def FamilyObservationCalculation
    (framework : NonlinearChainFramework T) : Prop :=
  (∀ run,
    framework.SelectedRun run →
      framework.ValidatedNumericalExperiment run →
        framework.energyExchangeConfinedToFewModes run ∧
          framework.higherModesRemainSmallOverReportedRun run) ∧
    (framework.ValidatedNumericalExperiment framework.brokenLinearRun →
      framework.FigureNineKineticAverageEvidenceAt)

/-- The authors' finite mixing/thermalization assessment is distinct from
the modal calculation. This is not a theorem negating measure-theoretic mixing. -/
def FiniteMixingInterpretationBridge (framework : NonlinearChainFramework T) : Prop :=
  ∀ run, framework.SelectedRun run → framework.energyExchangeConfinedToFewModes run →
    framework.higherModesRemainSmallOverReportedRun run →
      ¬framework.mixingObservedOverRun run ∧ ¬framework.rapidThermalizationObservedOverRun run

def FiniteRunFamilyEvidence
    (framework : NonlinearChainFramework T) : Prop :=
  framework.SelectedRunFamilySetup ∧
    (∀ run,
      framework.SelectedRun run →
        framework.energyExchangeConfinedToFewModes run ∧
          framework.higherModesRemainSmallOverReportedRun run ∧
            ¬framework.mixingObservedOverRun run ∧
              ¬framework.rapidThermalizationObservedOverRun run) ∧
      framework.FigureNineKineticAverageEvidenceAt

theorem quadratic_cubic_and_broken_linear_runs_share_finite_nonmixing_evidence
    (framework : NonlinearChainFramework T)
    (familySetup : framework.SelectedRunFamilySetup)
    (quadratic :
      framework.ValidatedNumericalExperiment
        framework.quadraticPureModeRun)
    (cubic : framework.ValidatedNumericalExperiment framework.cubicRun)
    (broken :
      framework.ValidatedNumericalExperiment framework.brokenLinearRun)
    (calculation : framework.FamilyObservationCalculation)
    (interpretation : framework.FiniteMixingInterpretationBridge) :
    framework.FiniteRunFamilyEvidence := by
  refine ⟨familySetup, ?_, calculation.2 broken⟩
  intro run selected
  have validated : framework.ValidatedNumericalExperiment run := by
    rcases selected with rfl | rfl | rfl
    · exact quadratic
    · exact cubic
    · exact broken
  have observed := calculation.1 run selected validated
  exact ⟨observed.1, observed.2, interpretation run selected observed.1 observed.2⟩

def FigureNineKineticAverageDisagreementAt (framework : NonlinearChainFramework T) : Prop :=
  framework.FigureNineKineticAverageEvidenceAt ∧
    ¬(framework.modalHistory framework.brokenLinearRun).KineticAverageAgreementAt figureNineModeIndices
      (framework.observationWindow framework.brokenLinearRun).kineticTolerance
      (framework.observationWindow framework.brokenLinearRun).kineticAverageCutoff

theorem the_broken_linear_calculation_derives_the_figure_nine_kinetic_average_test
    (framework : NonlinearChainFramework T)
    (validated : framework.ValidatedNumericalExperiment framework.brokenLinearRun)
    (calculation : framework.FamilyObservationCalculation) :
    framework.FigureNineKineticAverageDisagreementAt := by
  have reported := calculation.2 validated
  refine ⟨reported, ?_⟩
  rcases reported with ⟨_force, _window, _modes, _positive, _finite, first, firstSelected, second, secondSelected, separated⟩
  exact (framework.modalHistory framework.brokenLinearRun).a_measured_kinetic_average_gap_rejects_agreement
    figureNineModeIndices _ _ first second firstSelected secondSelected separated

theorem the_family_record_excludes_instantaneous_equipartition_on_each_selected_run
    (framework : NonlinearChainFramework T) (evidence : framework.FiniteRunFamilyEvidence)
    (run : T.Run) (selected : framework.SelectedRun run) :
    ¬framework.equipartitionObservedOverRun run :=
  framework.actual_modal_histories_supply_the_equipartition_bridge run
    (evidence.2.1 run selected).1 (evidence.2.1 run selected).2.1

def UniversalRapidEquipartitionOnSelectedRuns
    (framework : NonlinearChainFramework T) : Prop :=
  ∀ run,
    framework.SelectedRun run →
      framework.rapidThermalizationObservedOverRun run

theorem finite_run_family_evidence_refutes_universal_rapid_equipartition_claim
    (framework : NonlinearChainFramework T)
    (evidence : framework.FiniteRunFamilyEvidence) :
    ¬framework.UniversalRapidEquipartitionOnSelectedRuns := by
  intro universal
  exact
    (evidence.2.1 framework.quadraticPureModeRun (Or.inl rfl)).2.2.2
      (universal framework.quadraticPureModeRun (Or.inl rfl))

def ScopeAssessment
    (framework : NonlinearChainFramework T) : Prop :=
  ¬framework.exactContinuousTrajectoryEstablished
      framework.quadraticPureModeRun ∧
    ¬framework.exactFullStateRecurrenceEstablished
        framework.quadraticPureModeRun ∧
      ¬framework.eventualEquipartitionExcluded
          framework.quadraticPureModeRun ∧
        ¬framework.ergodicityDisproved framework.quadraticPureModeRun ∧
          ¬framework.universalRapidThermalizationExcluded
            framework.selectedSystem

def QualifiedFiniteTimeConclusion
    (framework : NonlinearChainFramework T) : Prop :=
  framework.FiniteRunFamilyEvidence ∧
    ¬framework.UniversalRapidEquipartitionOnSelectedRuns ∧
      framework.ScopeAssessment

theorem finite_numerical_evidence_retains_exact_and_asymptotic_scope
    (framework : NonlinearChainFramework T)
    (evidence : framework.FiniteRunFamilyEvidence)
    (rejection :
      ¬framework.UniversalRapidEquipartitionOnSelectedRuns)
    (scope : framework.ScopeAssessment) :
    framework.QualifiedFiniteTimeConclusion :=
  ⟨evidence, rejection, scope⟩

def QuasiStateConjecture
    (framework : NonlinearChainFramework T) : Prop :=
  framework.quasiStateModel.SetupAt ∧
    framework.quasiStateModel.UniformFiniteDirectionClassesOn framework.quasiStateModel.nonvanishingOrbitDomain

def ConewiseQuasiStateConjecture
    (framework : NonlinearChainFramework T) : Prop :=
  framework.quasiStateModel.SetupAt ∧
    framework.quasiStateModel.FiniteValuesForEachConeOn framework.quasiStateModel.nonvanishingOrbitDomain

def QuasiStateInterpretation
    (framework : NonlinearChainFramework T) : Prop :=
  framework.QualifiedFiniteTimeConclusion →
    framework.linearComparison.DirectionConclusionAt → framework.QuasiStateConjecture

theorem finite_nonmixing_evidence_supports_only_the_declared_quasi_state_conjecture
    (framework : NonlinearChainFramework T)
    (conclusion : framework.QualifiedFiniteTimeConclusion)
    (linearComparison : framework.linearComparison.DirectionConclusionAt)
    (interpretation : framework.QuasiStateInterpretation) :
    framework.QuasiStateConjecture :=
  interpretation conclusion linearComparison

theorem the_uniform_quasi_state_proposal_supplies_the_conewise_proposal
    (framework : NonlinearChainFramework T) (proposal : framework.QuasiStateConjecture) :
    framework.ConewiseQuasiStateConjecture :=
  ⟨proposal.1, framework.quasiStateModel.uniform_finite_direction_classes_supply_conewise_finite_limits
    framework.quasiStateModel.nonvanishingOrbitDomain proposal.2⟩

/--
The original report's joining source retains the actual fixed-endpoint
quadratic nearest-neighbor equation, finite particle bound, a declared weak
force bound, finite-difference particle-coordinate protocol, Fourier modal-energy
analysis with its explicitly neglected nonlinear potential contribution,
independent energy checks and available linear controls, first-mode one-percent return, and
the finite-time rather than asymptotic scope of the conclusion.
-/
def fpuPredictionNearReturnHandoffDerivationObtains
    (framework : NonlinearChainFramework T) :
    FPUPredictionNearReturnHandoffDerivation → Prop
  | .fixedEndpointQuadraticChainApproximateModalEnergyAndFiniteReturn =>
      framework.fpuValidatedNearReturnDerivationObtains
          .finiteDifferenceModalEnergyValidationAndOnePercentReturn ∧
        framework.EquationOneQuadraticChainFormulaAt
            framework.quadraticPureModeRun ∧
          framework.SelectedModalEnergyFormulaAt ∧
            framework.FigureOneQuadraticRunParameters ∧
              framework.modalEnergyFormulaReadout.FirstModeOnePercentReturnAt ∧
          framework.finiteOneDimensionalChain framework.selectedSystem ∧
            framework.fixedEndpoints framework.selectedSystem ∧
              framework.nearestNeighborForces framework.selectedSystem ∧
                0 < framework.particleCount framework.quadraticPureModeRun ∧
                  framework.particleCount framework.quadraticPureModeRun ≤
                      64 ∧
                    framework.WeakNonlinearityAtMaximum
                        framework.quadraticPureModeRun ∧
                      framework.startsFromRest
                          framework.quadraticPureModeRun ∧
                        framework.startsFromSingleMode
                            framework.quadraticPureModeRun
                              framework.firstMode ∧
                          framework.finiteDifferenceEvolutionUsed
                              framework.quadraticPureModeRun ∧
                            framework.displacementEvolvedInParticleCoordinates
                                framework.quadraticPureModeRun ∧
                              framework.periodicallyFourierAnalyzed
                                  framework.quadraticPureModeRun ∧
                                framework.kineticAndPotentialModalEnergyComputed
                                    framework.quadraticPureModeRun ∧
                                  framework.nonlinearPotentialContributionNeglectedInModalEnergy
                                      framework.quadraticPureModeRun ∧
                                    framework.HamiltonianEnergyValidationAt
                                        framework.quadraticPureModeRun ∧
                                      framework.availableLinearControlsPass
                                          framework.quadraticPureModeRun ∧
                                        framework.numericallyReliableForReportedModalObservables
                                            framework.quadraticPureModeRun ∧
                                          framework.energyExchangeConfinedToFewModes
                                              framework.quadraticPureModeRun ∧
                                            framework.higherModesRemainSmallOverReportedRun
                                                framework.quadraticPureModeRun ∧
                                              framework.firstModeEnergyReturnsWithin
                                                  framework.quadraticPureModeRun
                                                    ((1 : Real) / 100) ∧
                                                framework.modeEnergyNearWithin
                                                    framework.firstMode
                                                      ((1 : Real) / 100)
                                                      (framework.stateAt
                                                        framework.quadraticPureModeRun
                                                          framework.initialTime)
                                                      (framework.stateAt
                                                        framework.quadraticPureModeRun
                                                          framework.reportedReturnTime) ∧
                                                  (¬framework.equipartitionObservedOverRun
                                                    framework.quadraticPureModeRun) ∧
                                                    framework.ScopeAssessment

/--
The report's actual chain equation, approximate modal-energy bookkeeping,
separately scoped numerical controls, and first-mode observable establish the
source-sensitive composition without identifying modal near-return with an
exact trajectory, exact full-state recurrence, or asymptotic nonergodicity.
-/
theorem
    fixed_endpoint_quadratic_chain_and_approximate_modal_energy_realize_source_sensitive_near_return
    (framework : NonlinearChainFramework T)
    (source :
      framework.fpuValidatedNearReturnDerivationObtains
        .finiteDifferenceModalEnergyValidationAndOnePercentReturn)
    (modalCalculation : framework.ModalEnergyFormulaCalculation)
    (figureOne : framework.FigureOneQuadraticRunParameters)
    (modalApproximation :
      framework.nonlinearPotentialContributionNeglectedInModalEnergy
        framework.quadraticPureModeRun)
    (equipartitionInterpretation :
      framework.EquipartitionInterpretationBridge)
    (scope : framework.ScopeAssessment) :
    framework.toValidatedNumericalNearReturnContext
      |>.SourceSensitivePredictionSupportedNumericalNearReturnAt
        framework.validatedNumericalModel
          framework.validatedNumericalNearReturnModel
          .finiteDifferenceModalEnergyValidationAndOnePercentReturn
          framework.fpuValidatedNearReturnDerivationObtains
          .finiteDifferenceModalEnergyValidationAndOnePercentReturn
          framework.fpuValidatedNearReturnDerivationObtains
          .fixedEndpointQuadraticChainApproximateModalEnergyAndFiniteReturn
          framework.fpuPredictionNearReturnHandoffDerivationObtains := by
  rcases source with
    ⟨setup, protocol, validation, reliability,
      quadraticSetup, calculation⟩
  have sourceRealized :
      framework.fpuValidatedNearReturnDerivationObtains
        .finiteDifferenceModalEnergyValidationAndOnePercentReturn :=
    ⟨setup, protocol, validation, reliability,
      quadraticSetup, calculation⟩
  have validated :=
    framework.setup_validation_and_bridge_establish_reliable_numerical_experiment
      framework.quadraticPureModeRun setup protocol validation reliability
  have result := calculation validated quadraticSetup
  have selectedFormula :=
    framework
      |>.quadratic_setup_and_modal_calculation_retain_printed_fourier_energy_formulas
        quadraticSetup modalCalculation
  have numericReturn :=
    framework.validated_quadratic_run_proves_numeric_one_percent_energy_return
      validated quadraticSetup calculation modalCalculation
  have noEquipartition :=
    equipartitionInterpretation framework.quadraticPureModeRun
      result.2.2.2.1 result.2.2.2.2.1
  have handoff :
      framework.fpuPredictionNearReturnHandoffDerivationObtains
        .fixedEndpointQuadraticChainApproximateModalEnergyAndFiniteReturn :=
    ⟨sourceRealized, quadraticSetup.2.2,
      selectedFormula, figureOne, numericReturn,
      setup.1, setup.2.1, setup.2.2.1,
      setup.2.2.2.2.2.1, setup.2.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2.2.1,
      quadraticSetup.2.1, protocol.1, protocol.2.1,
      protocol.2.2.1, protocol.2.2.2.1, modalApproximation,
      validated.2.2.1, validated.2.2.2.1,
      validated.2.2.2.2, result.2.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2, noEquipartition, scope⟩
  exact
    framework.toValidatedNumericalNearReturnContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_numerical_near_return
        FPUValidatedNearReturnDerivation.finiteDifferenceModalEnergyValidationAndOnePercentReturn
        framework.fpuValidatedNearReturnDerivationObtains
        FPUValidatedNearReturnDerivation.finiteDifferenceModalEnergyValidationAndOnePercentReturn
        framework.fpuValidatedNearReturnDerivationObtains
        FPUPredictionNearReturnHandoffDerivation.fixedEndpointQuadraticChainApproximateModalEnergyAndFiniteReturn
        framework.fpuPredictionNearReturnHandoffDerivationObtains
        framework.validated_numerical_model_retains_paper_semantics
        framework.validated_near_return_model_retains_paper_semantics
        rfl
        (framework
          |>.quadratic_run_exhibits_nonvacuous_shared_validated_near_return
            setup protocol validation reliability quadraticSetup calculation)
        (framework
          |>.finite_difference_modal_energy_inputs_realize_source_structural_validated_numerical_prediction_explanation
            sourceRealized)
        (framework
          |>.finite_difference_modal_energy_inputs_realize_source_structural_validated_near_return_explanation
            setup protocol validation reliability quadraticSetup calculation)
        handoff

namespace Countermodels

/-- The displayed equation (4) explicitly uses denominator 64. Its zero
sample is separate from the nonzero initial and return energy samples. -/
noncomputable def printedSixtyFourPointModalEnergyReadout :
    ModalEnergyFormulaReadout Unit Bool Unit where
  selectedRun := ()
  selectedFirstMode := ()
  selectedInitialState := false
  selectedReturnState := true
  latticePointCountValue := 64
  sineDenominatorValue := 64
  sampleCycleValue := 0
  sampleTimeValue := 0
  particleDisplacementValueAt := fun _ => 0
  particleVelocityValueAt := fun _ => 0
  modeAmplitudeValueAt := fun _ => 0
  modeVelocityValueAt := fun _ => 0
  particleEnergyValueAt := fun _ => 0
  modeEnergyValueAt := fun _ => 0
  selectedFirstModeInitialEnergyValue := 100
  selectedFirstModeReturnEnergyValue := 99
  reportedModalEnergyTotalValue := 0
  modalToPhysicalEnergyScaleValue := 1
  reportedTotalEnergyValue := 0
  omittedNonlinearPotentialEnergyValue := 0
  omittedPotentialFractionBoundValue := 1 / 100

theorem printed_sixty_four_point_fourier_and_modal_energy_formulas_are_inhabited :
    printedSixtyFourPointModalEnergyReadout.SourceFormulaAt ∧
      printedSixtyFourPointModalEnergyReadout.sineDenominatorValue = 64 ∧
        printedSixtyFourPointModalEnergyReadout.FirstModeOnePercentReturnAt := by
  norm_num [ModalEnergyFormulaReadout.SourceFormulaAt,
    ModalEnergyFormulaReadout.FormulaDomainAt,
    ModalEnergyFormulaReadout.EquationFourSineModeAt,
    ModalEnergyFormulaReadout.EquationFourVelocityAt,
    ModalEnergyFormulaReadout.EquationFiveParticleEnergyAt,
    ModalEnergyFormulaReadout.EquationFiveModalEnergyAt,
    ModalEnergyFormulaReadout.OmittedNonlinearPotentialAccountingAt,
    ModalEnergyFormulaReadout.FirstModeOnePercentReturnAt,
    printedSixtyFourPointModalEnergyReadout]

structure ReducedFPUFourierModalReadout where
  particleCountValue : Nat
  selectedParticleDisplacementValue : Real
  selectedSineProjectionFactorValue : Real
  modeAmplitudeValue : Real
  modeVelocityValue : Real
  squaredHalfAngleFactorValue : Real
  reportedModeEnergyValue : Real
  reportedModalEnergySumValue : Real
  omittedNonlinearPotentialEnergyValue : Real
  actualConservedTotalEnergyValue : Real
  totalEnergyDriftValue : Real
  linearControlRelativeErrorValue : Real

namespace ReducedFPUFourierModalReadout

def HasFiniteSourceChain
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  0 < readout.particleCountValue ∧ readout.particleCountValue ≤ 64

def HasPrintedSineProjection
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  readout.modeAmplitudeValue =
    readout.selectedParticleDisplacementValue *
      readout.selectedSineProjectionFactorValue

def HasPrintedModalEnergy
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  readout.reportedModeEnergyValue =
    (1 / 2 : Real) * readout.modeVelocityValue ^ 2 +
      2 * readout.modeAmplitudeValue ^ 2 *
        readout.squaredHalfAngleFactorValue

def HasApproximateModalAccounting
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  readout.actualConservedTotalEnergyValue =
      readout.reportedModalEnergySumValue +
        readout.omittedNonlinearPotentialEnergyValue ∧
    |readout.omittedNonlinearPotentialEnergyValue| ≤
      (1 / 20 : Real) * |readout.actualConservedTotalEnergyValue|

def HasExactModalTotalEnergyIdentity
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  readout.reportedModalEnergySumValue =
    readout.actualConservedTotalEnergyValue

def HasIndependentTotalEnergyControl
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  |readout.totalEnergyDriftValue| ≤ (1 / 100 : Real)

def HasIndependentLinearControl
    (readout : ReducedFPUFourierModalReadout) : Prop :=
  |readout.linearControlRelativeErrorValue| ≤ (1 / 100 : Real)

end ReducedFPUFourierModalReadout

open ReducedFPUFourierModalReadout

noncomputable def sourceFourierModalEnergyReadout :
    ReducedFPUFourierModalReadout where
  particleCountValue := 32
  selectedParticleDisplacementValue := 2
  selectedSineProjectionFactorValue := 1
  modeAmplitudeValue := 2
  modeVelocityValue := 0
  squaredHalfAngleFactorValue := 1 / 2
  reportedModeEnergyValue := 4
  reportedModalEnergySumValue := 100
  omittedNonlinearPotentialEnergyValue := 2
  actualConservedTotalEnergyValue := 102
  totalEnergyDriftValue := 0
  linearControlRelativeErrorValue := 1 / 100

theorem printed_fourier_projection_modal_energy_and_nonzero_correction_are_inhabited :
    sourceFourierModalEnergyReadout.HasFiniteSourceChain ∧
      sourceFourierModalEnergyReadout.HasPrintedSineProjection ∧
        sourceFourierModalEnergyReadout.HasPrintedModalEnergy ∧
          sourceFourierModalEnergyReadout.HasApproximateModalAccounting ∧
            sourceFourierModalEnergyReadout.HasIndependentTotalEnergyControl ∧
              sourceFourierModalEnergyReadout.HasIndependentLinearControl ∧
                sourceFourierModalEnergyReadout.omittedNonlinearPotentialEnergyValue ≠
                  0 := by
  norm_num [HasFiniteSourceChain, HasPrintedSineProjection,
    HasPrintedModalEnergy, HasApproximateModalAccounting,
    HasIndependentTotalEnergyControl, HasIndependentLinearControl,
    sourceFourierModalEnergyReadout]
  all_goals rfl

noncomputable def finiteChainWithoutPrintedSineProjection :
    ReducedFPUFourierModalReadout :=
  { sourceFourierModalEnergyReadout with modeAmplitudeValue := 3 }

theorem finite_chain_setup_does_not_supply_printed_fourier_projection :
    finiteChainWithoutPrintedSineProjection.HasFiniteSourceChain ∧
      ¬finiteChainWithoutPrintedSineProjection.HasPrintedSineProjection := by
  norm_num [HasFiniteSourceChain, HasPrintedSineProjection,
    finiteChainWithoutPrintedSineProjection, sourceFourierModalEnergyReadout]

noncomputable def sineProjectionWithoutPrintedModalEnergy :
    ReducedFPUFourierModalReadout :=
  { sourceFourierModalEnergyReadout with reportedModeEnergyValue := 5 }

theorem printed_sine_projection_does_not_supply_printed_modal_energy :
    sineProjectionWithoutPrintedModalEnergy.HasPrintedSineProjection ∧
      ¬sineProjectionWithoutPrintedModalEnergy.HasPrintedModalEnergy := by
  constructor
  · norm_num [HasPrintedSineProjection,
      sineProjectionWithoutPrintedModalEnergy, sourceFourierModalEnergyReadout]
  · intro printedEnergy
    norm_num [HasPrintedModalEnergy, sineProjectionWithoutPrintedModalEnergy,
      sourceFourierModalEnergyReadout] at printedEnergy
    exact (by norm_num : (5 : Real) ≠ 4) printedEnergy

theorem omitted_nonlinear_potential_separates_modal_sum_from_exact_total_energy :
    sourceFourierModalEnergyReadout.HasApproximateModalAccounting ∧
      sourceFourierModalEnergyReadout.HasIndependentTotalEnergyControl ∧
        ¬sourceFourierModalEnergyReadout.HasExactModalTotalEnergyIdentity := by
  norm_num [HasApproximateModalAccounting, HasIndependentTotalEnergyControl,
    HasExactModalTotalEnergyIdentity, sourceFourierModalEnergyReadout]

noncomputable def accurateLinearControlWithoutConservedTotalEnergy :
    ReducedFPUFourierModalReadout :=
  { sourceFourierModalEnergyReadout with totalEnergyDriftValue := 1 }

theorem accurate_linear_control_does_not_imply_total_energy_conservation :
    accurateLinearControlWithoutConservedTotalEnergy.HasIndependentLinearControl ∧
      ¬HasIndependentTotalEnergyControl
        accurateLinearControlWithoutConservedTotalEnergy := by
  norm_num [HasIndependentLinearControl, HasIndependentTotalEnergyControl,
    accurateLinearControlWithoutConservedTotalEnergy,
    sourceFourierModalEnergyReadout]

noncomputable def conservedTotalEnergyWithoutAccurateLinearControl :
    ReducedFPUFourierModalReadout :=
  { sourceFourierModalEnergyReadout with linearControlRelativeErrorValue := 1 }

theorem total_energy_conservation_does_not_imply_accurate_linear_control :
    HasIndependentTotalEnergyControl
        conservedTotalEnergyWithoutAccurateLinearControl ∧
      ¬HasIndependentLinearControl
        conservedTotalEnergyWithoutAccurateLinearControl := by
  norm_num [HasIndependentTotalEnergyControl, HasIndependentLinearControl,
    conservedTotalEnergyWithoutAccurateLinearControl,
    sourceFourierModalEnergyReadout]

structure ReducedFigureOneRunReadout where
  particleCountValue : Nat
  quadraticCoefficientValue : Real
  timeStepValue : Real
  reportedApproximateCycleCountValue : Nat
  actualExecutedCycleCountValue : Nat
  displayedModeCountValue : Nat
  higherModeUpperBoundValue : Real

namespace ReducedFigureOneRunReadout

def HasFiniteSourceChain
    (readout : ReducedFigureOneRunReadout) : Prop :=
  0 < readout.particleCountValue ∧ readout.particleCountValue ≤ 64

def HasFigureOneParticleCount
    (readout : ReducedFigureOneRunReadout) : Prop :=
  readout.particleCountValue = 32

def HasFigureOneQuadraticCoefficient
    (readout : ReducedFigureOneRunReadout) : Prop :=
  readout.quadraticCoefficientValue = (1 / 4 : Real)

def HasFigureOneTimeStep
    (readout : ReducedFigureOneRunReadout) : Prop :=
  IntegrationClock.FigureOneStepAt readout.timeStepValue

def HasFigureOneRoundedCycleCount
    (readout : ReducedFigureOneRunReadout) : Prop :=
  readout.reportedApproximateCycleCountValue = 30000

def HasExactlyThirtyThousandExecutedCycles
    (readout : ReducedFigureOneRunReadout) : Prop :=
  readout.actualExecutedCycleCountValue = 30000

/-- The reported count would give this exact duration only if it matched
the actual executed count. Both durations use the actual positive step. -/
def HasExactlyReportedElapsedTime
    (readout : ReducedFigureOneRunReadout) : Prop :=
  IntegrationClock.elapsedTime readout.timeStepValue readout.actualExecutedCycleCountValue =
    IntegrationClock.elapsedTime readout.timeStepValue readout.reportedApproximateCycleCountValue

def HasFigureOneDisplayedModeProfile
    (readout : ReducedFigureOneRunReadout) : Prop :=
  readout.displayedModeCountValue = 5 ∧
    readout.higherModeUpperBoundValue = 20

def HasFullFigureOneParameters
    (readout : ReducedFigureOneRunReadout) : Prop :=
  readout.HasFigureOneParticleCount ∧
    readout.HasFigureOneQuadraticCoefficient ∧
      readout.HasFigureOneTimeStep ∧
        readout.HasFigureOneRoundedCycleCount ∧
          readout.HasFigureOneDisplayedModeProfile

end ReducedFigureOneRunReadout

open ReducedFigureOneRunReadout

noncomputable def sourceFigureOneQuadraticRunReadout :
    ReducedFigureOneRunReadout where
  particleCountValue := 32
  quadraticCoefficientValue := 1 / 4
  timeStepValue := Real.sqrt (1 / 8)
  reportedApproximateCycleCountValue := 30000
  actualExecutedCycleCountValue := 30017
  displayedModeCountValue := 5
  higherModeUpperBoundValue := 20

theorem figure_one_printed_quadratic_run_parameters_are_inhabited :
    sourceFigureOneQuadraticRunReadout.HasFullFigureOneParameters := by
  exact ⟨rfl, rfl, IntegrationClock.the_printed_positive_step_is_realized,
    rfl, rfl, rfl⟩

noncomputable def sixtyFourParticleChainWithFigureOneOtherParameters :
    ReducedFigureOneRunReadout :=
  { sourceFigureOneQuadraticRunReadout with particleCountValue := 64 }

theorem finite_source_chain_does_not_fix_figure_one_particle_count :
    sixtyFourParticleChainWithFigureOneOtherParameters.HasFiniteSourceChain ∧
      ¬HasFigureOneParticleCount
        sixtyFourParticleChainWithFigureOneOtherParameters := by
  norm_num [ReducedFigureOneRunReadout.HasFiniteSourceChain,
    HasFigureOneParticleCount, sixtyFourParticleChainWithFigureOneOtherParameters,
    sourceFigureOneQuadraticRunReadout]

noncomputable def figureOneQuadraticCoefficientWithWrongTimeStep :
    ReducedFigureOneRunReadout :=
  { sourceFigureOneQuadraticRunReadout with timeStepValue := 1 / 4 }

theorem figure_one_quadratic_coefficient_does_not_fix_integration_timestep :
    HasFigureOneQuadraticCoefficient
        figureOneQuadraticCoefficientWithWrongTimeStep ∧
      ¬figureOneQuadraticCoefficientWithWrongTimeStep.HasFigureOneTimeStep := by
  norm_num [HasFigureOneQuadraticCoefficient, HasFigureOneTimeStep,
    IntegrationClock.FigureOneStepAt, figureOneQuadraticCoefficientWithWrongTimeStep,
    sourceFigureOneQuadraticRunReadout]

theorem approximately_thirty_thousand_reported_cycles_need_not_be_exact :
    sourceFigureOneQuadraticRunReadout.HasFigureOneRoundedCycleCount ∧
      ¬HasExactlyThirtyThousandExecutedCycles
        sourceFigureOneQuadraticRunReadout := by
  norm_num [HasFigureOneRoundedCycleCount,
    HasExactlyThirtyThousandExecutedCycles, sourceFigureOneQuadraticRunReadout]

/-- The count 30,017 is a constructed diagnostic, not the original run's
claimed executed count; the report gives only an approximate count. -/
theorem the_reported_cycle_count_and_actual_step_do_not_fix_exact_elapsed_time :
    sourceFigureOneQuadraticRunReadout.HasFigureOneRoundedCycleCount ∧
      sourceFigureOneQuadraticRunReadout.HasFigureOneTimeStep ∧
        ¬sourceFigureOneQuadraticRunReadout.HasExactlyReportedElapsedTime := by
  refine ⟨rfl, IntegrationClock.the_printed_positive_step_is_realized, ?_⟩
  change IntegrationClock.elapsedTime (Real.sqrt (1 / 8)) 30017 ≠
    IntegrationClock.elapsedTime (Real.sqrt (1 / 8)) 30000
  exact ne_of_gt IntegrationClock.a_reported_rounded_count_does_not_fix_the_actual_elapsed_time

structure ReducedEquationOneQuadraticChainModel where
  particleCountValue : Nat
  initialModeValue : Nat
  reportedCycleCountValue : Nat
  accelerationValue : Nat
  linearForceValue : Nat
  nonlinearForceValue : Nat
  leftEndpointValue : Nat
  rightEndpointValue : Nat

def hasNamedQuadraticRun
    (model : ReducedEquationOneQuadraticChainModel) : Prop :=
  0 < model.particleCountValue ∧
    model.particleCountValue ≤ 64 ∧
      model.initialModeValue = 1 ∧
        10000 ≤ model.reportedCycleCountValue ∧
          0 < model.linearForceValue ∧
            0 < model.nonlinearForceValue ∧
              10 * model.nonlinearForceValue ≤ model.linearForceValue

def retainsEquationOneQuadraticChain
    (model : ReducedEquationOneQuadraticChainModel) : Prop :=
  model.accelerationValue =
      model.linearForceValue + model.nonlinearForceValue ∧
    model.leftEndpointValue = 0 ∧
      model.rightEndpointValue = 0

def wrongEquationOneQuadraticChainModel :
    ReducedEquationOneQuadraticChainModel :=
  { accelerationValue := 0
    particleCountValue := 32
    initialModeValue := 1
    reportedCycleCountValue := 30000
    linearForceValue := 10
    nonlinearForceValue := 1
    leftEndpointValue := 1
    rightEndpointValue := 1 }

theorem named_quadratic_run_does_not_supply_equation_one_formula :
    hasNamedQuadraticRun wrongEquationOneQuadraticChainModel ∧
      ¬retainsEquationOneQuadraticChain
        wrongEquationOneQuadraticChainModel := by
  norm_num [hasNamedQuadraticRun, retainsEquationOneQuadraticChain,
    wrongEquationOneQuadraticChainModel]


open ModalHistory
noncomputable section

/-- Four modal phase coordinates with equal total energy. These records
test finite-observation inference, not the nonlinear FPU equations. -/
def concentratedPhase (mode : Nat) : ModalPhase := (0, if mode = 1 then 4 else 0)
def balancedPhase (_mode : Nat) : ModalPhase := (0, 2)

def concentratedHistory : ModalHistory where
  activeModes := {1, 2, 3, 4}
  sineDenominator := 5
  phase := fun _ => concentratedPhase

def continuedHistory (cutoff : Nat) : ModalHistory where
  activeModes := {1, 2, 3, 4}
  sineDenominator := 5
  phase := fun cycle => if cycle ≤ cutoff then concentratedPhase else balancedPhase

def balancedHistory : ModalHistory where
  activeModes := {1, 2, 3, 4}
  sineDenominator := 5
  phase := fun _ => balancedPhase

theorem the_concentrated_mode_energies_are_computed (cycle mode : Nat) :
    concentratedHistory.modeEnergy cycle mode = if mode = 1 then 8 else 0 := by
  by_cases first : mode = 1 <;>
    norm_num [modeEnergy, kineticEnergy, concentratedHistory, concentratedPhase, first]
  rfl

theorem the_balanced_mode_energies_are_computed (cycle mode : Nat) :
    balancedHistory.modeEnergy cycle mode = 2 := by
  norm_num [modeEnergy, kineticEnergy, balancedHistory, balancedPhase]
  rfl

theorem the_continued_mode_energies_are_computed (cutoff cycle mode : Nat) :
    (continuedHistory cutoff).modeEnergy cycle mode =
      if cycle ≤ cutoff then (if mode = 1 then 8 else 0) else 2 := by
  by_cases inside : cycle ≤ cutoff <;> by_cases first : mode = 1 <;>
    norm_num [modeEnergy, kineticEnergy, continuedHistory, concentratedPhase, balancedPhase, inside, first] <;> rfl

theorem both_histories_have_the_same_positive_conserved_modal_energy (cutoff cycle : Nat) :
    concentratedHistory.totalModalEnergy cycle = 8 ∧
      (continuedHistory cutoff).totalModalEnergy cycle = 8 := by
  constructor
  · norm_num [totalModalEnergy, concentratedHistory, sum_range_succ, modeEnergy, kineticEnergy, concentratedPhase]
    rfl
  · by_cases inside : cycle ≤ cutoff <;>
      norm_num [totalModalEnergy, continuedHistory, sum_range_succ, modeEnergy, kineticEnergy,
        concentratedPhase, balancedPhase, inside]
    · rfl
    · change (4 : Real) * 2 = 8
      norm_num

theorem the_continuation_preserves_every_phase_sample_in_the_finite_record (cutoff : Nat) :
    concentratedHistory.SameFiniteRecordAt (continuedHistory cutoff) cutoff := by
  refine ⟨rfl, rfl, ?_⟩
  intro cycle inside mode _
  simp [concentratedHistory, continuedHistory, inside]

theorem the_concentrated_record_is_not_modally_equipartitioned (cycle : Nat) :
    ¬concentratedHistory.ModalEquipartitionAt 0 cycle := by
  intro equal
  have first := equal.2 1 (by simp [concentratedHistory])
  have total := (both_histories_have_the_same_positive_conserved_modal_energy 0 cycle).1
  rw [the_concentrated_mode_energies_are_computed] at first
  rw [meanModalEnergy, total] at first
  norm_num [concentratedHistory] at first
  change (8 : Real) - 2 = 0 at first
  norm_num at first

theorem the_continuation_is_modally_equipartitioned_after_the_record (cutoff : Nat) :
    (continuedHistory cutoff).ModalEquipartitionAt 0 (cutoff + 1) := by
  refine ⟨le_rfl, ?_⟩
  intro mode _
  rw [the_continued_mode_energies_are_computed]
  have total := (both_histories_have_the_same_positive_conserved_modal_energy cutoff (cutoff + 1)).2
  rw [meanModalEnergy, total]
  norm_num [continuedHistory]
  change (2 : Real) - 2 = 0
  norm_num

theorem the_concentrated_record_has_actual_unequal_kinetic_averages
    (cycles : Nat) (positive : 0 < cycles) :
    concentratedHistory.kineticAverage cycles 1 = 8 ∧
      concentratedHistory.kineticAverage cycles 2 = 0 := by
  have nonzero : (cycles : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  norm_num [kineticAverage, kineticEnergy, concentratedHistory, concentratedPhase, nonzero]
  rfl

theorem the_continued_kinetic_average_is_computed (cutoff extra mode : Nat) :
    (continuedHistory cutoff).kineticAverage (cutoff + extra) mode =
      ((cutoff : Real) * (if mode = 1 then 8 else 0) + (extra : Real) * 2) / (cutoff + extra : Nat) := by
  have firstSum (mode : Nat) :
      (∑ sample ∈ range cutoff, (continuedHistory cutoff).kineticEnergy (sample + 1) mode) =
        (cutoff : Real) * (if mode = 1 then 8 else 0) := by
    calc
      _ = ∑ _sample ∈ range cutoff, (if mode = 1 then (8 : Real) else 0) := by
        apply sum_congr rfl
        intro sample member
        have inside : sample + 1 ≤ cutoff := by have := mem_range.mp member; omega
        by_cases first : mode = 1 <;> norm_num [kineticEnergy, continuedHistory, inside, concentratedPhase, first]
        rfl
      _ = _ := by simp
  have secondSum (mode : Nat) :
      (∑ sample ∈ range extra, (continuedHistory cutoff).kineticEnergy (cutoff + sample + 1) mode) =
        (extra : Real) * 2 := by
    calc
      _ = ∑ _sample ∈ range extra, (2 : Real) := by
        apply sum_congr rfl
        intro sample _
        have outside : ¬cutoff + sample + 1 ≤ cutoff := by omega
        norm_num [kineticEnergy, continuedHistory, outside, balancedPhase]
        rfl
      _ = _ := by simp
  unfold kineticAverage
  rw [sum_range_add, firstSum, secondSum]

theorem all_continued_kinetic_averages_actually_converge_to_the_same_value
    (cutoff mode : Nat) :
    Tendsto (fun cycles => (continuedHistory cutoff).kineticAverage cycles mode) atTop (𝓝 2) := by
  have ratio : Tendsto (fun cycles : Nat =>
      (cutoff : Real) * ((if mode = 1 then 8 else 0) - 2) / (cycles : Real)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have limit : Tendsto (fun cycles : Nat =>
      (2 : Real) + (cutoff : Real) * ((if mode = 1 then 8 else 0) - 2) / (cycles : Real)) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add ratio
  simp only [add_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (cutoff + 1)] with cycles beyond
  have cutoffBound : cutoff ≤ cycles := by omega
  have positive : (cycles : Real) ≠ 0 := by exact_mod_cast (show cycles ≠ 0 by omega)
  have decomposition : cutoff + (cycles - cutoff) = cycles := Nat.add_sub_of_le cutoffBound
  have computed := the_continued_kinetic_average_is_computed cutoff (cycles - cutoff) mode
  rw [decomposition, Nat.cast_sub cutoffBound] at computed
  rw [computed]
  field_simp
  ring

theorem finite_non_equipartition_is_compatible_with_later_equipartition
    (cutoff : Nat) (positive : 0 < cutoff) :
    concentratedHistory.SameFiniteRecordAt (continuedHistory cutoff) cutoff ∧
      (∀ cycle, concentratedHistory.totalModalEnergy cycle = 8 ∧
        (continuedHistory cutoff).totalModalEnergy cycle = 8) ∧
      ¬concentratedHistory.KineticAverageAgreementAt {1, 2} 0 cutoff ∧
      (continuedHistory cutoff).ModalEquipartitionAt 0 (cutoff + 1) ∧
      ∀ mode, Tendsto (fun cycles => (continuedHistory cutoff).kineticAverage cycles mode) atTop (𝓝 2) := by
  refine ⟨the_continuation_preserves_every_phase_sample_in_the_finite_record cutoff,
    both_histories_have_the_same_positive_conserved_modal_energy cutoff, ?_,
    the_continuation_is_modally_equipartitioned_after_the_record cutoff,
    all_continued_kinetic_averages_actually_converge_to_the_same_value cutoff⟩
  apply concentratedHistory.a_measured_kinetic_average_gap_rejects_agreement {1, 2} 0 cutoff 1 2
    (by simp) (by simp)
  rw [(the_concentrated_record_has_actual_unequal_kinetic_averages cutoff positive).1,
    (the_concentrated_record_has_actual_unequal_kinetic_averages cutoff positive).2]
  norm_num

def comparisonHistory (run : Fin 4) : ModalHistory :=
  if run.val < 3 then concentratedHistory else balancedHistory

theorem the_balanced_record_has_actual_modal_equipartition (cycle : Nat) :
    balancedHistory.ModalEquipartitionAt 0 cycle := by
  refine ⟨le_rfl, ?_⟩
  intro mode _
  rw [the_balanced_mode_energies_are_computed]
  have total : balancedHistory.totalModalEnergy cycle = 8 := by
    norm_num [totalModalEnergy, balancedHistory, sum_range_succ, modeEnergy, kineticEnergy, balancedPhase]
    change (4 : Real) * 2 = 8
    norm_num
  rw [meanModalEnergy, total]
  norm_num [balancedHistory]
  change (2 : Real) - 2 = 0
  norm_num

theorem selected_run_evidence_does_not_establish_universal_nonthermalization (cycles : Nat) :
    (∀ run : Fin 4, run.val < 3 → ¬(comparisonHistory run).ModalEquipartitionAt 0 cycles) ∧
      ¬(∀ run : Fin 4, ¬(comparisonHistory run).ModalEquipartitionAt 0 cycles) := by
  constructor
  · intro run selected
    simpa [comparisonHistory, selected] using the_concentrated_record_is_not_modally_equipartitioned cycles
  · intro universal
    have rejected := universal 3
    simp only [comparisonHistory, show ¬(3 : Fin 4).val < 3 by decide, if_false] at rejected
    exact rejected (the_balanced_record_has_actual_modal_equipartition cycles)

theorem individual_high_mode_bounds_do_not_supply_low_mode_concentration (cycle : Nat) :
    (∀ mode, 1 < mode → mode ≤ 4 → balancedHistory.modeEnergy cycle mode ≤ 20) ∧
      balancedHistory.ModalEquipartitionAt 0 cycle ∧
        ¬balancedHistory.LowModeConcentrationAt 1 0 cycle := by
  refine ⟨?_, the_balanced_record_has_actual_modal_equipartition cycle, ?_⟩
  · intro mode _ _
    rw [the_balanced_mode_energies_are_computed]
    norm_num
  · intro concentrated
    exact (balancedHistory.actual_low_mode_concentration_excludes_modal_equipartition 1 0 cycle concentrated)
      (the_balanced_record_has_actual_modal_equipartition cycle)

def equalTotalUnequalKineticHistory : ModalHistory where
  activeModes := {1, 2}
  sineDenominator := 4
  phase := fun _ mode => if mode = 1 then (0, 2) else (Real.sqrt 2, 0)

theorem the_equal_total_mode_energies_have_different_kinetic_parts (cycle : Nat) :
    equalTotalUnequalKineticHistory.modeEnergy cycle 1 = 2 ∧
      equalTotalUnequalKineticHistory.modeEnergy cycle 2 = 2 ∧
      equalTotalUnequalKineticHistory.kineticEnergy cycle 1 = 2 ∧
      equalTotalUnequalKineticHistory.kineticEnergy cycle 2 = 0 := by
  norm_num [modeEnergy, kineticEnergy, equalTotalUnequalKineticHistory, Real.sin_pi_div_two]
  rw [show Real.pi * 2 / 8 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  refine ⟨rfl, ?_, rfl⟩
  norm_num [div_pow, Real.sq_sqrt]
  rfl

theorem the_modal_record_controls_have_nonempty_physical_mode_domains (cutoff : Nat) :
    concentratedHistory.ModeDomainAt ∧ (continuedHistory cutoff).ModeDomainAt ∧
      balancedHistory.ModeDomainAt ∧ equalTotalUnequalKineticHistory.ModeDomainAt := by
  norm_num [ModeDomainAt, concentratedHistory, continuedHistory, balancedHistory, equalTotalUnequalKineticHistory]

def oddSectorHistory : ModalHistory where
  activeModes := {1, 3}
  sineDenominator := 4
  phase := fun _ mode => (0, if mode = 1 ∨ mode = 3 then 2 else 0)

def enlargedSectorHistory : ModalHistory := { oddSectorHistory with activeModes := {1, 2, 3} }

theorem the_odd_sector_record_has_its_actual_mode_energies (cycle mode : Nat) :
    oddSectorHistory.modeEnergy cycle mode = if mode = 1 ∨ mode = 3 then 2 else 0 := by
  by_cases selected : mode = 1 ∨ mode = 3 <;>
    norm_num [modeEnergy, kineticEnergy, oddSectorHistory, selected]
  rfl

theorem including_an_inactive_mode_changes_the_actual_equipartition_test (cycle : Nat) :
    oddSectorHistory.ModeDomainAt ∧ oddSectorHistory.ModalEquipartitionAt 0 cycle ∧
      oddSectorHistory.phase = enlargedSectorHistory.phase ∧
      ¬enlargedSectorHistory.ModalEquipartitionAt 0 cycle := by
  have total : oddSectorHistory.totalModalEnergy cycle = 4 := by
    norm_num [totalModalEnergy, oddSectorHistory, modeEnergy, kineticEnergy]
    change (2 : Real) + 2 = 4
    norm_num
  refine ⟨by norm_num [ModeDomainAt, oddSectorHistory], ?_, rfl, ?_⟩
  · refine ⟨le_rfl, ?_⟩
    intro mode selected
    have actual : mode = 1 ∨ mode = 3 := by simpa [oddSectorHistory] using selected
    rw [the_odd_sector_record_has_its_actual_mode_energies, if_pos actual, meanModalEnergy, total]
    norm_num [oddSectorHistory]
    change (2 : Real) - 2 = 0
    norm_num
  · intro equal
    have missing := equal.2 2 (by simp [enlargedSectorHistory])
    have enlargedTotal : enlargedSectorHistory.totalModalEnergy cycle = 4 := by
      norm_num [totalModalEnergy, enlargedSectorHistory, oddSectorHistory, modeEnergy, kineticEnergy]
      change (2 : Real) + 2 = 4
      norm_num
    rw [meanModalEnergy, enlargedTotal] at missing
    norm_num [modeEnergy, kineticEnergy, enlargedSectorHistory, oddSectorHistory] at missing

theorem equal_instantaneous_modal_energies_do_not_supply_equal_kinetic_averages
    (cycles : Nat) (positive : 0 < cycles) :
    (∀ cycle, equalTotalUnequalKineticHistory.modeEnergy cycle 1 =
      equalTotalUnequalKineticHistory.modeEnergy cycle 2) ∧
      ¬equalTotalUnequalKineticHistory.KineticAverageAgreementAt {1, 2} 0 cycles := by
  refine ⟨fun cycle => (the_equal_total_mode_energies_have_different_kinetic_parts cycle).1.trans
    (the_equal_total_mode_energies_have_different_kinetic_parts cycle).2.1.symm, ?_⟩
  apply equalTotalUnequalKineticHistory.a_measured_kinetic_average_gap_rejects_agreement
    {1, 2} 0 cycles 1 2 (by simp) (by simp)
  have nonzero : (cycles : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  have first : equalTotalUnequalKineticHistory.kineticAverage cycles 1 = 2 := by
    norm_num [kineticAverage, kineticEnergy, equalTotalUnequalKineticHistory, nonzero]
    rfl
  have second : equalTotalUnequalKineticHistory.kineticAverage cycles 2 = 0 := by
    simp [kineticAverage, kineticEnergy, equalTotalUnequalKineticHistory]
  rw [first, second]
  norm_num

def exactLinearControl : LinearModeControl where
  modeNumber := 1
  step := 1
  lastCycle := 10000
  samples := {0, 10000}
  frequency := 1
  initialAmplitude := 2
  numericalDisplacement := fun cycle => 2 * Real.cos (cycle : Real)
  tolerance := 1 / 100
  percentageRoundingBudget := 0

theorem the_selected_linear_control_passes_its_actual_displacement_comparison : exactLinearControl.CheckedAt := by
  norm_num [LinearModeControl.CheckedAt, exactLinearControl, LinearModeControl.referenceDisplacement]

def partialControlFamily (run : Fin 3) : Option LinearModeControl :=
  if run.val = 0 then some exactLinearControl else none

theorem some_actual_linear_controls_do_not_supply_a_control_for_every_run :
    (∃ run : Fin 3, partialControlFamily run = some exactLinearControl) ∧
      (∀ run control, partialControlFamily run = some control → control.CheckedAt) ∧
        ¬(∀ run : Fin 3, ∃ control, partialControlFamily run = some control) := by
  refine ⟨⟨0, rfl⟩, ?_, ?_⟩
  · intro run control available
    by_cases selected : run.val = 0
    · simp only [partialControlFamily, selected, if_true, Option.some.injEq] at available
      subst control
      exact the_selected_linear_control_passes_its_actual_displacement_comparison
    · simp [partialControlFamily, selected] at available
  · intro everyRun
    obtain ⟨control, available⟩ := everyRun 1
    simp [partialControlFamily] at available

def quadraticControlBondForce (stretch : Real) : Real := stretch + stretch ^ 2 / 4

theorem a_genuinely_weak_quadratic_force_does_not_have_an_exact_one_tenth_ratio :
    (∀ stretch : Real, |stretch| ≤ 1 / 2 →
      |quadraticControlBondForce stretch - stretch| ≤ (1 / 8) * |stretch|) ∧
      |quadraticControlBondForce (1 / 2) - 1 / 2| / (1 / 2) = 1 / 8 ∧
      |quadraticControlBondForce (1 / 2) - 1 / 2| / (1 / 2) ≠ 1 / 10 := by
  refine ⟨?_, by norm_num [quadraticControlBondForce], by norm_num [quadraticControlBondForce]⟩
  intro stretch bound
  have residual : |quadraticControlBondForce stretch - stretch| = |stretch| ^ 2 / 4 := by
    simp [quadraticControlBondForce, abs_div, abs_pow]
  rw [residual]
  nlinarith [abs_nonneg stretch]

def oscillatorEnergy (state : ModalPhase) : Real := (state.1 ^ 2 + state.2 ^ 2) / 2

def oscillatorFlow (time : Real) (state : ModalPhase) : ModalPhase :=
  (state.1 * Real.cos time + state.2 * Real.sin time,
    state.2 * Real.cos time - state.1 * Real.sin time)

def oscillatorInitial : ModalPhase := (1, 0)

def oscillatorReturnContext : PhysicsLogic.Paradigm.EntropyAndIrreversibility.EvolutionReturnContext ModalPhase Real where
  evolves := fun time initial final => final = oscillatorFlow time initial
  positiveTime := fun time => 0 < time

def oscillatorEnergyNear (initial final : ModalPhase) : Prop :=
  |oscillatorEnergy final - oscillatorEnergy initial| ≤ (1 / 100 : Real) * |oscillatorEnergy initial|

theorem the_oscillator_flow_obeys_the_actual_harmonic_equations
    (state : ModalPhase) (time : Real) :
    HasDerivAt (fun value => (oscillatorFlow value state).1) (oscillatorFlow time state).2 time ∧
      HasDerivAt (fun value => (oscillatorFlow value state).2) (-(oscillatorFlow time state).1) time := by
  constructor
  · convert ((Real.hasDerivAt_cos time).const_mul state.1).add
      ((Real.hasDerivAt_sin time).const_mul state.2) using 1
    simp only [oscillatorFlow]
    ring
  · convert ((Real.hasDerivAt_cos time).const_mul state.2).sub
      ((Real.hasDerivAt_sin time).const_mul state.1) using 1
    simp only [oscillatorFlow]
    ring

theorem the_oscillator_flow_conserves_actual_energy (state : ModalPhase) (time : Real) :
    oscillatorEnergy (oscillatorFlow time state) = oscillatorEnergy state := by
  dsimp [oscillatorEnergy, oscillatorFlow]
  calc
    _ = (state.1 ^ 2 + state.2 ^ 2) * (Real.sin time ^ 2 + Real.cos time ^ 2) / 2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

def oscillatorModalHistory : ModalHistory where
  activeModes := {1, 2}
  sineDenominator := 3
  phase := fun cycle mode => if mode = 1 then oscillatorFlow ((cycle : Real) * Real.pi) oscillatorInitial else (0, 0)

theorem the_selected_modal_energy_is_the_actual_oscillator_energy (cycle : Nat) :
    oscillatorModalHistory.modeEnergy cycle 1 =
      oscillatorEnergy (oscillatorFlow ((cycle : Real) * Real.pi) oscillatorInitial) := by
  dsimp [modeEnergy, kineticEnergy, oscillatorModalHistory]
  norm_num only [if_pos rfl, Nat.cast_ofNat, Nat.cast_one, mul_one, show (2 : Real) * 3 = 6 by norm_num]
  rw [Real.sin_pi_div_six]
  dsimp [oscillatorEnergy]
  ring

theorem modal_near_return_does_not_establish_exact_full_state_recurrence :
    oscillatorModalHistory.ModeEnergyReturnAt 1 1 (1 / 100) ∧
      oscillatorReturnContext.NearRecursAt oscillatorEnergyNear Real.pi oscillatorInitial ∧
        ¬oscillatorReturnContext.RecursAt Real.pi oscillatorInitial := by
  have initialEnergy : oscillatorEnergy oscillatorInitial = 1 / 2 := by norm_num [oscillatorEnergy, oscillatorInitial]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by simp [oscillatorModalHistory], ?_, by norm_num, ?_⟩
    · rw [the_selected_modal_energy_is_the_actual_oscillator_energy, the_oscillator_flow_conserves_actual_energy, initialEnergy]
      norm_num
    · rw [the_selected_modal_energy_is_the_actual_oscillator_energy,
        the_selected_modal_energy_is_the_actual_oscillator_energy,
        the_oscillator_flow_conserves_actual_energy, the_oscillator_flow_conserves_actual_energy]
      simp [initialEnergy]
  · refine ⟨Real.pi_pos, oscillatorFlow Real.pi oscillatorInitial, rfl, ?_⟩
    unfold oscillatorEnergyNear
    rw [the_oscillator_flow_conserves_actual_energy]
    simp [initialEnergy]
  · intro returned
    have same := returned.2
    change oscillatorInitial = oscillatorFlow Real.pi oscillatorInitial at same
    norm_num [oscillatorFlow, oscillatorInitial] at same

end
end Countermodels

end NonlinearChainFramework

namespace HamiltonianEnergy.ContinuousChain.Countermodels

open SineCoordinateConvention Finset

noncomputable section

/-- A driven cubic chain: the interior particle stays at zero while both
boundaries stretch the two bonds. This is a scope test, not a reported run. -/
def drivenCubic : ContinuousChain where
  interaction := ⟨.cubic, 0, 1 / 8, 0, 0⟩
  endpointSpan := 2
  displacement := fun site time => if site = 0 then -time else if site = 2 then time else 0
  velocity := fun site _ => if site = 0 then -1 else if site = 2 then 1 else 0

theorem moving_boundaries_retain_the_actual_interior_newton_equation (time : Real) :
    drivenCubic.NewtonAt time := by
  refine ⟨by norm_num [drivenCubic], ?_, ?_⟩
  · intro site _
    by_cases first : site = 0
    · subst site
      exact (hasDerivAt_id time).neg
    by_cases last : site = 2
    · subst site
      exact hasDerivAt_id time
    simpa [drivenCubic, first, last] using hasDerivAt_const time (0 : Real)
  · intro site first last
    have selected : site = 1 := by change site < 2 at last; omega
    subst site
    simpa [drivenCubic, phase, Interaction.particleForce, Interaction.bondStretch] using
      hasDerivAt_const time (0 : Real)

theorem the_actual_boundary_work_is_nonzero :
    drivenCubic.energy 0 = 0 ∧ drivenCubic.energy 1 = 17 / 16 ∧
      drivenCubic.boundaryPower 1 = 9 / 4 ∧ HasDerivAt drivenCubic.energy (9 / 4) 1 := by
  have values : drivenCubic.energy 0 = 0 ∧ drivenCubic.energy 1 = 17 / 16 ∧
      drivenCubic.boundaryPower 1 = 9 / 4 := by
    norm_num [energy, boundaryPower, drivenCubic, phase, Interaction.hamiltonian,
      FixedEndPhase.particleKineticEnergy, Interaction.bondStretch, Interaction.potential,
      Interaction.nonlinearPotential, Interaction.force, sum_range_succ]
    change (0 : Real) ^ 2 / 2 + 1 / 8 * 0 ^ 4 / 4 + 0 / 4 = 0
    norm_num
    exact (add_zero (0 + 0 : Real)).trans (add_zero (0 : Real))
  refine ⟨values.1, values.2.1, values.2.2, ?_⟩
  rw [← values.2.2]
  exact drivenCubic.newton_equations_give_actual_energy_balance 1
    (moving_boundaries_retain_the_actual_interior_newton_equation 1)

theorem interior_newton_equations_do_not_remove_boundary_work :
    (∀ time, drivenCubic.NewtonAt time) ∧
      drivenCubic.boundaryPower 1 = 9 / 4 ∧ drivenCubic.energy 1 ≠ drivenCubic.energy 0 := by
  have values := the_actual_boundary_work_is_nonzero
  refine ⟨moving_boundaries_retain_the_actual_interior_newton_equation, values.2.2.1, ?_⟩
  rw [values.1, values.2.1]
  norm_num

end
end HamiltonianEnergy.ContinuousChain.Countermodels

end PhysicsLogic.Papers.FermiPastaUlam1955
