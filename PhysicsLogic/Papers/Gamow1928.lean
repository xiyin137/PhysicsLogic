import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhysicsLogic.Framework.FiniteBarrierMetastableDecay
import Mathlib.Analysis.Complex.RealDeriv
import PhysicsLogic.Papers.Gamow1928.LogRateComparison

/-!
# Formal Logic of Gamow 1928

This module parses the logic of George Gamow,
*Zur Quantentheorie des Atomkernes*, Zeitschrift fur Physik 51, 204-212
(1928).

The standing and outgoing waves, derivatives, probability currents, radial
operator, barrier integrals, and logarithms have actual mathematical meanings.
Lean derives the equation-(4a) travelling current, complex-energy damping,
finite-region survival, and equation-(5) rate from explicit matching,
normalization, conservation, and leading-regime inputs. In the separate
Coulomb comparison model, action derivatives and finite model/Taylor error
inputs yield the base-corrected equation-(7) slope and its decrease with
energy. No proof of the unknown nuclear potential or the imported Coulomb
analysis is claimed. Literal discrepancies in the p. 207 derivative and
the equation-(6)/comparison exponents are retained as diagnostics, not
silently corrected or simultaneously assumed exact identities.
The formalization preserves Gamow's
qualifications: the exact nuclear potential is unknown, the `l = 0`
preparation mechanism is an expectation, the logarithmic law is approximate,
and the slight curvature is a prediction compared with then-available data.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Gamow1928

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.ProbabilityRoles

universe u

/- Actual waves in the positive-time-phase convention of journal p. 206. -/
namespace WaveMechanics

noncomputable def timePhase (h : Real) (energy : Complex) (time : Real) :
    Complex :=
  Complex.exp (Complex.I * ((2 * Real.pi * time / h : Real) : Complex) * energy)

noncomputable def separatedWave
    (h : Real) (energy : Complex) (profile : Real -> Complex)
    (time coordinate : Real) : Complex :=
  profile coordinate * timePhase h energy time

noncomputable def density (wave : Real -> Complex) (coordinate : Real) : Real :=
  ‖wave coordinate‖ ^ 2

/-- The sign follows the paper's exp(+2 pi i E t / h), not the modern
negative-time-phase convention. -/
noncomputable def current (h mass : Real) (wave : Real -> Complex)
    (coordinate : Real) : Real :=
  -(h / (2 * Real.pi * mass)) *
    (star (wave coordinate) * deriv wave coordinate).im

noncomputable def interiorProbability
    (h : Real) (energy : Complex) (profile : Real -> Complex)
    (radius time : Real) : Real :=
  ∫ coordinate in -radius..radius,
    density (separatedWave h energy profile time) coordinate

noncomputable def outwardFlux
    (h mass : Real) (energy : Complex) (profile : Real -> Complex)
    (radius time : Real) : Real :=
  current h mass (separatedWave h energy profile time) radius -
    current h mass (separatedWave h energy profile time) (-radius)

/-- The finite-region conservation law on p. 208. No global normalization
of the outgoing resonance is asserted. -/
def ConservesInteriorProbabilityAt
    (h mass : Real) (energy : Complex) (profile : Real -> Complex)
    (radius time : Real) : Prop :=
  HasDerivAt (interiorProbability h energy profile radius)
    (-outwardFlux h mass energy profile radius time) time

@[simp] theorem time_phase_at_zero (h : Real) (energy : Complex) :
    timePhase h energy 0 = 1 := by
  simp [timePhase]

@[simp] theorem separated_wave_at_zero
    (h : Real) (energy : Complex) (profile : Real -> Complex) :
    separatedWave h energy profile 0 = profile := by
  funext coordinate
  simp [separatedWave]

theorem real_energy_time_phase_has_unit_norm (h energy time : Real) :
    ‖timePhase h energy time‖ = 1 := by
  rw [timePhase, Complex.norm_exp]
  simp

theorem real_energy_preserves_density
    (h energy : Real) (profile : Real -> Complex) (time coordinate : Real) :
    density (separatedWave h energy profile time) coordinate =
      density profile coordinate := by
  simp [density, separatedWave, real_energy_time_phase_has_unit_norm]

theorem real_energy_preserves_interior_probability
    (h energy : Real) (profile : Real -> Complex) (radius time : Real) :
    interiorProbability h energy profile radius time =
      ∫ coordinate in -radius..radius, density profile coordinate := by
  simp only [interiorProbability, real_energy_preserves_density]

theorem real_energy_and_positive_outward_flux_conflict
    (h mass energy : Real) (profile : Real -> Complex) (radius time : Real)
    (outgoing : 0 < outwardFlux h mass energy profile radius time) :
    ¬ConservesInteriorProbabilityAt h mass energy profile radius time := by
  intro conservation
  have stationaryFunction : interiorProbability h energy profile radius =
      fun _ => ∫ coordinate in -radius..radius, density profile coordinate :=
    funext (real_energy_preserves_interior_probability h energy profile radius)
  have stationary : HasDerivAt
      (interiorProbability h energy profile radius) 0 time := by
    rw [stationaryFunction]
    exact hasDerivAt_const time _
  have zeroFlux := stationary.unique conservation
  linarith

theorem complex_energy_time_phase_factors
    (h energy rate time : Real) (hNonzero : h ≠ 0) :
    timePhase h
        ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
        time =
      (Real.exp (-((rate / 2) * time)) : Complex) *
        timePhase h energy time := by
  have cancellation :
      (2 * Real.pi * time / h) * (h * rate / (4 * Real.pi)) =
        (rate / 2) * time := by
    field_simp
    ring
  have imaginaryProduct (a b : Real) :
      Complex.I * (a : Complex) * (Complex.I * (b : Complex)) =
        (-(a * b : Real) : Complex) := by
    calc
      _ = (Complex.I * Complex.I) * ((a : Complex) * (b : Complex)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  unfold timePhase
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [mul_add, imaginaryProduct, cancellation]
  push_cast
  ring

theorem complex_energy_gives_amplitude_damping
    (h energy rate time : Real) (hNonzero : h ≠ 0) :
    ‖timePhase h
        ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
        time‖ = Real.exp (-((rate / 2) * time)) := by
  rw [complex_energy_time_phase_factors h energy rate time hNonzero,
    norm_mul, real_energy_time_phase_has_unit_norm, mul_one]
  exact Complex.norm_real _ |>.trans (abs_of_pos (Real.exp_pos _))

theorem complex_energy_gives_density_decay
    (h energy rate : Real) (profile : Real -> Complex)
    (time coordinate : Real) (hNonzero : h ≠ 0) :
    density
        (separatedWave h
          ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
          profile time) coordinate =
      Real.exp (-(rate * time)) * density profile coordinate := by
  rw [density, separatedWave, norm_mul,
    complex_energy_gives_amplitude_damping h energy rate time hNonzero]
  unfold density
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : Real) * -((rate / 2) * time) = -(rate * time) by ring]
  ring

theorem complex_energy_gives_interior_probability_decay
    (h energy rate : Real) (profile : Real -> Complex)
    (radius time : Real) (hNonzero : h ≠ 0) :
    interiorProbability h
        ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
        profile radius time =
      Real.exp (-(rate * time)) *
        ∫ coordinate in -radius..radius, density profile coordinate := by
  simp only [interiorProbability,
    complex_energy_gives_density_decay h energy rate profile _ _ hNonzero]
  exact intervalIntegral.integral_const_mul _ _

theorem complex_energy_probability_has_decay_derivative
    (h energy rate : Real) (profile : Real -> Complex)
    (radius time : Real) (hNonzero : h ≠ 0) :
    HasDerivAt
      (interiorProbability h
        ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
        profile radius)
      (-rate * Real.exp (-(rate * time)) *
        ∫ coordinate in -radius..radius, density profile coordinate) time := by
  have differential :=
    (((hasDerivAt_id time).const_mul rate).neg.exp).mul_const
      (∫ coordinate in -radius..radius, density profile coordinate)
  have decayFunction :
      interiorProbability h
          ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
          profile radius =
        fun t => Real.exp (-(rate * t)) *
          ∫ coordinate in -radius..radius, density profile coordinate :=
    funext (fun t => complex_energy_gives_interior_probability_decay
      h energy rate profile radius t hNonzero)
  rw [decayFunction]
  simpa only [id_eq, mul_one, mul_comm (-rate)] using differential

theorem conservation_identifies_rate_times_interior_probability
    (h mass energy rate : Real) (profile : Real -> Complex)
    (radius : Real) (hNonzero : h ≠ 0)
    (conservation : ConservesInteriorProbabilityAt h mass
      ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
      profile radius 0) :
    rate * (∫ coordinate in -radius..radius, density profile coordinate) =
      current h mass profile radius - current h mass profile (-radius) := by
  have uniqueDerivative :=
    (complex_energy_probability_has_decay_derivative
      h energy rate profile radius 0 hNonzero).unique conservation
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, outwardFlux,
    separated_wave_at_zero] at uniqueDerivative
  linarith

noncomputable def planeWave
    (amplitude : Complex) (waveNumber coordinate : Real) : Complex :=
  amplitude * Complex.exp (Complex.I * (waveNumber * coordinate : Real))

theorem plane_wave_has_derivative
    (amplitude : Complex) (waveNumber coordinate : Real) :
    HasDerivAt (planeWave amplitude waveNumber)
      (Complex.I * (waveNumber : Complex) *
        planeWave amplitude waveNumber coordinate) coordinate := by
  convert ((((hasDerivAt_id coordinate).const_mul waveNumber).ofReal_comp
    |>.const_mul Complex.I).cexp).const_mul amplitude using 1
  simp only [planeWave, id_eq, mul_one]
  ring

theorem plane_wave_density
    (amplitude : Complex) (waveNumber coordinate : Real) :
    density (planeWave amplitude waveNumber) coordinate = ‖amplitude‖ ^ 2 := by
  simp only [density, planeWave, norm_mul,
    Complex.norm_exp_I_mul_ofReal, mul_one]

theorem current_of_phase_derivative
    (h mass waveNumber : Real) (wave : Real -> Complex) (coordinate : Real)
    (differential : HasDerivAt wave
      (Complex.I * (waveNumber : Complex) * wave coordinate) coordinate) :
    current h mass wave coordinate =
      -(h / (2 * Real.pi * mass)) * waveNumber * density wave coordinate := by
  rw [current, differential.deriv]
  have product :
      star (wave coordinate) *
          (Complex.I * (waveNumber : Complex) * wave coordinate) =
        (Complex.I * (waveNumber : Complex)) *
          (‖wave coordinate‖ ^ 2 : Real) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    change star (wave coordinate) *
        (Complex.I * (waveNumber : Complex) * wave coordinate) =
      (Complex.I * (waveNumber : Complex)) *
        (star (wave coordinate) * wave coordinate)
    ring
  rw [product]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    zero_add, add_zero, one_mul, density, mul_assoc]

theorem plane_wave_current
    (h mass : Real) (amplitude : Complex) (waveNumber coordinate : Real) :
    current h mass (planeWave amplitude waveNumber) coordinate =
      -(h / (2 * Real.pi * mass)) * waveNumber * ‖amplitude‖ ^ 2 := by
  rw [current_of_phase_derivative h mass waveNumber _ coordinate
    (plane_wave_has_derivative amplitude waveNumber coordinate), plane_wave_density]

theorem constant_phase_derivative_solves_allowed_wave_equation
    (wave : Real -> Complex) (waveNumber : Real)
    (differential : ∀ coordinate, HasDerivAt wave
      (Complex.I * (waveNumber : Complex) * wave coordinate) coordinate)
    (coordinate : Real) :
    deriv (deriv wave) coordinate + ((waveNumber ^ 2 : Real) : Complex) * wave coordinate = 0 := by
  have derivativeFunction : deriv wave = fun q => Complex.I * (waveNumber : Complex) * wave q :=
    funext (fun q => (differential q).deriv)
  rw [derivativeFunction, ((differential coordinate).const_mul (Complex.I * (waveNumber : Complex))).deriv]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem real_amplitude_has_zero_current
    (h mass : Real) (wave : Real -> Real) (coordinate : Real)
    (differentiable : DifferentiableAt Real wave coordinate) :
    current h mass (fun q => (wave q : Complex)) coordinate = 0 := by
  rw [current, differentiable.hasDerivAt.ofReal_comp.deriv]
  simp

theorem current_mul_constant
    (h mass : Real) (wave : Real -> Complex) (factor : Complex) (coordinate : Real)
    (differentiable : DifferentiableAt Real wave coordinate) :
    current h mass (fun q => wave q * factor) coordinate =
      ‖factor‖ ^ 2 * current h mass wave coordinate := by
  rw [current, (differentiable.hasDerivAt.mul_const factor).deriv]
  have product :
      star (wave coordinate * factor) * (deriv wave coordinate * factor) =
        (star (wave coordinate) * deriv wave coordinate) * (‖factor‖ ^ 2 : Real) := by
    rw [star_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    change (star factor * star (wave coordinate)) * (deriv wave coordinate * factor) =
      (star (wave coordinate) * deriv wave coordinate) * (star factor * factor)
    ring
  rw [product]
  unfold current
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  ring

theorem complex_energy_current_has_full_decay_exponent
    (h mass energy rate : Real) (profile : Real -> Complex)
    (time coordinate : Real) (hNonzero : h ≠ 0)
    (differentiable : DifferentiableAt Real profile coordinate) :
    current h mass
        (separatedWave h
          ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
          profile time) coordinate =
      Real.exp (-(rate * time)) * current h mass profile coordinate := by
  unfold separatedWave
  rw [current_mul_constant h mass profile _ coordinate differentiable,
    complex_energy_gives_amplitude_damping h energy rate time hNonzero,
    ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : Real) * -((rate / 2) * time) = -(rate * time) by ring]

theorem complex_energy_conservation_at_zero_propagates
    (h mass energy rate : Real) (profile : Real -> Complex)
    (radius time : Real) (hNonzero : h ≠ 0)
    (rightDifferentiable : DifferentiableAt Real profile radius)
    (leftDifferentiable : DifferentiableAt Real profile (-radius))
    (conservation : ConservesInteriorProbabilityAt h mass
      ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
      profile radius 0) :
    ConservesInteriorProbabilityAt h mass
      ((energy : Complex) + Complex.I * (h * rate / (4 * Real.pi) : Real))
      profile radius time := by
  have balance := conservation_identifies_rate_times_interior_probability
    h mass energy rate profile radius hNonzero conservation
  have differential := complex_energy_probability_has_decay_derivative
    h energy rate profile radius time hNonzero
  unfold ConservesInteriorProbabilityAt outwardFlux
  rw [complex_energy_current_has_full_decay_exponent
    h mass energy rate profile time radius hNonzero rightDifferentiable,
    complex_energy_current_has_full_decay_exponent
    h mass energy rate profile time (-radius) hNonzero leftDifferentiable]
  convert differential using 1
  rw [show -rate * Real.exp (-(rate * time)) *
      (∫ coordinate in -radius..radius, density profile coordinate) =
      -Real.exp (-(rate * time)) *
        (rate * ∫ coordinate in -radius..radius, density profile coordinate) by ring,
    balance]
  ring

namespace Countermodels

noncomputable def positivePhaseWave : Real -> Complex := planeWave 1 1

noncomputable def negativePhaseWave : Real -> Complex := planeWave 1 (-1)

theorem equal_densities_do_not_determine_probability_current :
    (∀ coordinate, density positivePhaseWave coordinate = density negativePhaseWave coordinate) ∧
      ¬current (2 * Real.pi) 1 positivePhaseWave 0 =
        current (2 * Real.pi) 1 negativePhaseWave 0 := by
  constructor
  · intro coordinate
    rw [positivePhaseWave, negativePhaseWave, plane_wave_density, plane_wave_density]
  · norm_num [positivePhaseWave, negativePhaseWave, plane_wave_current, Real.pi_ne_zero]
    change ¬(-1 : Real) = 1
    norm_num

noncomputable def standingWave (coordinate : Real) : Complex := Real.cos coordinate

theorem nonzero_standing_wave_is_not_a_nonzero_transmitted_current :
    standingWave 0 ≠ 0 ∧ ¬current (2 * Real.pi) 1 standingWave 0 ≠ 0 := by
  constructor
  · norm_num [standingWave]
  · change ¬current (2 * Real.pi) 1 (fun q => (Real.cos q : Complex)) 0 ≠ 0
    rw [real_amplitude_has_zero_current _ _ _ _
      (Real.differentiable_cos 0)]
    simp

/-- The p. 207 matching line prints a cosine on the derivative side.
Literal reading is distinguished from the actual derivative of cosine;
this diagnostic does not claim an author-approved erratum. -/
theorem actual_cosine_derivative_rejects_the_printed_cosine_derivative_term :
    HasDerivAt Real.cos 0 0 ∧ ¬HasDerivAt Real.cos (-Real.cos 0) 0 := by
  have actual : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  refine ⟨actual, ?_⟩
  intro literal
  have contradiction := actual.unique literal
  norm_num at contradiction

/-- An actual quadratic-phase wave with outward current at both ends of
[-1,1]. This diagnostic is not the rectangular nuclear-barrier solution. -/
noncomputable def outgoingChirp (coordinate : Real) : Complex :=
  Complex.exp (Complex.I * (-((coordinate ^ 2 + 1) / 2) : Real))

theorem outgoing_chirp_has_derivative (coordinate : Real) :
    HasDerivAt outgoingChirp
      (Complex.I * ((-coordinate : Real) : Complex) * outgoingChirp coordinate) coordinate := by
  have phase : HasDerivAt (fun q : Real => -((q ^ 2 + 1) / 2)) (-coordinate) coordinate := by
    convert ((((hasDerivAt_id coordinate).pow 2).add_const 1).div_const 2).neg using 1
    simp
  convert (phase.ofReal_comp.const_mul Complex.I).cexp using 1
  simp only [outgoingChirp]
  ring

theorem outgoing_chirp_has_unit_density (coordinate : Real) :
    density outgoingChirp coordinate = 1 := by
  simp only [density, outgoingChirp, Complex.norm_exp_I_mul_ofReal, one_pow]

theorem outgoing_chirp_current (coordinate : Real) :
    current (2 * Real.pi) 1 outgoingChirp coordinate = coordinate := by
  rw [current_of_phase_derivative _ _ _ _ _ (outgoing_chirp_has_derivative coordinate),
    outgoing_chirp_has_unit_density]
  field_simp

theorem outgoing_chirp_finite_probability (radius : Real) :
    (∫ coordinate in -radius..radius, density outgoingChirp coordinate) = 2 * radius := by
  simp only [outgoing_chirp_has_unit_density]
  simp
  ring

theorem real_energy_outgoing_chirp_violates_conservation :
    (0 < outwardFlux (2 * Real.pi) 1 (1 : Real) outgoingChirp 1 0) ∧
      ¬ConservesInteriorProbabilityAt (2 * Real.pi) 1 (1 : Real) outgoingChirp 1 0 := by
  have positive : 0 < outwardFlux (2 * Real.pi) 1 (1 : Real) outgoingChirp 1 0 := by
    norm_num [outwardFlux, outgoing_chirp_current]
  exact ⟨positive, real_energy_and_positive_outward_flux_conflict _ _ _ _ _ _ positive⟩

theorem complex_energy_outgoing_chirp_conserves_probability (time : Real) :
    ConservesInteriorProbabilityAt (2 * Real.pi) 1
      ((1 : Complex) + Complex.I * ((2 * Real.pi) * 1 / (4 * Real.pi) : Real))
      outgoingChirp 1 time := by
  have atZero := complex_energy_probability_has_decay_derivative
    (2 * Real.pi) 1 1 outgoingChirp 1 0 (by positivity)
  have conserved : ConservesInteriorProbabilityAt (2 * Real.pi) 1
      ((1 : Complex) + Complex.I * ((2 * Real.pi) * 1 / (4 * Real.pi) : Real))
      outgoingChirp 1 0 := by
    unfold ConservesInteriorProbabilityAt
    convert atZero using 1
    norm_num [outwardFlux, outgoing_chirp_current, outgoing_chirp_finite_probability]
    rfl
  exact complex_energy_conservation_at_zero_propagates (2 * Real.pi) 1 1 1
    outgoingChirp 1 time (by positivity)
    (outgoing_chirp_has_derivative 1).differentiableAt
    (outgoing_chirp_has_derivative (-1)).differentiableAt conserved

theorem damped_conservation_does_not_supply_a_narrow_width :
    (∀ time, ConservesInteriorProbabilityAt (2 * Real.pi) 1
      ((1 : Complex) + Complex.I * ((2 * Real.pi) * 1 / (4 * Real.pi) : Real))
      outgoingChirp 1 time) ∧ ¬(|(1 : Real)| * (2 * Real.pi) / 1 < 1) := by
  refine ⟨complex_energy_outgoing_chirp_conserves_probability, ?_⟩
  have piBound := Real.pi_gt_three
  norm_num
  linarith

theorem finite_interior_probability_does_not_globally_normalize_an_outgoing_wave :
    (∫ coordinate in (-1 : Real)..1, density outgoingChirp coordinate) = 2 ∧
      ¬MeasureTheory.Integrable (density outgoingChirp) MeasureTheory.volume := by
  constructor
  · simpa using outgoing_chirp_finite_probability 1
  · have constantDensity : density outgoingChirp = fun _ : Real => (1 : Real) :=
      funext outgoing_chirp_has_unit_density
    rw [constantDensity, MeasureTheory.integrable_const_iff]
    simp [MeasureTheory.isFiniteMeasure_iff]

/- Exact rectangular scattering with k = kappa = 1 and incidence from the
right. The width is arbitrary, including arbitrarily opaque barriers. -/
noncomputable def rectangularTransmitted : Real -> Complex := planeWave 1 1

noncomputable def rectangularEvanescent (coordinate : Real) : Complex :=
  (Real.cosh coordinate : Complex) + Complex.I * (Real.sinh coordinate : Complex)

noncomputable def rectangularIncident (width coordinate : Real) : Complex :=
  planeWave (Real.cosh width) 1 (coordinate - width)

noncomputable def rectangularReflected (width coordinate : Real) : Complex :=
  planeWave (Complex.I * (Real.sinh width : Complex)) (-1) (coordinate - width)

noncomputable def rectangularRight (width coordinate : Real) : Complex :=
  rectangularIncident width coordinate + rectangularReflected width coordinate

theorem rectangular_evanescent_has_derivative (coordinate : Real) :
    HasDerivAt rectangularEvanescent
      ((Real.sinh coordinate : Complex) + Complex.I * (Real.cosh coordinate : Complex))
      coordinate :=
  (Real.hasDerivAt_cosh coordinate).ofReal_comp.add
    ((Real.hasDerivAt_sinh coordinate).ofReal_comp.const_mul Complex.I)

theorem rectangular_incident_has_derivative (width coordinate : Real) :
    HasDerivAt (rectangularIncident width)
      (Complex.I * rectangularIncident width coordinate) coordinate := by
  convert (plane_wave_has_derivative (Real.cosh width) 1 (coordinate - width)).scomp
    coordinate ((hasDerivAt_id coordinate).sub_const width) using 1
  simp [rectangularIncident]

theorem rectangular_reflected_has_derivative (width coordinate : Real) :
    HasDerivAt (rectangularReflected width)
      (-Complex.I * rectangularReflected width coordinate) coordinate := by
  convert (plane_wave_has_derivative (Complex.I * (Real.sinh width : Complex)) (-1)
    (coordinate - width)).scomp coordinate ((hasDerivAt_id coordinate).sub_const width)
    using 1
  simp [rectangularReflected]

theorem rectangular_right_has_derivative (width coordinate : Real) :
    HasDerivAt (rectangularRight width)
      (Complex.I * rectangularIncident width coordinate -
        Complex.I * rectangularReflected width coordinate) coordinate := by
  convert (rectangular_incident_has_derivative width coordinate).add
    (rectangular_reflected_has_derivative width coordinate) using 1
  ring

theorem rectangular_evanescent_solves_forbidden_equation (coordinate : Real) :
    deriv (deriv rectangularEvanescent) coordinate - rectangularEvanescent coordinate = 0 := by
  have derivativeFunction : deriv rectangularEvanescent =
      fun q => (Real.sinh q : Complex) + Complex.I * (Real.cosh q : Complex) :=
    funext (fun q => (rectangular_evanescent_has_derivative q).deriv)
  have second : HasDerivAt
      (fun q : Real => (Real.sinh q : Complex) + Complex.I * (Real.cosh q : Complex))
      ((Real.cosh coordinate : Complex) + Complex.I * (Real.sinh coordinate : Complex)) coordinate :=
    (Real.hasDerivAt_sinh coordinate).ofReal_comp.add
      ((Real.hasDerivAt_cosh coordinate).ofReal_comp.const_mul Complex.I)
  rw [derivativeFunction, second.deriv]
  simp [rectangularEvanescent]

theorem rectangular_right_solves_allowed_equation (width coordinate : Real) :
    deriv (deriv (rectangularRight width)) coordinate + rectangularRight width coordinate = 0 := by
  have derivativeFunction : deriv (rectangularRight width) =
      fun q => Complex.I * rectangularIncident width q - Complex.I * rectangularReflected width q :=
    funext (fun q => (rectangular_right_has_derivative width q).deriv)
  have second : HasDerivAt
      (fun q : Real => Complex.I * rectangularIncident width q - Complex.I * rectangularReflected width q)
      (Complex.I * (Complex.I * rectangularIncident width coordinate) -
        Complex.I * (-Complex.I * rectangularReflected width coordinate)) coordinate :=
    ((rectangular_incident_has_derivative width coordinate).const_mul Complex.I).sub
      ((rectangular_reflected_has_derivative width coordinate).const_mul Complex.I)
  rw [derivativeFunction, second.deriv]
  unfold rectangularRight
  calc
    _ = (Complex.I * Complex.I + 1) *
        (rectangularIncident width coordinate + rectangularReflected width coordinate) := by ring
    _ = 0 := by rw [Complex.I_mul_I]; simp

def MatchedRectangularControlAt (width : Real) : Prop :=
  0 < width ∧
    rectangularTransmitted 0 = rectangularEvanescent 0 ∧
    deriv rectangularTransmitted 0 = deriv rectangularEvanescent 0 ∧
    rectangularEvanescent width = rectangularRight width width ∧
    deriv rectangularEvanescent width = deriv (rectangularRight width) width ∧
    (∀ coordinate, deriv (deriv rectangularTransmitted) coordinate + rectangularTransmitted coordinate = 0) ∧
    (∀ coordinate, deriv (deriv rectangularEvanescent) coordinate - rectangularEvanescent coordinate = 0) ∧
    (∀ coordinate, deriv (deriv (rectangularRight width)) coordinate + rectangularRight width coordinate = 0)

theorem exact_rectangular_waves_match (width : Real) (positive : 0 < width) :
    MatchedRectangularControlAt width := by
  refine ⟨positive, ?_, ?_, ?_, ?_, ?_, rectangular_evanescent_solves_forbidden_equation,
    rectangular_right_solves_allowed_equation width⟩
  · simp [rectangularTransmitted, planeWave, rectangularEvanescent]
  · rw [rectangularTransmitted, (plane_wave_has_derivative 1 1 0).deriv,
      (rectangular_evanescent_has_derivative 0).deriv]
    simp [planeWave]
  · simp [rectangularEvanescent, rectangularRight, rectangularIncident,
      rectangularReflected, planeWave]
  · rw [(rectangular_evanescent_has_derivative width).deriv,
      (rectangular_right_has_derivative width width).deriv]
    simp only [rectangularIncident, rectangularReflected, planeWave, sub_self,
      mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    ring_nf
    simp [Complex.I_sq]
  · intro coordinate
    simpa [rectangularTransmitted] using
      constant_phase_derivative_solves_allowed_wave_equation (planeWave 1 1) 1
        (plane_wave_has_derivative 1 1) coordinate

theorem rectangular_incident_current (width coordinate : Real) :
    current (2 * Real.pi) 1 (rectangularIncident width) coordinate =
      -(Real.cosh width) ^ 2 := by
  have differential : HasDerivAt (rectangularIncident width)
      (Complex.I * (1 : Complex) * rectangularIncident width coordinate) coordinate := by
    simpa using rectangular_incident_has_derivative width coordinate
  rw [current_of_phase_derivative (2 * Real.pi) 1 1 _ _ differential]
  have densityValue : density (rectangularIncident width) coordinate = (Real.cosh width) ^ 2 := by
    change density (planeWave (Real.cosh width) 1) (coordinate - width) = _
    rw [plane_wave_density, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [densityValue]
  field_simp

theorem rectangular_reflected_current (width coordinate : Real) :
    current (2 * Real.pi) 1 (rectangularReflected width) coordinate =
      (Real.sinh width) ^ 2 := by
  have differential : HasDerivAt (rectangularReflected width)
      (Complex.I * ((-1 : Real) : Complex) * rectangularReflected width coordinate) coordinate := by
    simpa using rectangular_reflected_has_derivative width coordinate
  rw [current_of_phase_derivative (2 * Real.pi) 1 (-1) _ _ differential]
  have densityValue : density (rectangularReflected width) coordinate = (Real.sinh width) ^ 2 := by
    change density (planeWave (Complex.I * (Real.sinh width : Complex)) (-1))
      (coordinate - width) = _
    rw [plane_wave_density, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [densityValue]
  field_simp

noncomputable def exactRectangularTransmission (width : Real) : Real :=
  current (2 * Real.pi) 1 rectangularTransmitted 0 /
    current (2 * Real.pi) 1 (rectangularIncident width) width

noncomputable def exactRectangularReflection (width : Real) : Real :=
  -current (2 * Real.pi) 1 (rectangularReflected width) width /
    current (2 * Real.pi) 1 (rectangularIncident width) width

theorem exact_rectangular_transmission_is_inverse_cosh_squared (width : Real) :
    exactRectangularTransmission width = 1 / (Real.cosh width) ^ 2 := by
  rw [exactRectangularTransmission, rectangularTransmitted, plane_wave_current,
    rectangular_incident_current]
  norm_num [Real.pi_ne_zero]

theorem exact_rectangular_probabilities_sum_to_one (width : Real) :
    exactRectangularTransmission width + exactRectangularReflection width = 1 := by
  rw [exact_rectangular_transmission_is_inverse_cosh_squared,
    exactRectangularReflection, rectangular_incident_current, rectangular_reflected_current]
  have identity := Real.cosh_sq_sub_sinh_sq width
  have positive := Real.cosh_pos width
  field_simp
  nlinarith

theorem exact_rectangular_transmission_is_not_the_leading_exponential
    (width : Real) (positive : 0 < width) :
    MatchedRectangularControlAt width ∧
      ¬exactRectangularTransmission width = Real.exp (-width) ^ 2 := by
  refine ⟨exact_rectangular_waves_match width positive, ?_⟩
  have coshPositive := Real.cosh_pos width
  have expPositive := Real.exp_pos width
  have exponentOrder : Real.exp (-width) < Real.exp width :=
    Real.exp_lt_exp.mpr (by linarith)
  have coshOrder : Real.cosh width < Real.exp width := by
    rw [Real.cosh_eq]
    linarith
  have squareOrder : (Real.cosh width) ^ 2 < (Real.exp width) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr coshOrder) (add_pos coshPositive expPositive)]
  have inverseOrder := one_div_lt_one_div_of_lt (sq_pos_of_pos coshPositive) squareOrder
  rw [exact_rectangular_transmission_is_inverse_cosh_squared]
  intro equality
  have converted : Real.exp (-width) ^ 2 = 1 / (Real.exp width) ^ 2 := by
    rw [Real.exp_neg, inv_pow, one_div]
  rw [converted] at equality
  linarith

/-- A closed two-state solution, used only to test an unqualified
identification of interior occupation with a decay-time tail. -/
noncomputable def recurrentInteriorAmplitude (time : Real) : Complex := Real.cos time

noncomputable def recurrentExteriorAmplitude (time : Real) : Complex := Complex.I * (Real.sin time : Complex)

noncomputable def recurrentInteriorProbability (time : Real) : Real :=
  ‖recurrentInteriorAmplitude time‖ ^ 2

theorem recurrent_amplitudes_satisfy_the_coupled_schrodinger_equation (time : Real) :
    HasDerivAt recurrentInteriorAmplitude (Complex.I * recurrentExteriorAmplitude time) time ∧
      HasDerivAt recurrentExteriorAmplitude (Complex.I * recurrentInteriorAmplitude time) time := by
  constructor
  · change HasDerivAt (fun t : Real => (Real.cos t : Complex))
      (Complex.I * (Complex.I * (Real.sin time : Complex))) time
    simpa only [← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.ofReal_neg] using
      (Real.hasDerivAt_cos time).ofReal_comp
  · change HasDerivAt (fun t : Real => Complex.I * (Real.sin t : Complex))
      (Complex.I * (Real.cos time : Complex)) time
    exact (Real.hasDerivAt_sin time).ofReal_comp.const_mul Complex.I

theorem recurrent_interior_probability_is_the_actual_squared_amplitude (time : Real) :
    recurrentInteriorProbability time = Real.cos time ^ 2 := by
  rw [recurrentInteriorProbability, recurrentInteriorAmplitude,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem recurrent_amplitudes_have_unit_norm (time : Real) :
    ‖recurrentInteriorAmplitude time‖ ^ 2 + ‖recurrentExteriorAmplitude time‖ ^ 2 = 1 := by
  change recurrentInteriorProbability time + ‖recurrentExteriorAmplitude time‖ ^ 2 = 1
  rw [recurrent_interior_probability_is_the_actual_squared_amplitude,
    recurrentExteriorAmplitude, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq time

def NormalizedCoherentRevivalAt : Prop :=
  (∀ time, ‖recurrentInteriorAmplitude time‖ ^ 2 + ‖recurrentExteriorAmplitude time‖ ^ 2 = 1 ∧
    HasDerivAt recurrentInteriorAmplitude (Complex.I * recurrentExteriorAmplitude time) time ∧
    HasDerivAt recurrentExteriorAmplitude (Complex.I * recurrentInteriorAmplitude time) time) ∧
    recurrentInteriorProbability (Real.pi / 2) = 0 ∧ recurrentInteriorProbability Real.pi = 1

theorem the_selected_two_state_solution_has_actual_occupation_revival : NormalizedCoherentRevivalAt := by
  refine ⟨fun time => ⟨recurrent_amplitudes_have_unit_norm time,
    recurrent_amplitudes_satisfy_the_coupled_schrodinger_equation time⟩, ?_, ?_⟩
  · rw [recurrent_interior_probability_is_the_actual_squared_amplitude]
    simp
  · rw [recurrent_interior_probability_is_the_actual_squared_amplitude]
    simp

theorem normalized_coherent_occupation_does_not_supply_a_decay_time_law :
    NormalizedCoherentRevivalAt ∧
      ¬∃ records : DecayTimeRecordLaw Real,
        records.NormalizedPositiveTimeLawAt ∧ records.RepresentsSurvivalAt recurrentInteriorProbability := by
  have revival := the_selected_two_state_solution_has_actual_occupation_revival
  refine ⟨revival, ?_⟩
  rintro ⟨records, normalized, represents⟩
  have ordered : Real.pi / 2 ≤ Real.pi := by nlinarith [Real.pi_pos]
  have monotone := records.survival_probability_is_antitone normalized ordered
  rw [represents Real.pi Real.pi_pos.le,
    represents (Real.pi / 2) (by positivity), revival.2.1, revival.2.2] at monotone
  norm_num at monotone

end Countermodels

end WaveMechanics

namespace BarrierMechanics

noncomputable def amplitudeCoefficient (mass h : Real) : Real :=
  2 * Real.pi * Real.sqrt (2 * mass) / h

noncomputable def probabilityCoefficient (mass h : Real) : Real :=
  4 * Real.pi * Real.sqrt (2 * mass) / h

noncomputable def barrierAction
    (potential : Real -> Real) (energy inner outer : Real) : Real :=
  ∫ radius in inner..outer, Real.sqrt (potential radius - energy)

/-- The totalized value at radius zero affects no integral: the Coulomb
endpoint singularity is an integrability obligation, not a finite potential. -/
noncomputable def coulombAction (chargeScale energy : Real) : Real :=
  ∫ radius in (0 : Real)..(chargeScale / energy),
    Real.sqrt (chargeScale / radius - energy)

/-- Literal coefficient printed in equation (6), p. 210. -/
noncomputable def literalEquationSixRate (mass h prefactor action : Real) : Real :=
  prefactor * Real.exp (-amplitudeCoefficient mass h * action)

/-- The doubled coefficient printed in the p. 211 comparison calculation.
It is kept separate from the literal equation-(6) reading. -/
noncomputable def probabilityExponentRate (mass h prefactor action : Real) : Real :=
  prefactor * Real.exp (-probabilityCoefficient mass h * action)

noncomputable def coulombComparisonRate
    (mass h prefactor chargeScale energy : Real) : Real :=
  probabilityExponentRate mass h prefactor (coulombAction chargeScale energy)

noncomputable def coulombLogRate
    (mass h prefactor chargeScale logBase energy : Real) : Real :=
  Real.log (coulombComparisonRate mass h prefactor chargeScale energy) / Real.log logBase

noncomputable def printedNaturalLogSlope
    (mass h chargeScale energy : Real) : Real :=
  (Real.pi ^ 2 * Real.sqrt (2 * mass) * chargeScale) /
    (h * Real.rpow energy (3 / 2 : Real))

theorem probability_coefficient_doubles_amplitude (mass h : Real) :
    probabilityCoefficient mass h = 2 * amplitudeCoefficient mass h := by
  unfold probabilityCoefficient amplitudeCoefficient
  ring

theorem literal_equation_six_and_probability_reading_are_distinct
    (mass h prefactor action : Real) (massPositive : 0 < mass)
    (hPositive : 0 < h) (prefactorPositive : 0 < prefactor) (actionPositive : 0 < action) :
    literalEquationSixRate mass h prefactor action ≠
      probabilityExponentRate mass h prefactor action := by
  have coefficientPositive : 0 < amplitudeCoefficient mass h := by
    unfold amplitudeCoefficient
    positivity
  have exponentOrder :
      -probabilityCoefficient mass h * action < -amplitudeCoefficient mass h * action := by
    rw [probability_coefficient_doubles_amplitude]
    nlinarith [mul_pos coefficientPositive actionPositive]
  unfold literalEquationSixRate probabilityExponentRate
  have exponentialOrder : Real.exp (-probabilityCoefficient mass h * action) <
      Real.exp (-amplitudeCoefficient mass h * action) := Real.exp_lt_exp.mpr exponentOrder
  have rateOrder : prefactor * Real.exp (-probabilityCoefficient mass h * action) <
      prefactor * Real.exp (-amplitudeCoefficient mass h * action) :=
    by nlinarith [mul_pos prefactorPositive (sub_pos.mpr exponentialOrder)]
  exact ne_of_gt rateOrder

theorem coulomb_log_rate_is_log_prefactor_minus_action
    (mass h prefactor chargeScale logBase energy : Real)
    (prefactorPositive : 0 < prefactor) :
    coulombLogRate mass h prefactor chargeScale logBase energy =
      Real.log prefactor / Real.log logBase -
        probabilityCoefficient mass h * coulombAction chargeScale energy / Real.log logBase := by
  unfold coulombLogRate coulombComparisonRate probabilityExponentRate
  rw [Real.log_mul (ne_of_gt prefactorPositive) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The Coulomb derivative is imported analysis. Lean computes the slope of
the actual log-rate function, including the necessary change-of-base factor. -/
theorem coulomb_action_derivative_establishes_log_slope
    (mass h prefactor chargeScale logBase energy : Real)
    (hPositive : 0 < h) (prefactorPositive : 0 < prefactor)
    (baseGreater : 1 < logBase) (energyPositive : 0 < energy)
    (calculation : HasDerivAt (coulombAction chargeScale)
      (-(Real.pi * chargeScale) / (4 * Real.rpow energy (3 / 2 : Real))) energy) :
    HasDerivAt (coulombLogRate mass h prefactor chargeScale logBase)
      (printedNaturalLogSlope mass h chargeScale energy / Real.log logBase) energy := by
  have functionIdentity : coulombLogRate mass h prefactor chargeScale logBase =
      fun e => Real.log prefactor / Real.log logBase -
        probabilityCoefficient mass h * coulombAction chargeScale e / Real.log logBase :=
    funext (fun e => coulomb_log_rate_is_log_prefactor_minus_action
      mass h prefactor chargeScale logBase e prefactorPositive)
  rw [functionIdentity]
  convert ((calculation.const_mul (probabilityCoefficient mass h)).div_const
    (Real.log logBase)).const_sub (Real.log prefactor / Real.log logBase) using 1
  unfold probabilityCoefficient printedNaturalLogSlope
  have powerPositive : 0 < Real.rpow energy (3 / 2 : Real) := Real.rpow_pos_of_pos energyPositive _
  have logPositive := Real.log_pos baseGreater
  field_simp

theorem coulomb_log_slope_decreases_with_energy
    (mass h chargeScale logBase lowerEnergy higherEnergy : Real)
    (massPositive : 0 < mass) (hPositive : 0 < h) (chargePositive : 0 < chargeScale)
    (baseGreater : 1 < logBase) (lowerPositive : 0 < lowerEnergy)
    (ordered : lowerEnergy < higherEnergy) :
    printedNaturalLogSlope mass h chargeScale higherEnergy / Real.log logBase <
      printedNaturalLogSlope mass h chargeScale lowerEnergy / Real.log logBase := by
  have numeratorPositive : 0 < Real.pi ^ 2 * Real.sqrt (2 * mass) * chargeScale := by positivity
  have powerPositive := Real.rpow_pos_of_pos lowerPositive (3 / 2 : Real)
  have powerOrder : Real.rpow lowerEnergy (3 / 2 : Real) <
      Real.rpow higherEnergy (3 / 2 : Real) :=
    Real.rpow_lt_rpow (le_of_lt lowerPositive) ordered (by norm_num)
  have denominatorOrder : h * Real.rpow lowerEnergy (3 / 2 : Real) <
      h * Real.rpow higherEnergy (3 / 2 : Real) := by
    nlinarith [mul_pos hPositive (sub_pos.mpr powerOrder)]
  unfold printedNaturalLogSlope
  exact (div_lt_div_iff_of_pos_right (Real.log_pos baseGreater)).mpr
    (div_lt_div_of_pos_left numeratorPositive (mul_pos hPositive powerPositive) denominatorOrder)

namespace Countermodels

theorem actual_barrier_action_does_not_identify_the_two_printed_rate_readings :
    barrierAction (fun _ => 2) 1 0 1 = 1 ∧
      literalEquationSixRate (1 / 2) (2 * Real.pi) 1
          (barrierAction (fun _ => 2) 1 0 1) ≠
        probabilityExponentRate (1 / 2) (2 * Real.pi) 1
          (barrierAction (fun _ => 2) 1 0 1) := by
  have action : barrierAction (fun _ => 2) 1 0 1 = 1 := by
    norm_num [barrierAction]
    change (1 : Real) * Real.sqrt 1 = 1
    norm_num
  refine ⟨action, ?_⟩
  rw [action]
  exact literal_equation_six_and_probability_reading_are_distinct _ _ _ _
    (by norm_num) (by positivity) (by norm_num) (by norm_num)

theorem actual_log_rate_slope_depends_on_the_logarithm_base :
    HasDerivAt (fun energy : Real => Real.log (Real.exp energy) / Real.log (Real.exp 2))
        (1 / 2 : Real) 0 ∧
      ¬HasDerivAt (fun energy : Real => Real.log (Real.exp energy) / Real.log (Real.exp 2))
        (1 : Real) 0 := by
  have slope : HasDerivAt
      (fun energy : Real => Real.log (Real.exp energy) / Real.log (Real.exp 2))
      (1 / 2 : Real) 0 := by
    simpa only [Real.log_exp, id_eq] using (hasDerivAt_id (0 : Real)).div_const 2
  refine ⟨slope, ?_⟩
  intro unchanged
  have impossible := slope.unique unchanged
  norm_num at impossible

/-- In units h = 2 pi and m = 1/2, this is a common radial potential
1 + 1/r^2 plus the actual n(n+1)/r^2 centrifugal contribution. -/
noncomputable def centrifugalControlPotential (angular : Nat) (radius : Real) : Real :=
  1 + (1 + (angular : Real) * ((angular : Real) + 1)) / radius ^ 2

noncomputable def centrifugalControlRate (angular : Nat) : Real :=
  literalEquationSixRate (1 / 2) (2 * Real.pi) 1
    (barrierAction (centrifugalControlPotential angular) 1 1 2)

theorem centrifugal_control_has_continuous_integrand (angular : Nat) :
    ContinuousOn (fun radius => Real.sqrt (centrifugalControlPotential angular radius - 1))
      (Set.Icc 1 2) := by
  apply ContinuousOn.sqrt
  apply ContinuousOn.sub _ continuousOn_const
  unfold centrifugalControlPotential
  apply ContinuousOn.add continuousOn_const
  apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
  intro radius membership
  exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : Real) < 1) membership.1))

theorem centrifugal_control_has_finite_integral (angular : Nat) :
    IntervalIntegrable
      (fun radius => Real.sqrt (centrifugalControlPotential angular radius - 1))
      MeasureTheory.volume 1 2 :=
  (centrifugal_control_has_continuous_integrand angular).intervalIntegrable_of_Icc (by norm_num)

theorem centrifugal_control_raises_potential (radius : Real) (positive : 0 < radius) :
    centrifugalControlPotential 0 radius < centrifugalControlPotential 1 radius := by
  have inversePositive : 0 < (radius ^ 2)⁻¹ := by positivity
  norm_num [centrifugalControlPotential, div_eq_mul_inv]
  linarith

theorem centrifugal_control_increases_actual_barrier_action :
    barrierAction (centrifugalControlPotential 0) 1 1 2 <
      barrierAction (centrifugalControlPotential 1) 1 1 2 := by
  have strict (radius : Real) (positive : 0 < radius) :
      Real.sqrt (centrifugalControlPotential 0 radius - 1) <
        Real.sqrt (centrifugalControlPotential 1 radius - 1) := by
    have gap : 0 ≤ centrifugalControlPotential 0 radius - 1 := by
      simp only [centrifugalControlPotential, Nat.cast_zero, zero_add, zero_mul, add_zero,
        add_sub_cancel_left]
      positivity
    exact Real.sqrt_lt_sqrt gap (sub_lt_sub_right (centrifugal_control_raises_potential radius positive) 1)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (1 : Real) < 2)
    (centrifugal_control_has_continuous_integrand 0)
    (centrifugal_control_has_continuous_integrand 1)
  · intro radius membership
    exact le_of_lt (strict radius (lt_trans (by norm_num) membership.1))
  · exact ⟨1, by norm_num, strict 1 (by norm_num)⟩

theorem centrifugal_suppression_does_not_make_the_decay_rate_zero :
    (∀ radius, 0 < radius -> centrifugalControlPotential 0 radius < centrifugalControlPotential 1 radius) ∧
      0 < centrifugalControlRate 1 ∧
      centrifugalControlRate 1 < centrifugalControlRate 0 ∧
      ¬centrifugalControlRate 1 = 0 := by
  have positive : 0 < centrifugalControlRate 1 := by
    unfold centrifugalControlRate literalEquationSixRate
    positivity
  have coefficientPositive : 0 < amplitudeCoefficient (1 / 2) (2 * Real.pi) := by
    unfold amplitudeCoefficient
    positivity
  have actionOrder := centrifugal_control_increases_actual_barrier_action
  have exponentialOrder :
      -amplitudeCoefficient (1 / 2) (2 * Real.pi) *
          barrierAction (centrifugalControlPotential 1) 1 1 2 <
        -amplitudeCoefficient (1 / 2) (2 * Real.pi) *
          barrierAction (centrifugalControlPotential 0) 1 1 2 := by
    nlinarith [mul_pos coefficientPositive (sub_pos.mpr actionOrder)]
  refine ⟨centrifugal_control_raises_potential, positive, ?_, ne_of_gt positive⟩
  unfold centrifugalControlRate literalEquationSixRate
  simp only [one_mul]
  exact Real.exp_lt_exp.mpr exponentialOrder

end Countermodels

end BarrierMechanics

structure GamowTypes where
  Description : Type u
  System : Type u
  State : Type u
  Channel : Type u
  Barrier : Type u
  Potential : Type u
  Energy : Type u
  Wave : Type u
  Rate : Type u
  AngularMomentum : Type u
  Transition : Type u
  Law : Type u
  Regime : Type u

/-- Gamow's two paper-local applications of the damped radial decay route. -/
inductive GamowFiniteBarrierDecayDerivation where
  | dampedOutgoingStateAndLowerRadialTransfer
  | dampedOutgoingStateAndHigherRadialTransfer
deriving DecidableEq, Repr

inductive GamowTheory where
  | waveMechanicalAlphaDecay
deriving DecidableEq, Repr

inductive GamowWorld where
  | radioactiveNuclearFamily
deriving DecidableEq, Repr

/--
Journal pp. 206-209, selected value-level content of the simple rectangular
barrier calculation. The readout keeps the one-dimensional wave equation,
allowed and forbidden wave numbers, region solutions, boundary matching,
equation (3), the post-equation-(4) leading exponential, and a separate
outgoing spatial profile local to Gamow's paper. Branch functions,
derivatives, current, and finite-region probability have their actual
mathematical meanings. Wave matching and the leading interior normalization
remain explicit calculation inputs.
-/
structure SimpleBarrierFormulaReadout where
  massValue : Real
  planckConstantValue : Real
  realEnergyValue : Real
  barrierHeightValue : Real
  barrierWidthValue : Real
  interiorHalfWidthValue : Real
  amplitudeValue : Real
  leftPhaseValue : Real
  rightPhaseValue : Real
  matchingAngleValue : Real
  allowedWaveNumberValue : Real
  forbiddenWaveNumberValue : Real
  firstBarrierCoefficientValue : Real
  secondBarrierCoefficientValue : Real
  rightStandingAmplitudeValue : Real
  orderOneNormalizationValue : Real
  decayRateValue : Real
  fullWaveFunctionValueAt : Real -> Real -> Complex
  stationaryAmplitudeValueAt : Real -> Real
  transmittedSuppressionValue : Real
  complexEnergyValue : Complex
  outgoingSpatialAmplitudeValueAt : Real -> Complex
  outgoingPhaseValue : Real
  leadingOrderToleranceValue : Real
  normalizationComparisonBoundValue : Real

namespace SimpleBarrierFormulaReadout

noncomputable def rectangularPotentialValueAt
    (readout : SimpleBarrierFormulaReadout) (coordinate : Real) : Real :=
  if 0 ≤ coordinate ∧ coordinate ≤ readout.barrierWidthValue
  then readout.barrierHeightValue else 0

noncomputable def leftRegionAmplitudeValueAt
    (readout : SimpleBarrierFormulaReadout) (coordinate : Real) : Real :=
  readout.amplitudeValue *
    Real.cos (readout.allowedWaveNumberValue * coordinate + readout.leftPhaseValue)

noncomputable def barrierRegionAmplitudeValueAt
    (readout : SimpleBarrierFormulaReadout) (coordinate : Real) : Real :=
  readout.firstBarrierCoefficientValue *
      Real.exp (-(readout.forbiddenWaveNumberValue * coordinate)) +
    readout.secondBarrierCoefficientValue *
      Real.exp (readout.forbiddenWaveNumberValue * coordinate)

/-- C is the right standing-wave coefficient. Incidence is from the right,
so it is not a transmitted-wave coefficient. -/
noncomputable def rightRegionAmplitudeValueAt
    (readout : SimpleBarrierFormulaReadout) (coordinate : Real) : Real :=
  readout.rightStandingAmplitudeValue *
    Real.cos (readout.allowedWaveNumberValue * coordinate + readout.rightPhaseValue)

/-- Equation (4a): the quadrature combination of the two real standing
solutions travels to the left in the paper's positive-time convention. -/
noncomputable def travellingLeftAmplitudeAt
    (readout : SimpleBarrierFormulaReadout) : Real -> Complex :=
  WaveMechanics.planeWave
    ((readout.amplitudeValue : Complex) *
      Complex.exp (Complex.I * (readout.leftPhaseValue : Complex)))
    readout.allowedWaveNumberValue

noncomputable def dampedAmplitudeFactorValueAt
    (readout : SimpleBarrierFormulaReadout) (time : Real) : Real :=
  ‖WaveMechanics.timePhase readout.planckConstantValue readout.complexEnergyValue time‖

def WaveDomainAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  0 < readout.massValue ∧
    0 < readout.planckConstantValue ∧
      0 < readout.realEnergyValue ∧
        readout.realEnergyValue < readout.barrierHeightValue ∧
          0 < readout.barrierWidthValue ∧
            0 < readout.allowedWaveNumberValue ∧
              0 < readout.forbiddenWaveNumberValue ∧
                Real.sin readout.matchingAngleValue ≠ 0 ∧
                  readout.amplitudeValue ≠ 0

def DecayDomainAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  0 < readout.interiorHalfWidthValue ∧
    0 < readout.orderOneNormalizationValue ∧
      0 < readout.decayRateValue

def FormulaDomainAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.WaveDomainAt ∧ readout.DecayDomainAt

theorem quadrature_combination_is_the_travelling_left_wave
    (readout : SimpleBarrierFormulaReadout) (coordinate : Real) :
    (readout.leftRegionAmplitudeValueAt coordinate : Complex) +
        Complex.I * (readout.amplitudeValue *
          Real.cos (readout.allowedWaveNumberValue * coordinate +
            readout.leftPhaseValue - Real.pi / 2) : Real) =
      readout.travellingLeftAmplitudeAt coordinate := by
  rw [Real.cos_sub_pi_div_two]
  unfold leftRegionAmplitudeValueAt travellingLeftAmplitudeAt WaveMechanics.planeWave
  rw [mul_assoc, ← Complex.exp_add]
  have exponent :
      Complex.I * (readout.leftPhaseValue : Complex) +
        Complex.I * (readout.allowedWaveNumberValue * coordinate : Real) =
      ((readout.allowedWaveNumberValue * coordinate + readout.leftPhaseValue : Real) : Complex) *
        Complex.I := by push_cast; ring
  rw [exponent, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem travelling_left_wave_has_nonzero_outgoing_current
    (readout : SimpleBarrierFormulaReadout)
    (domain : readout.WaveDomainAt) (coordinate : Real) :
    0 < WaveMechanics.density readout.travellingLeftAmplitudeAt coordinate ∧
      WaveMechanics.current readout.planckConstantValue readout.massValue
        readout.travellingLeftAmplitudeAt coordinate < 0 := by
  rcases domain with ⟨mass, h, energy, gap, width, k, kappa, angle, amplitude⟩
  have amplitudeSquare : 0 < readout.amplitudeValue ^ 2 := sq_pos_of_ne_zero amplitude
  have coefficientNorm :
      ‖(readout.amplitudeValue : Complex) *
        Complex.exp (Complex.I * (readout.leftPhaseValue : Complex))‖ ^ 2 =
      readout.amplitudeValue ^ 2 := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold travellingLeftAmplitudeAt
  rw [WaveMechanics.plane_wave_density, WaveMechanics.plane_wave_current, coefficientNorm]
  refine ⟨amplitudeSquare, ?_⟩
  have positive : 0 < readout.planckConstantValue / (2 * Real.pi * readout.massValue) *
      readout.allowedWaveNumberValue * readout.amplitudeValue ^ 2 := by positivity
  linarith

/--
Journal p. 206, immediately before equation (1): the time dependence is
separated from the real stationary amplitude with the printed
exp(2 pi i E t / h) phase.
-/
def SeparatedTimeDependenceAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  ∀ coordinate time,
    readout.fullWaveFunctionValueAt coordinate time =
      (readout.stationaryAmplitudeValueAt coordinate : Complex) *
        Complex.exp
          (Complex.I *
            ((2 * Real.pi * readout.realEnergyValue * time /
              readout.planckConstantValue : Real) : Complex))

/--
Journal p. 206, equation (1): after separating the time phase, the selected
stationary amplitude obeys the one-dimensional Schrodinger equation away
from the two potential jumps. A globally C2 solution is not required at
those jumps; the first-derivative matching is a separate condition.
-/
def EquationOneAmplitudeAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  ∀ coordinate,
    coordinate ≠ 0 -> coordinate ≠ readout.barrierWidthValue ->
      DifferentiableAt Real readout.stationaryAmplitudeValueAt coordinate ∧
      DifferentiableAt Real (deriv readout.stationaryAmplitudeValueAt) coordinate ∧
      deriv (deriv readout.stationaryAmplitudeValueAt) coordinate +
        ((8 * Real.pi ^ 2 * readout.massValue) /
          readout.planckConstantValue ^ 2) *
          (readout.realEnergyValue -
            readout.rectangularPotentialValueAt coordinate) *
            readout.stationaryAmplitudeValueAt coordinate = 0

/--
Journal p. 206, equations (2a)-(2b) and the displayed region solutions:
oscillatory amplitudes outside the rectangle and two exponentials inside it.
The analytic branch functions are defined on all real coordinates, so their
interface derivatives cannot be changed by unspecified extensions. Only the
corresponding region is equated with the physical stationary amplitude.
-/
def EquationsTwoRegionSolutionsAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.allowedWaveNumberValue =
      (2 * Real.pi * Real.sqrt (2 * readout.massValue) /
        readout.planckConstantValue) *
        Real.sqrt readout.realEnergyValue ∧
    readout.forbiddenWaveNumberValue =
      (2 * Real.pi * Real.sqrt (2 * readout.massValue) /
        readout.planckConstantValue) *
        Real.sqrt
          (readout.barrierHeightValue - readout.realEnergyValue) ∧
      (∀ coordinate,
        coordinate ≤ 0 ->
          readout.stationaryAmplitudeValueAt coordinate =
              readout.leftRegionAmplitudeValueAt coordinate) ∧
        (∀ coordinate,
          0 ≤ coordinate ->
            coordinate ≤ readout.barrierWidthValue ->
              readout.stationaryAmplitudeValueAt coordinate =
                  readout.barrierRegionAmplitudeValueAt coordinate) ∧
          ∀ coordinate,
            readout.barrierWidthValue ≤ coordinate ->
              readout.stationaryAmplitudeValueAt coordinate =
                  readout.rightRegionAmplitudeValueAt coordinate

/--
Journal pp. 206-207: both the amplitude and its first derivative match at
the two rectangular interfaces.
-/
def InterfaceMatchingAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.leftRegionAmplitudeValueAt 0 =
      readout.barrierRegionAmplitudeValueAt 0 ∧
    deriv readout.leftRegionAmplitudeValueAt 0 =
      deriv readout.barrierRegionAmplitudeValueAt 0 ∧
      readout.barrierRegionAmplitudeValueAt readout.barrierWidthValue =
        readout.rightRegionAmplitudeValueAt readout.barrierWidthValue ∧
        deriv readout.barrierRegionAmplitudeValueAt
            readout.barrierWidthValue =
          deriv readout.rightRegionAmplitudeValueAt
            readout.barrierWidthValue

/--
Journal p. 206 and p. 207, equation (3): the first interface fixes the two
barrier coefficients and matching angle, while the second fixes the printed
three-term expression for the squared right standing-wave amplitude C.
-/
def EquationThreeMatchedAmplitudeAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  Real.sin readout.matchingAngleValue =
      1 /
        Real.sqrt
          (1 +
            (readout.allowedWaveNumberValue /
              readout.forbiddenWaveNumberValue) ^ 2) ∧
    readout.firstBarrierCoefficientValue =
      readout.amplitudeValue /
          (2 * Real.sin readout.matchingAngleValue) *
        Real.sin
          (readout.leftPhaseValue + readout.matchingAngleValue) ∧
      readout.secondBarrierCoefficientValue =
        -(readout.amplitudeValue /
            (2 * Real.sin readout.matchingAngleValue) *
          Real.sin
            (readout.leftPhaseValue - readout.matchingAngleValue)) ∧
        readout.rightStandingAmplitudeValue ^ 2 =
          readout.amplitudeValue ^ 2 /
              (4 * Real.sin readout.matchingAngleValue ^ 2) *
            (((1 +
                (readout.forbiddenWaveNumberValue /
                  readout.allowedWaveNumberValue) ^ 2) *
                Real.sin
                    (readout.leftPhaseValue -
                      readout.matchingAngleValue) ^ 2 *
                  Real.exp
                    (2 * readout.barrierWidthValue *
                      readout.forbiddenWaveNumberValue)) -
              ((1 -
                  (readout.forbiddenWaveNumberValue /
                    readout.allowedWaveNumberValue) ^ 2) *
                2 *
                  Real.sin
                    (readout.leftPhaseValue -
                      readout.matchingAngleValue) *
                    Real.sin
                      (readout.leftPhaseValue +
                        readout.matchingAngleValue)) +
              ((1 +
                  (readout.forbiddenWaveNumberValue /
                    readout.allowedWaveNumberValue) ^ 2) *
                Real.sin
                    (readout.leftPhaseValue +
                      readout.matchingAngleValue) ^ 2 *
                  Real.exp
                    (-(2 * readout.barrierWidthValue *
                      readout.forbiddenWaveNumberValue))))

noncomputable def AmplitudeBarrierExponentAt
    (readout : SimpleBarrierFormulaReadout) : Real :=
  (2 * Real.pi * readout.barrierWidthValue *
      Real.sqrt (2 * readout.massValue) /
    readout.planckConstantValue) *
    Real.sqrt (readout.barrierHeightValue - readout.realEnergyValue)

noncomputable def ProbabilityBarrierExponentAt
    (readout : SimpleBarrierFormulaReadout) : Real :=
  (4 * Real.pi * readout.barrierWidthValue *
      Real.sqrt (2 * readout.massValue) /
    readout.planckConstantValue) *
    Real.sqrt (readout.barrierHeightValue - readout.realEnergyValue)

/--
Journal p. 208, immediately after equation (4b): the energy dependence of
the transmitted amplitude is governed by this leading exponential factor.
This is not an exact transmission coefficient including its prefactor.
-/
def PostEquationFourTransmissionFactorAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.transmittedSuppressionValue =
    Real.exp (-readout.AmplitudeBarrierExponentAt)

/--
Journal pp. 208-209: the outgoing-state matching conflict is repaired by the
complex energy E = E_0 + i h lambda/(4 pi), and the old amplitude acquires
the printed exp(-lambda t / 2) damping factor.
-/
def ComplexEnergyRelationAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  let imaginaryEnergy :=
    readout.planckConstantValue * readout.decayRateValue /
      (4 * Real.pi)
  readout.complexEnergyValue =
      (readout.realEnergyValue : Complex) +
        Complex.I * (imaginaryEnergy : Complex)

def ComplexEnergyAndDampingAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.ComplexEnergyRelationAt ∧
    ∀ time,
      readout.dampedAmplitudeFactorValueAt time =
        Real.exp (-((readout.decayRateValue / 2) * time))

noncomputable def EquationFivePrefactorAt
    (readout : SimpleBarrierFormulaReadout) : Real :=
  (4 * readout.planckConstantValue * readout.allowedWaveNumberValue *
      Real.sin readout.matchingAngleValue ^ 2) /
    (Real.pi * readout.massValue *
      (1 +
        (readout.forbiddenWaveNumberValue /
          readout.allowedWaveNumberValue) ^ 2) *
      (2 *
        (readout.barrierWidthValue + readout.interiorHalfWidthValue) *
        readout.orderOneNormalizationValue))

/--
Journal p. 209, equation (5): the simple symmetric-barrier decay constant is
the printed prefactor times the squared-tunneling exponential. The current
integral producing the prefactor remains imported mathematics.
-/
def EquationFiveSimpleDecayFormulaAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.decayRateValue =
    readout.EquationFivePrefactorAt *
      Real.exp (-readout.ProbabilityBarrierExponentAt)

noncomputable def outgoingBoundaryRadius
    (readout : SimpleBarrierFormulaReadout) : Real :=
  readout.barrierWidthValue + readout.interiorHalfWidthValue

noncomputable def initialInteriorProbability
    (readout : SimpleBarrierFormulaReadout) : Real :=
  ∫ coordinate in -readout.outgoingBoundaryRadius..readout.outgoingBoundaryRadius,
    WaveMechanics.density readout.outgoingSpatialAmplitudeValueAt coordinate

/-- Selected small-width and large-opacity cutoffs for the leading-shape
model of pp. 207-209. These are explicit regime parameters, not claimed
numerical error bounds supplied by Gamow. The order-one normalization is
bounded separately, without identifying it with one. -/
def LeadingOrderRegimeAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  0 < readout.leadingOrderToleranceValue ∧
    readout.leadingOrderToleranceValue < 1 ∧
      1 / readout.leadingOrderToleranceValue ≤
        readout.barrierWidthValue * readout.forbiddenWaveNumberValue ∧
      |readout.decayRateValue| * readout.planckConstantValue /
          readout.realEnergyValue ≤ readout.leadingOrderToleranceValue ∧
      1 ≤ readout.normalizationComparisonBoundValue ∧
      1 / readout.normalizationComparisonBoundValue ≤
        readout.orderOneNormalizationValue ∧
      readout.orderOneNormalizationValue ≤ readout.normalizationComparisonBoundValue

/-- The outgoing branches of p. 208 have opposite spatial phase signs.
Actual derivatives at both ends determine the signed probability currents. -/
def OutgoingBoundaryValuesAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  let radius := readout.outgoingBoundaryRadius
  let profile := readout.outgoingSpatialAmplitudeValueAt
  let rightCoefficient := (readout.amplitudeValue : Complex) *
    Complex.exp (Complex.I * (readout.outgoingPhaseValue : Complex))
  let leftCoefficient := (readout.amplitudeValue : Complex) *
    Complex.exp (Complex.I * ((-readout.outgoingPhaseValue : Real) : Complex))
  profile radius =
      WaveMechanics.planeWave rightCoefficient (-readout.allowedWaveNumberValue) radius ∧
    HasDerivAt profile
      (Complex.I * ((-readout.allowedWaveNumberValue : Real) : Complex) * profile radius)
      radius ∧
    profile (-radius) =
      WaveMechanics.planeWave leftCoefficient readout.allowedWaveNumberValue (-radius) ∧
    HasDerivAt profile
      (Complex.I * (readout.allowedWaveNumberValue : Complex) * profile (-radius))
      (-radius)

/-- The pp. 207-209 leading standing-wave normalization calculation is an
input about the actual finite-interval integral, not an assigned probability.
It supplies no decay-rate or survival-law conclusion. -/
def LeadingInteriorNormalizationAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  IntervalIntegrable (WaveMechanics.density readout.outgoingSpatialAmplitudeValueAt)
      MeasureTheory.volume (-readout.outgoingBoundaryRadius) readout.outgoingBoundaryRadius ∧
    readout.initialInteriorProbability =
      readout.amplitudeValue ^ 2 / (4 * Real.sin readout.matchingAngleValue ^ 2) *
        (1 + (readout.forbiddenWaveNumberValue / readout.allowedWaveNumberValue) ^ 2) *
        Real.exp readout.ProbabilityBarrierExponentAt *
        (2 * readout.outgoingBoundaryRadius * readout.orderOneNormalizationValue)

/-- Raw leading-order inputs. The real-energy standing solution and the
complex-energy outgoing profile are different waves. Conservation is imposed
on the latter in the finite interval used in the original paper. -/
def QuasistationaryCalculationAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  0 < readout.interiorHalfWidthValue ∧
    0 < readout.orderOneNormalizationValue ∧
    readout.LeadingOrderRegimeAt ∧
    readout.ComplexEnergyRelationAt ∧
    readout.OutgoingBoundaryValuesAt ∧
    readout.LeadingInteriorNormalizationAt ∧
    WaveMechanics.ConservesInteriorProbabilityAt
      readout.planckConstantValue readout.massValue readout.complexEnergyValue
      readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius 0

def WaveFormulaAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.WaveDomainAt ∧
    readout.SeparatedTimeDependenceAt ∧
      readout.EquationOneAmplitudeAt ∧
        readout.EquationsTwoRegionSolutionsAt ∧
          readout.InterfaceMatchingAt ∧
            readout.EquationThreeMatchedAmplitudeAt ∧
              readout.PostEquationFourTransmissionFactorAt

def SourceFormulaAt
    (readout : SimpleBarrierFormulaReadout) : Prop :=
  readout.WaveFormulaAt ∧
    readout.DecayDomainAt ∧
      readout.ComplexEnergyAndDampingAt ∧
        readout.EquationFiveSimpleDecayFormulaAt ∧
          readout.QuasistationaryCalculationAt

theorem complex_energy_relation_derives_damping
    (readout : SimpleBarrierFormulaReadout)
    (hNonzero : readout.planckConstantValue ≠ 0)
    (energy : readout.ComplexEnergyRelationAt) :
    readout.ComplexEnergyAndDampingAt := by
  refine ⟨energy, ?_⟩
  intro time
  unfold dampedAmplitudeFactorValueAt
  rw [energy]
  exact WaveMechanics.complex_energy_gives_amplitude_damping
    readout.planckConstantValue readout.realEnergyValue readout.decayRateValue time hNonzero

theorem outgoing_boundary_values_determine_actual_flux
    (readout : SimpleBarrierFormulaReadout)
    (boundary : readout.OutgoingBoundaryValuesAt) :
    WaveMechanics.current readout.planckConstantValue readout.massValue
        readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius -
      WaveMechanics.current readout.planckConstantValue readout.massValue
        readout.outgoingSpatialAmplitudeValueAt (-readout.outgoingBoundaryRadius) =
      readout.planckConstantValue * readout.allowedWaveNumberValue /
          (Real.pi * readout.massValue) * readout.amplitudeValue ^ 2 := by
  rcases boundary with ⟨rightValue, rightDerivative, leftValue, leftDerivative⟩
  have planeDensity (phase waveNumber coordinate : Real) :
      ‖WaveMechanics.planeWave ((readout.amplitudeValue : Complex) *
          Complex.exp (Complex.I * (phase : Complex))) waveNumber coordinate‖ ^ 2 =
        readout.amplitudeValue ^ 2 := by
    change WaveMechanics.density _ coordinate = _
    rw [WaveMechanics.plane_wave_density, norm_mul,
      Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have rightDensity :
      WaveMechanics.density readout.outgoingSpatialAmplitudeValueAt
          readout.outgoingBoundaryRadius = readout.amplitudeValue ^ 2 := by
    rw [WaveMechanics.density, rightValue]
    exact planeDensity _ _ _
  have leftDensity :
      WaveMechanics.density readout.outgoingSpatialAmplitudeValueAt
          (-readout.outgoingBoundaryRadius) = readout.amplitudeValue ^ 2 := by
    rw [WaveMechanics.density, leftValue]
    exact planeDensity _ _ _
  rw [WaveMechanics.current_of_phase_derivative _ _ _ _ _ rightDerivative,
    WaveMechanics.current_of_phase_derivative _ _ _ _ _ leftDerivative,
    rightDensity, leftDensity]
  ring

theorem leading_interior_normalization_is_positive
    (readout : SimpleBarrierFormulaReadout)
    (domain : readout.WaveDomainAt)
    (interior : 0 < readout.interiorHalfWidthValue)
    (normalization : 0 < readout.orderOneNormalizationValue)
    (calculation : readout.LeadingInteriorNormalizationAt) :
    0 < readout.initialInteriorProbability := by
  rcases domain with ⟨mass, h, energy, gap, width, k, kappa, angle, amplitude⟩
  have amplitudeSquare : 0 < readout.amplitudeValue ^ 2 := sq_pos_of_ne_zero amplitude
  have angleSquare : 0 < Real.sin readout.matchingAngleValue ^ 2 := sq_pos_of_ne_zero angle
  rw [calculation.2]
  unfold outgoingBoundaryRadius
  positivity

theorem quasistationary_conservation_determines_rate
    (readout : SimpleBarrierFormulaReadout)
    (domain : readout.WaveDomainAt)
    (calculation : readout.QuasistationaryCalculationAt) :
    readout.decayRateValue * readout.initialInteriorProbability =
      readout.planckConstantValue * readout.allowedWaveNumberValue /
        (Real.pi * readout.massValue) * readout.amplitudeValue ^ 2 := by
  rcases calculation with ⟨_interior, _normalization, _regime, energy,
    boundary, _norm, conservation⟩
  rw [energy] at conservation
  have balance := WaveMechanics.conservation_identifies_rate_times_interior_probability
    readout.planckConstantValue readout.massValue readout.realEnergyValue
    readout.decayRateValue readout.outgoingSpatialAmplitudeValueAt
    readout.outgoingBoundaryRadius (ne_of_gt domain.2.1) conservation
  exact balance.trans (readout.outgoing_boundary_values_determine_actual_flux boundary)

theorem quasistationary_inputs_derive_equation_five
    (readout : SimpleBarrierFormulaReadout)
    (domain : readout.WaveDomainAt)
    (calculation : readout.QuasistationaryCalculationAt) :
    readout.EquationFiveSimpleDecayFormulaAt := by
  have balance := readout.quasistationary_conservation_determines_rate domain calculation
  rcases calculation with ⟨interior, normalization, _regime, _energy,
    _boundary, norm, _conservation⟩
  have positive := readout.leading_interior_normalization_is_positive
    domain interior normalization norm
  have rate := (eq_div_iff (ne_of_gt positive)).mpr balance
  rcases domain with ⟨mass, h, energy, gap, width, k, kappa, angle, amplitude⟩
  have shapePositive : 0 < 1 +
      (readout.forbiddenWaveNumberValue / readout.allowedWaveNumberValue) ^ 2 := by positivity
  have radiusPositive : 0 < readout.outgoingBoundaryRadius := add_pos width interior
  unfold EquationFiveSimpleDecayFormulaAt EquationFivePrefactorAt
  rw [rate, norm.2, Real.exp_neg]
  unfold outgoingBoundaryRadius at *
  field_simp

theorem wave_and_quasistationary_inputs_derive_source_formula
    (readout : SimpleBarrierFormulaReadout)
    (wave : readout.WaveFormulaAt)
    (calculation : readout.QuasistationaryCalculationAt) :
    readout.SourceFormulaAt := by
  have positive := readout.leading_interior_normalization_is_positive
    wave.1 calculation.1 calculation.2.1 calculation.2.2.2.2.2.1
  have balance := readout.quasistationary_conservation_determines_rate wave.1 calculation
  have fluxPositive : 0 < readout.planckConstantValue * readout.allowedWaveNumberValue /
      (Real.pi * readout.massValue) * readout.amplitudeValue ^ 2 := by
    rcases wave.1 with ⟨mass, h, energy, gap, width, k, kappa, angle, amplitude⟩
    have amplitudeSquare : 0 < readout.amplitudeValue ^ 2 := sq_pos_of_ne_zero amplitude
    positivity
  have ratePositive : 0 < readout.decayRateValue := by nlinarith [balance]
  exact ⟨wave, ⟨calculation.1, calculation.2.1, ratePositive⟩,
    readout.complex_energy_relation_derives_damping (ne_of_gt wave.1.2.1)
      calculation.2.2.2.1,
    readout.quasistationary_inputs_derive_equation_five wave.1 calculation,
    calculation⟩

theorem probability_exponent_is_twice_amplitude_exponent
    (readout : SimpleBarrierFormulaReadout) :
    readout.ProbabilityBarrierExponentAt =
      2 * readout.AmplitudeBarrierExponentAt := by
  simp [ProbabilityBarrierExponentAt, AmplitudeBarrierExponentAt]
  ring

theorem region_wave_numbers_identify_both_barrier_exponents
    (readout : SimpleBarrierFormulaReadout)
    (regions : readout.EquationsTwoRegionSolutionsAt) :
    readout.AmplitudeBarrierExponentAt =
        readout.barrierWidthValue * readout.forbiddenWaveNumberValue ∧
      readout.ProbabilityBarrierExponentAt =
        2 * (readout.barrierWidthValue * readout.forbiddenWaveNumberValue) := by
  have amplitude : readout.AmplitudeBarrierExponentAt =
      readout.barrierWidthValue * readout.forbiddenWaveNumberValue := by
    rw [regions.2.1]
    unfold AmplitudeBarrierExponentAt
    ring
  exact ⟨amplitude, (readout.probability_exponent_is_twice_amplitude_exponent).trans
    (congrArg (fun x : Real => 2 * x) amplitude)⟩

/--
For a positive-width barrier strictly above the selected positive energy,
Gamow's post-equation-(4) amplitude exponent is strictly positive.
-/
theorem amplitude_barrier_exponent_is_positive
    (readout : SimpleBarrierFormulaReadout)
    (domain : readout.WaveDomainAt) :
    0 < readout.AmplitudeBarrierExponentAt := by
  rcases domain with
    ⟨massPositive, planckPositive, _energyPositive, belowBarrier,
      widthPositive, _allowedPositive, _forbiddenPositive,
      _matchingAngle, _nonzeroAmplitude⟩
  have gapPositive :
      0 < readout.barrierHeightValue - readout.realEnergyValue :=
    sub_pos.mpr belowBarrier
  unfold AmplitudeBarrierExponentAt
  positivity

/--
The leading exponential is strictly between zero and one for a positive
finite forbidden barrier. It is not the full transmission amplitude.
-/
theorem transmission_factor_is_strictly_between_zero_and_one
    (readout : SimpleBarrierFormulaReadout)
    (domain : readout.WaveDomainAt)
    (factor : readout.PostEquationFourTransmissionFactorAt) :
    0 < readout.transmittedSuppressionValue /\
      readout.transmittedSuppressionValue < 1 := by
  rw [factor]
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_lt_one_iff.mpr
    exact neg_lt_zero.mpr
      (readout.amplitude_barrier_exponent_is_positive domain)

/--
Lower energy produces stronger suppression only when mass, Planck scale,
barrier width, and barrier height are held fixed.
-/
theorem lower_energy_has_stronger_transmission_suppression
    (lower higher : SimpleBarrierFormulaReadout)
    (lowerDomain : lower.WaveDomainAt)
    (higherDomain : higher.WaveDomainAt)
    (sameMass : lower.massValue = higher.massValue)
    (samePlanck : lower.planckConstantValue = higher.planckConstantValue)
    (sameWidth : lower.barrierWidthValue = higher.barrierWidthValue)
    (sameHeight : lower.barrierHeightValue = higher.barrierHeightValue)
    (energyOrder : lower.realEnergyValue < higher.realEnergyValue)
    (lowerFactor : lower.PostEquationFourTransmissionFactorAt)
    (higherFactor : higher.PostEquationFourTransmissionFactorAt) :
    lower.transmittedSuppressionValue <
      higher.transmittedSuppressionValue := by
  have lowerMassPositive := lowerDomain.1
  have lowerPlanckPositive := lowerDomain.2.1
  have lowerWidthPositive := lowerDomain.2.2.2.2.1
  have higherGapPositive :
      0 < higher.barrierHeightValue - higher.realEnergyValue :=
    sub_pos.mpr higherDomain.2.2.2.1
  have gapOrder :
      higher.barrierHeightValue - higher.realEnergyValue <
        lower.barrierHeightValue - lower.realEnergyValue := by
    rw [← sameHeight]
    linarith
  have squareRootOrder :
      Real.sqrt
          (higher.barrierHeightValue - higher.realEnergyValue) <
        Real.sqrt
          (lower.barrierHeightValue - lower.realEnergyValue) :=
    Real.sqrt_lt_sqrt (le_of_lt higherGapPositive) gapOrder
  have commonPrefactorPositive :
      0 <
        2 * Real.pi * lower.barrierWidthValue *
            Real.sqrt (2 * lower.massValue) /
          lower.planckConstantValue := by
    positivity
  have exponentOrder :
      higher.AmplitudeBarrierExponentAt <
        lower.AmplitudeBarrierExponentAt := by
    unfold AmplitudeBarrierExponentAt
    rw [← sameMass, ← samePlanck, ← sameWidth]
    nlinarith [mul_pos commonPrefactorPositive
      (sub_pos.mpr squareRootOrder)]
  rw [lowerFactor, higherFactor]
  exact Real.exp_lt_exp.mpr (by linarith)

/--
Gamow's simple-barrier chain keeps the distinction between amplitude
attenuation and decay-rate suppression: equation (5) doubles the exponent
that governs the transmitted amplitude after equation (4b).
-/
theorem source_formula_retains_amplitude_to_rate_exponent_doubling
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    readout.FormulaDomainAt ∧
      readout.PostEquationFourTransmissionFactorAt ∧
        readout.decayRateValue =
          readout.EquationFivePrefactorAt *
            Real.exp (-(2 * readout.AmplitudeBarrierExponentAt)) := by
  rcases formulas with
    ⟨⟨waveDomain, _separation, _equationOne, _equationsTwo, _matching,
        _equationThree, transmission⟩, _decayDomain, _complexEnergy,
      equationFive, _quasistationary⟩
  constructor
  · exact ⟨waveDomain, _decayDomain⟩
  · constructor
    · exact transmission
    · rw [← readout.probability_exponent_is_twice_amplitude_exponent]
      exact equationFive

/--
Equation (5) suppresses the decay rate by the square of the selected
post-equation-(4) transmitted amplitude, not by that amplitude itself.
-/
theorem equation_five_rate_is_prefactor_times_squared_transmission
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    readout.decayRateValue =
      readout.EquationFivePrefactorAt *
        readout.transmittedSuppressionValue ^ 2 := by
  rcases formulas with
    ⟨⟨_waveDomain, _separation, _equationOne, _equationsTwo, _matching,
        _equationThree, transmission⟩, _decayDomain, _complexEnergy,
      equationFive, _quasistationary⟩
  rw [equationFive, transmission,
    readout.probability_exponent_is_twice_amplitude_exponent]
  rw [show
    -(2 * readout.AmplitudeBarrierExponentAt) =
      -readout.AmplitudeBarrierExponentAt +
        -readout.AmplitudeBarrierExponentAt by ring]
  rw [Real.exp_add]
  ring

namespace Countermodels

/--
Two individually physical forbidden barriers can reverse the expected
energy-to-transmission trend when their widths are not the same.
-/
structure EnergyWidthTransmissionReadout where
  lowerEnergyValue : Real
  higherEnergyValue : Real
  commonBarrierHeightValue : Real
  lowerBarrierWidthValue : Real
  higherBarrierWidthValue : Real
  lowerAmplitudeExponentValue : Real
  higherAmplitudeExponentValue : Real
  lowerTransmissionValue : Real
  higherTransmissionValue : Real

def OrderedSubBarrierTransmissionAt
    (readout : EnergyWidthTransmissionReadout) : Prop :=
  0 < readout.lowerEnergyValue /\
    readout.lowerEnergyValue < readout.higherEnergyValue /\
      readout.higherEnergyValue < readout.commonBarrierHeightValue /\
        0 < readout.lowerBarrierWidthValue /\
          0 < readout.higherBarrierWidthValue /\
            readout.lowerAmplitudeExponentValue =
                readout.lowerBarrierWidthValue *
                  Real.sqrt
                    (readout.commonBarrierHeightValue -
                      readout.lowerEnergyValue) /\
              readout.higherAmplitudeExponentValue =
                  readout.higherBarrierWidthValue *
                    Real.sqrt
                      (readout.commonBarrierHeightValue -
                        readout.higherEnergyValue) /\
                readout.lowerTransmissionValue =
                    Real.exp (-readout.lowerAmplitudeExponentValue) /\
                  readout.higherTransmissionValue =
                    Real.exp (-readout.higherAmplitudeExponentValue)

noncomputable def unequalWidthsReverseEnergyTransmissionOrdering :
    EnergyWidthTransmissionReadout where
  lowerEnergyValue := 1
  higherEnergyValue := 5
  commonBarrierHeightValue := 10
  lowerBarrierWidthValue := 1
  higherBarrierWidthValue := 2
  lowerAmplitudeExponentValue := Real.sqrt 9
  higherAmplitudeExponentValue := 2 * Real.sqrt 5
  lowerTransmissionValue := Real.exp (-Real.sqrt 9)
  higherTransmissionValue := Real.exp (-(2 * Real.sqrt 5))

theorem energy_order_without_a_common_width_does_not_order_transmission :
    OrderedSubBarrierTransmissionAt
        unequalWidthsReverseEnergyTransmissionOrdering /\
      Not
        (unequalWidthsReverseEnergyTransmissionOrdering.lowerTransmissionValue <
          unequalWidthsReverseEnergyTransmissionOrdering.higherTransmissionValue) := by
  constructor
  · norm_num [OrderedSubBarrierTransmissionAt,
      unequalWidthsReverseEnergyTransmissionOrdering]
    exact ⟨rfl, rfl⟩
  · intro orderedTransmission
    have exponentialOrder :
        -Real.sqrt 9 < -(2 * Real.sqrt 5) := by
      exact Real.exp_lt_exp.mp orderedTransmission
    have rootNineNonnegative : 0 ≤ Real.sqrt 9 :=
      Real.sqrt_nonneg _
    have rootFiveNonnegative : 0 ≤ Real.sqrt 5 :=
      Real.sqrt_nonneg _
    have rootNineSquare : (Real.sqrt 9) ^ 2 = (9 : Real) :=
      Real.sq_sqrt (by norm_num)
    have rootFiveSquare : (Real.sqrt 5) ^ 2 = (5 : Real) :=
      Real.sq_sqrt (by norm_num)
    have rootOrder : Real.sqrt 9 < 2 * Real.sqrt 5 := by
      nlinarith [rootNineSquare, rootFiveSquare]
    linarith

end Countermodels

/-- Gamow's printed amplitude damping determines survival through the square
of the selected real amplitude, not by identifying amplitude with probability. -/
noncomputable def selectedExponentialSurvivalReadout
    (readout : SimpleBarrierFormulaReadout) :
    ExponentialMetastableSurvivalReadout :=
  ExponentialMetastableSurvivalReadout.ofDampedAmplitude
    readout.decayRateValue readout.dampedAmplitudeFactorValueAt

/-- Original pp. 208-209: `exp(-lambda*t/2)` at amplitude level gives the
normalized `exp(-lambda*t)` survival law and age-independent conditioning. -/
theorem source_formula_realizes_memoryless_exponential_survival
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    readout.selectedExponentialSurvivalReadout.ExponentialMemorylessDecayAt :=
  ExponentialMetastableSurvivalReadout.damped_amplitude_squared_realizes_memoryless_survival
      readout.decayRateValue readout.dampedAmplitudeFactorValueAt
        formulas.2.1.2.2 formulas.2.2.1.2

/-- Survival probability carries the full decay exponent; the amplitude carries
only half of it. The statement applies on actual nonnegative elapsed times. -/
theorem source_formula_distinguishes_amplitude_damping_from_survival_probability
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (time : Real) (nonnegative : 0 ≤ time) :
    readout.dampedAmplitudeFactorValueAt time =
        Real.exp (-((readout.decayRateValue / 2) * time)) ∧
      readout.selectedExponentialSurvivalReadout.survivalProbabilityAt time =
        Real.exp (-(readout.decayRateValue * time)) :=
  ⟨formulas.2.2.1.2 time,
    (readout.source_formula_realizes_memoryless_exponential_survival
      formulas).1.2 time nonnegative⟩

/-- The shared survival law is the normalized probability in the paper's
finite nuclear interval, not a globally normalized outgoing state. -/
theorem selected_survival_is_actual_interior_probability_ratio
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (time : Real) (nonnegative : 0 ≤ time) :
    readout.selectedExponentialSurvivalReadout.survivalProbabilityAt time =
      WaveMechanics.interiorProbability readout.planckConstantValue readout.complexEnergyValue
        readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius time /
          readout.initialInteriorProbability := by
  have calculation := formulas.2.2.2.2
  have positive := readout.leading_interior_normalization_is_positive
    formulas.1.1 calculation.1 calculation.2.1 calculation.2.2.2.2.2.1
  have decay := WaveMechanics.complex_energy_gives_interior_probability_decay
    readout.planckConstantValue readout.realEnergyValue readout.decayRateValue
    readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius time
    (ne_of_gt formulas.1.1.2.1)
  rw [← formulas.2.2.1.1] at decay
  change _ = _ * readout.initialInteriorProbability at decay
  rw [(readout.source_formula_realizes_memoryless_exponential_survival
    formulas).1.2 time nonnegative, decay, mul_div_cancel_right₀ _ (ne_of_gt positive)]
  rfl

theorem source_formula_conserves_actual_interior_probability
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt) (time : Real) :
    WaveMechanics.ConservesInteriorProbabilityAt
      readout.planckConstantValue readout.massValue readout.complexEnergyValue
      readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius time := by
  rcases formulas.2.2.2.2 with ⟨_interior, _normalization, _regime, energy,
    boundary, _norm, conservation⟩
  rw [energy] at conservation ⊢
  exact WaveMechanics.complex_energy_conservation_at_zero_propagates
    readout.planckConstantValue readout.massValue readout.realEnergyValue readout.decayRateValue
    readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius time
    (ne_of_gt formulas.1.1.2.1) boundary.2.1.differentiableAt
    boundary.2.2.2.differentiableAt conservation

theorem source_formula_rejects_real_energy_with_the_same_outgoing_profile
    (readout : SimpleBarrierFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    ¬WaveMechanics.ConservesInteriorProbabilityAt
      readout.planckConstantValue readout.massValue readout.realEnergyValue
      readout.outgoingSpatialAmplitudeValueAt readout.outgoingBoundaryRadius 0 := by
  apply WaveMechanics.real_energy_and_positive_outward_flux_conflict
  simp only [WaveMechanics.outwardFlux, WaveMechanics.separated_wave_at_zero]
  rw [readout.outgoing_boundary_values_determine_actual_flux formulas.2.2.2.2.2.2.2.2.1]
  rcases formulas.1.1 with ⟨mass, h, energy, gap, width, k, kappa, angle, amplitude⟩
  have amplitudeSquare : 0 < readout.amplitudeValue ^ 2 := sq_pos_of_ne_zero amplitude
  positivity

end SimpleBarrierFormulaReadout

/--
Paper-local physical vocabulary. It stores selected physical data and
proposition-valued relations, never proofs of calculations or conclusions.
-/
structure AlphaDecayFramework (T : GamowTypes) where
  nuclearDescription : T.Description
  lowerSystem : T.System
  higherSystem : T.System
  lowerInteriorState : T.State
  higherInteriorState : T.State
  lowerExteriorChannel : T.Channel
  higherExteriorChannel : T.Channel
  lowerBarrier : T.Barrier
  higherBarrier : T.Barrier
  rectangularBarrier : T.Barrier
  nuclearPotential : T.Potential
  lowerEnergy : T.Energy
  higherEnergy : T.Energy
  lowerRadialWave : T.Wave
  higherRadialWave : T.Wave
  lowerDecayRate : T.Rate
  higherDecayRate : T.Rate
  sWaveAngularMomentum : T.AngularMomentum
  higherAngularMomentum : T.AngularMomentum
  sWavePreparationTransition : T.Transition
  geigerNuttallLaw : T.Law
  simpleBarrierRegime : T.Regime
  nuclearDecayRegime : T.Regime
  comparisonRegime : T.Regime

  /-
  Value-level symbols used in journal pp. 210-212, equations (6)-(7).
  Derivatives, integrals, and logarithms below are actual mathematical
  operations. Calculation hypotheses retain finite-moment and approximation
  obligations without asserting their analysis for an unknown potential.
  -/
  energyValueAt : T.Energy -> Real
  decayRateValueAt : T.Rate -> Real
  potentialValueAt : T.Potential -> Real -> Real
  innerTurningRadiusAt : T.Barrier -> T.Energy -> Real
  outerTurningRadiusAt : T.Barrier -> T.Energy -> Real
  radialAmplitudeValueAt : T.Wave -> Real -> Complex
  radialSpectralEnergyValueAt : T.Wave -> Complex
  waveAngularMomentumAt : T.Wave -> T.AngularMomentum
  angularMomentumValueAt : T.AngularMomentum -> Nat
  alphaMassValue : Real
  planckConstantValue : Real
  decayPrefactorValueAt : T.System -> T.Energy -> Real
  coulombScaleValueAt : T.System -> Real
  logarithmBaseValue : Real
  referenceEnergyValue : Real
  referenceInnerTurningRadiusValue : Real
  referenceOuterTurningRadiusValue : Real
  energyIncrementValue : Real
  coulombCutoffRadiusValue : Real
  coulombRelativeErrorFactorValue : Real
  comparisonRelativeScaleValue : Real
  modelLogErrorAllowanceValue : Real
  linearizationLogErrorAllowanceValue : Real

  /-
  Journal pp. 206-209 selected equations (1)-(3), the post-equation-(4)
  factor, complex-energy relation, and equation (5) remain paper-local data.
  The representation relation binds this readout to the selected simple
  barrier, energy, wave, and regime without exporting its coordinates or
  formulas through the shared finite-barrier framework.
  -/
  simpleBarrierFormulaReadout : SimpleBarrierFormulaReadout
  higherSimpleBarrierFormulaReadout : SimpleBarrierFormulaReadout
  simpleBarrierFormulaRepresentsAt :
    SimpleBarrierFormulaReadout ->
      T.Barrier -> T.Energy -> T.Wave -> T.Regime -> Prop

  descriptionValidAt : T.Description → T.Regime → Prop
  shortRangeAttractionDominatesInteriorAt :
    T.Potential → T.System → T.Regime → Prop
  coulombRepulsionGovernsExteriorAt :
    T.Potential → T.System → T.Regime → Prop
  alphaParticleInteriorStateAt :
    T.System → T.State → T.Regime → Prop
  outgoingAlphaChannelAt :
    T.System → T.Channel → T.Regime → Prop
  nuclearBarrierFiniteAt :
    T.Barrier → T.State → T.Channel → T.System → T.Regime → Prop
  emittedEnergyBelowBarrierAt :
    T.Energy → T.Barrier → T.System → T.Regime → Prop
  classicalForbiddenIntervalAt :
    T.System → T.State → T.Channel → T.Barrier → T.Energy →
      T.Regime → Prop
  neutralAlphaEscapeMechanismRejectedAt :
    T.System → T.Regime → Prop

  rectangularBarrierApproximationAt : T.Barrier → T.Regime → Prop
  schrodingerEquationSolvedForBarrierAt :
    T.Barrier → T.Energy → T.Regime → Prop
  allowedRegionWavesOscillatoryAt :
    T.Wave → T.Barrier → T.Energy → T.Regime → Prop
  forbiddenRegionWaveExponentialAt :
    T.Wave → T.Barrier → T.Energy → T.Regime → Prop
  waveAndDerivativeMatchedAt :
    T.Wave → T.Barrier → T.Regime → Prop
  partialReflectionAndTransmissionCalculatedAt :
    T.Wave → T.Barrier → T.Energy → T.Regime → Prop

  outgoingWaveBoundaryConditionAt :
    T.System → T.Channel → T.Regime → Prop
  realEnergyOutgoingMatchingConflictsWithConservationAt :
    T.System → T.Regime → Prop
  complexEnergyIntroducedAt : T.System → T.Regime → Prop
  quasistationaryAmplitudeDampedAt :
    T.System → T.Wave → T.Regime → Prop
  probabilityCurrentConservationAppliedAt :
    T.System → T.Wave → T.Regime → Prop
  decayConstantCalculatedAt :
    T.Rate → T.System → T.Wave → T.Regime → Prop
  spontaneousAlphaEmissionAt :
    T.System → T.Rate → T.Regime → Prop

  exactNuclearPotentialUnknownAt : T.System → T.Regime → Prop
  higherAngularMomentumHasSmallerDampingAt :
    T.AngularMomentum → T.System → T.Regime → Prop
  directAlphaEscapeAt :
    T.AngularMomentum → T.System → T.Regime → Prop
  higherAngularMomentumRequiresPriorTransitionToSWaveAt :
    T.AngularMomentum → T.Transition → T.AngularMomentum →
      T.System → T.Regime → Prop
  sWaveSelectedForAlphaEmissionAt :
    T.AngularMomentum → T.System → T.Regime → Prop
  gammaRadiationAccompaniesAlphaEmissionAt :
    T.System → T.Regime → Prop
  preparationTransitionMayCauseGammaRadiationAt :
    T.Transition → T.System → T.Regime → Prop
  preparationTransitionGammaMechanismEstablishedAt :
    T.Transition → T.System → Prop
  barrierIntegralApproximationAppliedAt :
    T.Wave → T.Barrier → T.Energy → T.Regime → Prop
  decayPrefactorEnergyDependenceNeglectedAt :
    T.System -> T.Energy -> T.Regime -> Prop
  radialWaveAttenuatedAt :
    T.Wave → T.System → T.State → T.Channel → T.Barrier → T.Energy →
      T.Regime → Prop
  radialInteriorExteriorCouplingNonzeroAt :
    T.Wave → T.System → T.State → T.Channel → T.Barrier → T.Energy →
      T.Regime → Prop
  positiveEscapeProbabilityAt :
    T.Wave → T.System → T.State → T.Channel → T.Barrier → T.Energy →
      T.Regime → Prop
  radialDecayRateObtainedFromBarrierAt :
    T.Rate → T.Wave → T.System → T.State → T.Channel → T.Barrier →
      T.Energy → T.Regime → Prop

  nuclearPotentialProfilesComparableAt :
    T.System → T.Barrier → T.System → T.Barrier → T.Regime → Prop
  greaterBarrierPenetrationAt :
    T.Wave → T.System → T.Barrier → T.Energy →
      T.Wave → T.System → T.Barrier → T.Energy → T.Regime → Prop
  qualitativeGeigerNuttallTrendAt :
    T.System → T.Energy → T.Rate → T.System → T.Energy → T.Rate →
      T.Regime → Prop
  approximateLogLinearLawDerivedAt :
    T.Law → T.Energy → T.Rate → T.Regime → Prop
  theoreticalSlopeOrderAgreesWithDataAt : T.Law → T.Regime → Prop
  slightNonlinearityPredictedAt : T.Law → T.Regime → Prop
  nonlinearityConsistentWithDataAt : T.Law → T.Regime → Prop
  barrierMechanismSupportedByComparisonAt :
    T.Potential → T.Law → T.Regime → Prop

  theoryUsesSelectedDecayComparisonAt :
    GamowTheory →
      T.System → T.State → T.Channel → T.Barrier → T.Energy → T.Wave →
        T.Rate → T.System → T.State → T.Channel → T.Barrier → T.Energy →
          T.Wave → T.Rate → T.Regime → Prop
  selectedDecayComparisonRepresentsWorldAt :
    T.System → T.State → T.Channel → T.Barrier → T.Energy → T.Wave →
      T.Rate → T.System → T.State → T.Channel → T.Barrier → T.Energy →
        T.Wave → T.Rate → T.Regime → GamowWorld → Prop
  theoryAcceptsSharedClaimAt :
    GamowTheory →
      T.System → T.State → T.Channel → T.Barrier → T.Energy → T.Wave →
        T.Rate → T.System → T.State → T.Channel → T.Barrier → T.Energy →
          T.Wave → T.Rate → T.Regime →
            FiniteBarrierMetastableDecayClaim → Prop
  worldRealizesSharedClaimAt :
    GamowWorld →
      T.System → T.State → T.Channel → T.Barrier → T.Energy → T.Wave →
        T.Rate → T.System → T.State → T.Channel → T.Barrier → T.Energy →
          T.Wave → T.Rate → T.Regime →
            FiniteBarrierMetastableDecayClaim → Prop

namespace AlphaDecayFramework

variable {T : GamowTypes}

noncomputable def barrierIntegralValueAt
    (_framework : AlphaDecayFramework T) (integrand : Real -> Real)
    (inner outer : Real) : Real :=
  ∫ radius in inner..outer, integrand radius

noncomputable def logarithmValueAt
    (framework : AlphaDecayFramework T) (value : Real) : Real :=
  Real.log value / Real.log framework.logarithmBaseValue

noncomputable def referenceCoulombLogRateAt
    (framework : AlphaDecayFramework T) (energy : Real) : Real :=
  BarrierMechanics.coulombLogRate framework.alphaMassValue framework.planckConstantValue
    (framework.decayPrefactorValueAt framework.lowerSystem framework.lowerEnergy)
    (framework.coulombScaleValueAt framework.lowerSystem) framework.logarithmBaseValue energy

noncomputable def logRateInterceptValue
    (framework : AlphaDecayFramework T) : Real :=
  framework.referenceCoulombLogRateAt framework.referenceEnergyValue

noncomputable def theoreticalLogSlopeValue
    (framework : AlphaDecayFramework T) : Real :=
  deriv framework.referenceCoulombLogRateAt framework.referenceEnergyValue

def zeroAngularMomentumAt
    (framework : AlphaDecayFramework T) (angular : T.AngularMomentum)
    (_regime : T.Regime) : Prop :=
  framework.angularMomentumValueAt angular = 0

def nonzeroAngularMomentumAt
    (framework : AlphaDecayFramework T) (angular : T.AngularMomentum)
    (_regime : T.Regime) : Prop :=
  0 < framework.angularMomentumValueAt angular

noncomputable def effectiveRadialPotentialAt
    (framework : AlphaDecayFramework T) (potential : T.Potential)
    (angular : T.AngularMomentum) (radius : Real) : Real :=
  framework.potentialValueAt potential radius +
    framework.planckConstantValue ^ 2 / (8 * Real.pi ^ 2 * framework.alphaMassValue) *
      ((framework.angularMomentumValueAt angular : Real) *
        ((framework.angularMomentumValueAt angular : Real) + 1)) / radius ^ 2

/-- The displayed radial equation on pp. 209-210, on r > 0, for one actual
complex amplitude and one selected spectral energy. -/
def radialSchrodingerEquationUsedAt
    (framework : AlphaDecayFramework T) (wave : T.Wave) (potential : T.Potential)
    (_system : T.System) (_regime : T.Regime) : Prop :=
  ∀ radius, 0 < radius ->
    DifferentiableAt Real (framework.radialAmplitudeValueAt wave) radius ∧
    DifferentiableAt Real (deriv (framework.radialAmplitudeValueAt wave)) radius ∧
    deriv (deriv (framework.radialAmplitudeValueAt wave)) radius +
      ((2 / radius : Real) : Complex) * deriv (framework.radialAmplitudeValueAt wave) radius +
      ((8 * Real.pi ^ 2 * framework.alphaMassValue / framework.planckConstantValue ^ 2 : Real) : Complex) *
        (framework.radialSpectralEnergyValueAt wave -
          (framework.effectiveRadialPotentialAt potential (framework.waveAngularMomentumAt wave) radius : Complex)) *
        framework.radialAmplitudeValueAt wave radius = 0

def nonzeroAngularMomentumActsAsRaisedPotentialAt
    (framework : AlphaDecayFramework T) (angular : T.AngularMomentum)
    (_system : T.System) (_regime : T.Regime) : Prop :=
  ∀ radius, 0 < radius ->
    framework.potentialValueAt framework.nuclearPotential radius <
      framework.effectiveRadialPotentialAt framework.nuclearPotential angular radius

theorem positive_angular_momentum_raises_the_actual_radial_potential
    (framework : AlphaDecayFramework T) (angular : T.AngularMomentum)
    (system : T.System) (regime : T.Regime)
    (massPositive : 0 < framework.alphaMassValue)
    (hPositive : 0 < framework.planckConstantValue)
    (nonzero : framework.nonzeroAngularMomentumAt angular regime) :
    framework.nonzeroAngularMomentumActsAsRaisedPotentialAt angular system regime := by
  have angularPositive : 0 < (framework.angularMomentumValueAt angular : Real) := by
    exact_mod_cast nonzero
  intro radius radiusPositive
  unfold effectiveRadialPotentialAt
  have centrifugalPositive : 0 <
      framework.planckConstantValue ^ 2 / (8 * Real.pi ^ 2 * framework.alphaMassValue) *
        ((framework.angularMomentumValueAt angular : Real) *
          ((framework.angularMomentumValueAt angular : Real) + 1)) / radius ^ 2 := by positivity
  linarith

/-- Positivity is a property of the actual selected decay constant. -/
def positiveDecayConstantAt
    (framework : AlphaDecayFramework T) (rate : T.Rate)
    (_system : T.System) (_regime : T.Regime) : Prop :=
  0 < framework.decayRateValueAt rate

/-- Gamow's comparison orders the actual selected alpha-particle energies. -/
def higherAlphaEnergyThan
    (framework : AlphaDecayFramework T)
    (higher lower : T.Energy) : Prop :=
  framework.energyValueAt lower < framework.energyValueAt higher

/-- Faster decay means a strictly larger physical decay constant. -/
def fasterDecayRateThanAt
    (framework : AlphaDecayFramework T)
    (higher lower : T.Rate) (_regime : T.Regime) : Prop :=
  framework.decayRateValueAt lower < framework.decayRateValueAt higher

def lowerSelection (framework : AlphaDecayFramework T) :
    BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime :=
  ⟨framework.lowerSystem, framework.lowerInteriorState,
    framework.lowerExteriorChannel, framework.lowerBarrier,
    framework.lowerEnergy, framework.lowerRadialWave,
    framework.lowerDecayRate,
    framework.comparisonRegime⟩

def higherSelection (framework : AlphaDecayFramework T) :
    BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime :=
  ⟨framework.higherSystem, framework.higherInteriorState,
    framework.higherExteriorChannel, framework.higherBarrier,
    framework.higherEnergy, framework.higherRadialWave,
    framework.higherDecayRate,
    framework.comparisonRegime⟩

def PotentialBarrierSetupAt
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime) :
    Prop :=
  framework.descriptionValidAt
      framework.nuclearDescription selection.regime ∧
    framework.shortRangeAttractionDominatesInteriorAt
        framework.nuclearPotential selection.system selection.regime ∧
      framework.coulombRepulsionGovernsExteriorAt
          framework.nuclearPotential selection.system selection.regime ∧
        framework.alphaParticleInteriorStateAt
            selection.system selection.interiorState selection.regime ∧
          framework.outgoingAlphaChannelAt
              selection.system selection.exteriorChannel selection.regime ∧
            framework.nuclearBarrierFiniteAt
                selection.barrier selection.interiorState
                  selection.exteriorChannel selection.system
                    selection.regime ∧
              framework.emittedEnergyBelowBarrierAt
                  selection.energy selection.barrier selection.system
                    selection.regime ∧
                framework.classicalForbiddenIntervalAt
                  selection.system selection.interiorState
                    selection.exteriorChannel selection.barrier
                      selection.energy selection.regime

def ClassicalObstructionAndRejectedAlternative
    (framework : AlphaDecayFramework T) : Prop :=
  framework.PotentialBarrierSetupAt framework.lowerSelection ∧
    framework.neutralAlphaEscapeMechanismRejectedAt
      framework.lowerSystem framework.nuclearDecayRegime

def SimpleBarrierFormulaBindingAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.simpleBarrierFormulaRepresentsAt
      framework.simpleBarrierFormulaReadout framework.rectangularBarrier
        framework.lowerEnergy framework.lowerRadialWave
          framework.simpleBarrierRegime ∧
    framework.simpleBarrierFormulaReadout.realEnergyValue =
      framework.energyValueAt framework.lowerEnergy ∧
      framework.simpleBarrierFormulaReadout.massValue =
        framework.alphaMassValue ∧
        framework.simpleBarrierFormulaReadout.planckConstantValue =
          framework.planckConstantValue

def SimpleBarrierWaveFormulaAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.SimpleBarrierFormulaBindingAt ∧
    framework.simpleBarrierFormulaReadout.WaveFormulaAt

/--
The comparison selects a second energy on the same actual rectangular
barrier. Its physical representation, equal mass and Planck scale, equal
width and height, strict energy order, forbidden domains, and printed
transmission factor remain explicit.
-/
def SimpleBarrierTransmissionComparisonInputsAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.simpleBarrierFormulaRepresentsAt
      framework.higherSimpleBarrierFormulaReadout
        framework.rectangularBarrier framework.higherEnergy
          framework.higherRadialWave framework.simpleBarrierRegime /\
    framework.higherSimpleBarrierFormulaReadout.realEnergyValue =
        framework.energyValueAt framework.higherEnergy /\
      framework.higherSimpleBarrierFormulaReadout.massValue =
          framework.alphaMassValue /\
        framework.higherSimpleBarrierFormulaReadout.planckConstantValue =
            framework.planckConstantValue /\
          framework.higherSimpleBarrierFormulaReadout.barrierWidthValue =
              framework.simpleBarrierFormulaReadout.barrierWidthValue /\
            framework.higherSimpleBarrierFormulaReadout.barrierHeightValue =
                framework.simpleBarrierFormulaReadout.barrierHeightValue /\
              framework.simpleBarrierFormulaReadout.realEnergyValue <
                  framework.higherSimpleBarrierFormulaReadout.realEnergyValue /\
                framework.higherSimpleBarrierFormulaReadout.WaveDomainAt /\
                  framework.higherSimpleBarrierFormulaReadout.PostEquationFourTransmissionFactorAt

/-- The two leading exponential factors are strictly ordered at fixed
barrier data. Separately, the actual equation-(4a) wave has nonzero density
and outward left current. The factors are not exact transmission coefficients. -/
def DerivedRectangularTransmissionAt
    (framework : AlphaDecayFramework T) : Prop :=
  0 < framework.simpleBarrierFormulaReadout.transmittedSuppressionValue /\
    framework.simpleBarrierFormulaReadout.transmittedSuppressionValue < 1 /\
      0 <
          framework.higherSimpleBarrierFormulaReadout.transmittedSuppressionValue /\
        framework.higherSimpleBarrierFormulaReadout.transmittedSuppressionValue <
            1 /\
          framework.simpleBarrierFormulaReadout.transmittedSuppressionValue <
            framework.higherSimpleBarrierFormulaReadout.transmittedSuppressionValue ∧
          0 < WaveMechanics.density
            framework.simpleBarrierFormulaReadout.travellingLeftAmplitudeAt 0 ∧
          WaveMechanics.current framework.planckConstantValue framework.alphaMassValue
            framework.simpleBarrierFormulaReadout.travellingLeftAmplitudeAt 0 < 0

theorem selected_wave_formulas_derive_ordered_finite_barrier_transmission
    (framework : AlphaDecayFramework T)
    (wave : framework.SimpleBarrierWaveFormulaAt)
    (comparison : framework.SimpleBarrierTransmissionComparisonInputsAt) :
    framework.DerivedRectangularTransmissionAt := by
  rcases wave with ⟨binding, lowerWave⟩
  rcases comparison with
    ⟨_higherRepresentation, _higherEnergy, higherMass, higherPlanck,
      higherWidth, higherHeight, energyOrder, higherDomain, higherFactor⟩
  have lowerDomain := lowerWave.1
  have lowerFactor := lowerWave.2.2.2.2.2.2
  have lowerBounds :=
    framework.simpleBarrierFormulaReadout
      |>.transmission_factor_is_strictly_between_zero_and_one
        lowerDomain lowerFactor
  have higherBounds :=
    framework.higherSimpleBarrierFormulaReadout
      |>.transmission_factor_is_strictly_between_zero_and_one
        higherDomain higherFactor
  have sameMass :
      framework.simpleBarrierFormulaReadout.massValue =
        framework.higherSimpleBarrierFormulaReadout.massValue :=
    binding.2.2.1.trans higherMass.symm
  have samePlanck :
      framework.simpleBarrierFormulaReadout.planckConstantValue =
        framework.higherSimpleBarrierFormulaReadout.planckConstantValue :=
    binding.2.2.2.trans higherPlanck.symm
  have transmissionOrder :=
    framework.simpleBarrierFormulaReadout
      |>.lower_energy_has_stronger_transmission_suppression
        framework.higherSimpleBarrierFormulaReadout
          lowerDomain higherDomain sameMass samePlanck
            higherWidth.symm higherHeight.symm energyOrder
              lowerFactor higherFactor
  have travelling := framework.simpleBarrierFormulaReadout
    |>.travelling_left_wave_has_nonzero_outgoing_current lowerDomain 0
  rw [binding.2.2.1, binding.2.2.2] at travelling
  exact
    ⟨lowerBounds.1, lowerBounds.2, higherBounds.1, higherBounds.2,
      transmissionOrder, travelling⟩

def SimpleBarrierDecayFormulaAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.SimpleBarrierFormulaBindingAt ∧
    framework.simpleBarrierFormulaReadout.decayRateValue =
      framework.decayRateValueAt framework.lowerDecayRate ∧
      framework.simpleBarrierFormulaReadout.SourceFormulaAt

def SimpleBarrierDecayInputsAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.simpleBarrierFormulaReadout.decayRateValue =
      framework.decayRateValueAt framework.lowerDecayRate ∧
    framework.simpleBarrierFormulaReadout.QuasistationaryCalculationAt

def RectangularBarrierCalculation
    (framework : AlphaDecayFramework T) : Prop :=
  framework.ClassicalObstructionAndRejectedAlternative →
    framework.rectangularBarrierApproximationAt
        framework.rectangularBarrier framework.simpleBarrierRegime ∧
      framework.schrodingerEquationSolvedForBarrierAt
          framework.rectangularBarrier framework.lowerEnergy
            framework.simpleBarrierRegime ∧
        framework.allowedRegionWavesOscillatoryAt
            framework.lowerRadialWave framework.rectangularBarrier
              framework.lowerEnergy framework.simpleBarrierRegime ∧
          framework.forbiddenRegionWaveExponentialAt
              framework.lowerRadialWave framework.rectangularBarrier
                framework.lowerEnergy framework.simpleBarrierRegime ∧
            framework.waveAndDerivativeMatchedAt
                framework.lowerRadialWave framework.rectangularBarrier
                  framework.simpleBarrierRegime ∧
              framework.partialReflectionAndTransmissionCalculatedAt
                  framework.lowerRadialWave framework.rectangularBarrier
                    framework.lowerEnergy framework.simpleBarrierRegime ∧
                framework.SimpleBarrierWaveFormulaAt /\
                  framework.SimpleBarrierTransmissionComparisonInputsAt

def EstablishedRectangularBarrierPenetration
    (framework : AlphaDecayFramework T) : Prop :=
  framework.ClassicalObstructionAndRejectedAlternative ∧
    framework.rectangularBarrierApproximationAt
        framework.rectangularBarrier framework.simpleBarrierRegime ∧
      framework.schrodingerEquationSolvedForBarrierAt
          framework.rectangularBarrier framework.lowerEnergy
            framework.simpleBarrierRegime ∧
        framework.allowedRegionWavesOscillatoryAt
            framework.lowerRadialWave framework.rectangularBarrier
              framework.lowerEnergy framework.simpleBarrierRegime ∧
          framework.forbiddenRegionWaveExponentialAt
              framework.lowerRadialWave framework.rectangularBarrier
                framework.lowerEnergy framework.simpleBarrierRegime ∧
            framework.waveAndDerivativeMatchedAt
                framework.lowerRadialWave framework.rectangularBarrier
                  framework.simpleBarrierRegime ∧
              framework.partialReflectionAndTransmissionCalculatedAt
                  framework.lowerRadialWave framework.rectangularBarrier
                    framework.lowerEnergy framework.simpleBarrierRegime ∧
                framework.SimpleBarrierWaveFormulaAt /\
                  framework.SimpleBarrierTransmissionComparisonInputsAt /\
                    framework.DerivedRectangularTransmissionAt

theorem finite_barrier_wave_matching_establishes_nonzero_attenuated_penetration
    (framework : AlphaDecayFramework T)
    (setup : framework.ClassicalObstructionAndRejectedAlternative)
    (calculation : framework.RectangularBarrierCalculation) :
    framework.EstablishedRectangularBarrierPenetration := by
  rcases calculation setup with
    ⟨rectangle, equation, allowed, forbidden, matching, reflection,
      formulas, comparison⟩
  exact
    ⟨setup, rectangle, equation, allowed, forbidden, matching, reflection,
      formulas, comparison,
      framework.selected_wave_formulas_derive_ordered_finite_barrier_transmission
        formulas comparison⟩

theorem rectangular_penetration_retains_simple_barrier_wave_formulas
    (framework : AlphaDecayFramework T)
    (penetration : framework.EstablishedRectangularBarrierPenetration) :
    framework.SimpleBarrierWaveFormulaAt := by
  rcases penetration with
    ⟨_setup, _rectangle, _equation, _allowed, _forbidden, _matching,
      _reflection, formulas, _comparison, _transmission⟩
  exact formulas

/--
The paper's nonzero, attenuated, energy-ordered transmission conclusion is
rederived from the selected source formulas rather than being imported as a
named transmission predicate.
-/
theorem rectangular_penetration_derives_ordered_finite_barrier_transmission
    (framework : AlphaDecayFramework T)
    (penetration : framework.EstablishedRectangularBarrierPenetration) :
    framework.DerivedRectangularTransmissionAt := by
  rcases penetration with
    ⟨_setup, _rectangle, _equation, _allowed, _forbidden, _matching,
      _reflection, formulas, comparison, _transmission⟩
  exact
    framework.selected_wave_formulas_derive_ordered_finite_barrier_transmission
      formulas comparison

def DampedOutgoingDecayCalculation
    (framework : AlphaDecayFramework T) : Prop :=
  framework.EstablishedRectangularBarrierPenetration →
    framework.outgoingWaveBoundaryConditionAt
        framework.lowerSystem framework.lowerExteriorChannel
          framework.nuclearDecayRegime ∧
      framework.realEnergyOutgoingMatchingConflictsWithConservationAt
          framework.lowerSystem framework.nuclearDecayRegime ∧
        framework.complexEnergyIntroducedAt
            framework.lowerSystem framework.nuclearDecayRegime ∧
          framework.quasistationaryAmplitudeDampedAt
              framework.lowerSystem framework.lowerRadialWave
                framework.nuclearDecayRegime ∧
            framework.probabilityCurrentConservationAppliedAt
                framework.lowerSystem framework.lowerRadialWave
                  framework.nuclearDecayRegime ∧
              framework.decayConstantCalculatedAt
                  framework.lowerDecayRate framework.lowerSystem
                    framework.lowerRadialWave
                      framework.nuclearDecayRegime ∧
                  framework.spontaneousAlphaEmissionAt
                    framework.lowerSystem framework.lowerDecayRate
                      framework.nuclearDecayRegime ∧
                    framework.SimpleBarrierDecayInputsAt

def EstablishedDampedOutgoingDecay
    (framework : AlphaDecayFramework T) : Prop :=
  framework.EstablishedRectangularBarrierPenetration ∧
    framework.outgoingWaveBoundaryConditionAt
        framework.lowerSystem framework.lowerExteriorChannel
          framework.nuclearDecayRegime ∧
      framework.realEnergyOutgoingMatchingConflictsWithConservationAt
          framework.lowerSystem framework.nuclearDecayRegime ∧
        framework.complexEnergyIntroducedAt
            framework.lowerSystem framework.nuclearDecayRegime ∧
          framework.quasistationaryAmplitudeDampedAt
              framework.lowerSystem framework.lowerRadialWave
                framework.nuclearDecayRegime ∧
            framework.probabilityCurrentConservationAppliedAt
                framework.lowerSystem framework.lowerRadialWave
                  framework.nuclearDecayRegime ∧
              framework.decayConstantCalculatedAt
                  framework.lowerDecayRate framework.lowerSystem
                    framework.lowerRadialWave
                      framework.nuclearDecayRegime ∧
                framework.positiveDecayConstantAt
                    framework.lowerDecayRate framework.lowerSystem
                      framework.nuclearDecayRegime ∧
                  framework.spontaneousAlphaEmissionAt
                    framework.lowerSystem framework.lowerDecayRate
                      framework.nuclearDecayRegime ∧
                    framework.SimpleBarrierDecayFormulaAt

theorem outgoing_flux_and_damping_establish_a_positive_decay_constant
    (framework : AlphaDecayFramework T)
    (penetration : framework.EstablishedRectangularBarrierPenetration)
    (calculation : framework.DampedOutgoingDecayCalculation) :
    framework.EstablishedDampedOutgoingDecay := by
  rcases calculation penetration with
    ⟨outgoing, conflict, energy, damping, current, calculated, spontaneous, rate, inputs⟩
  have wave := framework.rectangular_penetration_retains_simple_barrier_wave_formulas penetration
  have formulas := framework.simpleBarrierFormulaReadout
    |>.wave_and_quasistationary_inputs_derive_source_formula wave.2 inputs
  have positive : framework.positiveDecayConstantAt framework.lowerDecayRate
      framework.lowerSystem framework.nuclearDecayRegime := by
    change 0 < framework.decayRateValueAt framework.lowerDecayRate
    rw [← rate]
    exact formulas.2.1.2.2
  exact ⟨penetration, outgoing, conflict, energy, damping, current, calculated,
    positive, spontaneous, wave.1, rate, formulas⟩

theorem damped_decay_retains_simple_barrier_source_formulas
    (framework : AlphaDecayFramework T)
    (damped : framework.EstablishedDampedOutgoingDecay) :
    framework.SimpleBarrierDecayFormulaAt := by
  rcases damped with
    ⟨_penetration, _outgoing, _conflict, _complexEnergy, _damping,
      _current, _calculated, _positive, _spontaneous, formulas⟩
  exact formulas

/-- The checked damped-outgoing result, rather than a bare positive rate,
supplies Gamow's full source-grounded radioactive survival law. -/
theorem damped_outgoing_decay_realizes_memoryless_exponential_survival
    (framework : AlphaDecayFramework T)
    (damped : framework.EstablishedDampedOutgoingDecay) :
    framework.simpleBarrierFormulaReadout.selectedExponentialSurvivalReadout
      |>.ExponentialMemorylessDecayAt :=
  SimpleBarrierFormulaReadout.source_formula_realizes_memoryless_exponential_survival
    framework.simpleBarrierFormulaReadout
      (framework.damped_decay_retains_simple_barrier_source_formulas
        damped).2.2

/-- A law of recorded lifetimes, not a normalization of the spatial resonance. -/
noncomputable def selectedDecayTimeRecordLaw
    (framework : AlphaDecayFramework T) : DecayTimeRecordLaw Real :=
  DecayTimeRecordLaw.exponential (framework.decayRateValueAt framework.lowerDecayRate)

/-- Original pp. 208-209 give the interior probability and rate. The resulting
exponential curve admits this statistical realization by actual lifetime
events; identifying a particular experiment with those records is separate. -/
theorem damped_result_exhibits_actual_decay_time_records
    (framework : AlphaDecayFramework T)
    (damped : framework.EstablishedDampedOutgoingDecay)
    (age elapsed : Real) (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    framework.selectedDecayTimeRecordLaw.NonvacuousExponentialDecayTimeAt
        (framework.decayRateValueAt framework.lowerDecayRate) age elapsed ∧
      framework.selectedDecayTimeRecordLaw.RepresentsSurvivalAt
        (fun time => WaveMechanics.interiorProbability
          framework.simpleBarrierFormulaReadout.planckConstantValue
          framework.simpleBarrierFormulaReadout.complexEnergyValue
          framework.simpleBarrierFormulaReadout.outgoingSpatialAmplitudeValueAt
          framework.simpleBarrierFormulaReadout.outgoingBoundaryRadius time /
            framework.simpleBarrierFormulaReadout.initialInteriorProbability) := by
  have source := framework.damped_decay_retains_simple_barrier_source_formulas damped
  have positive : 0 < framework.decayRateValueAt framework.lowerDecayRate := by
    rw [← source.2.1]
    exact source.2.2.2.1.2.2
  refine ⟨DecayTimeRecordLaw.exponential_record_law_exhibits_nonvacuous_decay
    _ age elapsed positive nonnegativeAge positiveElapsed, ?_⟩
  intro time nonnegativeTime
  calc
    _ = Real.exp (-(framework.decayRateValueAt framework.lowerDecayRate * time)) :=
      DecayTimeRecordLaw.exponential_survival_probability _ time positive nonnegativeTime
    _ = framework.simpleBarrierFormulaReadout.selectedExponentialSurvivalReadout.survivalProbabilityAt time := by
      rw [← source.2.1]
      exact ((framework.damped_outgoing_decay_realizes_memoryless_exponential_survival damped).1.2
        time nonnegativeTime).symm
    _ = _ := framework.simpleBarrierFormulaReadout.selected_survival_is_actual_interior_probability_ratio
      source.2.2 time nonnegativeTime

/-- One-time interior probabilities acquire actual residual-lifetime
conditioning only after a law of decay records represents those probabilities.
This does not derive a first-exit measurement rule from the wave alone. -/
theorem interior_probability_representation_derives_actual_record_conditioning
    {Record : Type*} [MeasurableSpace Record]
    (framework : AlphaDecayFramework T) (records : DecayTimeRecordLaw Record)
    (damped : framework.EstablishedDampedOutgoingDecay)
    (normalized : records.NormalizedPositiveTimeLawAt)
    (represents : records.RepresentsSurvivalAt
      (fun time => WaveMechanics.interiorProbability
        framework.simpleBarrierFormulaReadout.planckConstantValue
        framework.simpleBarrierFormulaReadout.complexEnergyValue
        framework.simpleBarrierFormulaReadout.outgoingSpatialAmplitudeValueAt
        framework.simpleBarrierFormulaReadout.outgoingBoundaryRadius time /
          framework.simpleBarrierFormulaReadout.initialInteriorProbability)) :
    (records.toSurvivalReadout (framework.decayRateValueAt framework.lowerDecayRate)).ExponentialMemorylessDecayAt := by
  have source := framework.damped_decay_retains_simple_barrier_source_formulas damped
  have survival := framework.damped_outgoing_decay_realizes_memoryless_exponential_survival damped
  have representsReadout : records.RepresentsSurvivalAt
      framework.simpleBarrierFormulaReadout.selectedExponentialSurvivalReadout.survivalProbabilityAt := by
    intro time nonnegative
    exact (represents time nonnegative).trans
      (framework.simpleBarrierFormulaReadout.selected_survival_is_actual_interior_probability_ratio
        source.2.2 time nonnegative).symm
  rw [← source.2.1]
  exact records.represented_exponential_survival_gives_actual_conditioning
    framework.simpleBarrierFormulaReadout.selectedExponentialSurvivalReadout normalized representsReadout survival.1

/--
Gamow's p. 210 angular-momentum branch keeps the emitted s-wave distinct
from a higher-angular-momentum state. The centrifugal potential is actual;
the prior-transition restriction is a separate adopted source selection,
not a deduction of zero escape from a smaller positive damping rate. The
gamma observation and its proposed explanation remain separate inputs.
-/
def AngularMomentumPreparationResultAt
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime) : Prop :=
  framework.zeroAngularMomentumAt
      framework.sWaveAngularMomentum selection.regime ∧
    framework.nonzeroAngularMomentumAt
      framework.higherAngularMomentum selection.regime ∧
    framework.higherAngularMomentum ≠ framework.sWaveAngularMomentum ∧
    framework.nonzeroAngularMomentumActsAsRaisedPotentialAt
      framework.higherAngularMomentum selection.system selection.regime ∧
    framework.higherAngularMomentumHasSmallerDampingAt
      framework.higherAngularMomentum selection.system selection.regime ∧
    ¬framework.directAlphaEscapeAt
      framework.higherAngularMomentum selection.system selection.regime ∧
    framework.higherAngularMomentumRequiresPriorTransitionToSWaveAt
      framework.higherAngularMomentum framework.sWavePreparationTransition
        framework.sWaveAngularMomentum selection.system selection.regime ∧
    framework.sWaveSelectedForAlphaEmissionAt
      framework.sWaveAngularMomentum selection.system selection.regime

/--
Gamow's p. 210 gamma sentence is an independent scope statement: gamma
radiation accompanies alpha emission, and the prior transition may cause it,
but that causal mechanism is not established.
-/
def GammaAssociationScopeAt
    (framework : AlphaDecayFramework T)
    (system : T.System)
    (regime : T.Regime) : Prop :=
  framework.gammaRadiationAccompaniesAlphaEmissionAt system regime ∧
    framework.preparationTransitionMayCauseGammaRadiationAt
      framework.sWavePreparationTransition system regime ∧
    ¬framework.preparationTransitionGammaMechanismEstablishedAt
      framework.sWavePreparationTransition system

def RadialWaveBindingAt
    (framework : AlphaDecayFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime) : Prop :=
  framework.radialSpectralEnergyValueAt selection.waveConfiguration =
      (framework.energyValueAt selection.energy : Complex) +
        Complex.I * (framework.planckConstantValue *
          framework.decayRateValueAt selection.decayRate / (4 * Real.pi) : Real) ∧
    framework.waveAngularMomentumAt selection.waveConfiguration = framework.sWaveAngularMomentum ∧
    ∃ radius, 0 < radius ∧ framework.radialAmplitudeValueAt selection.waveConfiguration radius ≠ 0

/--
Journal p. 210, equation (6): after replacing the unknown exact radial
solution by the barrier integral, the selected decay constant is the
model-dependent prefactor times the displayed exponentially suppressed
integral. The integral, selected wave, and turning radii have actual values.
The literal 2 pi coefficient is retained here, not silently replaced by
the 4 pi coefficient in the separate p. 211 comparison calculation.
-/
def EquationSixRadialDecayFormulaAt
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime) : Prop :=
  let energy := framework.energyValueAt selection.energy
  let rate := framework.decayRateValueAt selection.decayRate
  let mass := framework.alphaMassValue
  let h := framework.planckConstantValue
  let inner := framework.innerTurningRadiusAt selection.barrier selection.energy
  let outer := framework.outerTurningRadiusAt selection.barrier selection.energy
  let prefactor :=
    framework.decayPrefactorValueAt selection.system selection.energy
  let barrierIntegral :=
    framework.barrierIntegralValueAt
      (fun radius =>
        Real.sqrt
          (framework.potentialValueAt framework.nuclearPotential radius -
            energy))
      inner outer
  0 < energy ∧
    0 < rate ∧
      0 < mass ∧
        0 < h ∧
          0 < prefactor ∧
            0 ≤ inner ∧
              inner < outer ∧
                (∀ radius,
                  inner ≤ radius ->
                    radius ≤ outer ->
                      energy ≤
                        framework.potentialValueAt
                          framework.nuclearPotential radius) ∧
                  framework.decayPrefactorEnergyDependenceNeglectedAt
                    selection.system selection.energy selection.regime ∧
                    rate =
                      prefactor *
                        Real.exp
                          (-((2 * Real.pi * Real.sqrt (2 * mass)) / h) *
                            barrierIntegral) ∧
                      IntervalIntegrable (fun radius =>
                        Real.sqrt (framework.potentialValueAt framework.nuclearPotential radius - energy))
                        MeasureTheory.volume inner outer ∧
                      0 < barrierIntegral ∧
                      framework.potentialValueAt framework.nuclearPotential inner = energy ∧
                      framework.potentialValueAt framework.nuclearPotential outer = energy ∧
                      framework.RadialWaveBindingAt selection

theorem literal_radial_result_does_not_identify_the_probability_exponent_reading
    (framework : AlphaDecayFramework T)
    (selection : BarrierDecaySelection
      T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime)
    (formula : framework.EquationSixRadialDecayFormulaAt selection) :
    framework.decayRateValueAt selection.decayRate ≠
      BarrierMechanics.probabilityExponentRate framework.alphaMassValue framework.planckConstantValue
        (framework.decayPrefactorValueAt selection.system selection.energy)
        (BarrierMechanics.barrierAction (framework.potentialValueAt framework.nuclearPotential)
          (framework.energyValueAt selection.energy)
          (framework.innerTurningRadiusAt selection.barrier selection.energy)
          (framework.outerTurningRadiusAt selection.barrier selection.energy)) := by
  rcases formula with ⟨_energy, _rate, mass, h, prefactor, _inner, _outer,
    _forbidden, _neglect, rateFormula, _integrable, action, _turnings⟩
  rw [rateFormula]
  exact BarrierMechanics.literal_equation_six_and_probability_reading_are_distinct
    _ _ _ _ mass h prefactor action

def RadialDecayCalculationAt
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime) : Prop :=
  framework.EstablishedDampedOutgoingDecay →
    framework.PotentialBarrierSetupAt selection →
      framework.exactNuclearPotentialUnknownAt
          selection.system selection.regime ∧
        framework.radialSchrodingerEquationUsedAt
            selection.waveConfiguration framework.nuclearPotential
              selection.system
              selection.regime ∧
          framework.AngularMomentumPreparationResultAt selection ∧
            framework.barrierIntegralApproximationAppliedAt
                    selection.waveConfiguration selection.barrier
                      selection.energy
                      selection.regime ∧
                  framework.radialWaveAttenuatedAt
                      selection.waveConfiguration selection.system
                        selection.interiorState selection.exteriorChannel
                          selection.barrier selection.energy
                            selection.regime ∧
                    framework.radialInteriorExteriorCouplingNonzeroAt
                        selection.waveConfiguration selection.system
                          selection.interiorState selection.exteriorChannel
                            selection.barrier selection.energy
                              selection.regime ∧
                      framework.positiveEscapeProbabilityAt
                          selection.waveConfiguration selection.system
                            selection.interiorState selection.exteriorChannel
                              selection.barrier selection.energy
                                selection.regime ∧
                        framework.radialDecayRateObtainedFromBarrierAt
                            selection.decayRate selection.waveConfiguration
                              selection.system selection.interiorState
                                selection.exteriorChannel selection.barrier
                                  selection.energy selection.regime ∧
                          framework.positiveDecayConstantAt
                              selection.decayRate selection.system
                                selection.regime ∧
                            framework.spontaneousAlphaEmissionAt
                              selection.system selection.decayRate
                                selection.regime ∧
                              framework.EquationSixRadialDecayFormulaAt
                                selection

def EstablishedRadialDecayAt
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime) : Prop :=
  framework.PotentialBarrierSetupAt selection ∧
    framework.exactNuclearPotentialUnknownAt
        selection.system selection.regime ∧
      framework.radialSchrodingerEquationUsedAt
          selection.waveConfiguration framework.nuclearPotential
            selection.system selection.regime ∧
        framework.AngularMomentumPreparationResultAt selection ∧
          framework.barrierIntegralApproximationAppliedAt
                  selection.waveConfiguration selection.barrier
                    selection.energy selection.regime ∧
                framework.radialWaveAttenuatedAt
                    selection.waveConfiguration selection.system
                      selection.interiorState selection.exteriorChannel
                        selection.barrier selection.energy selection.regime ∧
                  framework.radialInteriorExteriorCouplingNonzeroAt
                      selection.waveConfiguration selection.system
                        selection.interiorState selection.exteriorChannel
                          selection.barrier selection.energy selection.regime ∧
                    framework.positiveEscapeProbabilityAt
                        selection.waveConfiguration selection.system
                          selection.interiorState selection.exteriorChannel
                            selection.barrier selection.energy
                              selection.regime ∧
                      framework.radialDecayRateObtainedFromBarrierAt
                          selection.decayRate selection.waveConfiguration
                            selection.system selection.interiorState
                              selection.exteriorChannel selection.barrier
                                selection.energy selection.regime ∧
                        framework.positiveDecayConstantAt
                            selection.decayRate selection.system
                              selection.regime ∧
                          framework.spontaneousAlphaEmissionAt
                            selection.system selection.decayRate
                              selection.regime ∧
                            framework.EquationSixRadialDecayFormulaAt
                              selection

theorem radial_barrier_integral_establishes_alpha_decay
    (framework : AlphaDecayFramework T)
    (damped : framework.EstablishedDampedOutgoingDecay)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (setup : framework.PotentialBarrierSetupAt selection)
    (calculation : framework.RadialDecayCalculationAt selection) :
    framework.EstablishedRadialDecayAt selection := by
  rcases calculation damped setup with
    ⟨unknown, radialEquation, preparation, barrierIntegral,
      attenuation, coupling, probability, rate,
      positive, spontaneous, equationSix⟩
  exact
    ⟨setup, unknown, radialEquation, preparation,
      barrierIntegral, attenuation, coupling,
      probability, rate, positive, spontaneous, equationSix⟩

theorem radial_decay_retains_s_wave_barrier_and_open_potential_scope
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (radial : framework.EstablishedRadialDecayAt selection) :
    framework.exactNuclearPotentialUnknownAt
        selection.system selection.regime ∧
      framework.radialSchrodingerEquationUsedAt
          selection.waveConfiguration framework.nuclearPotential
            selection.system selection.regime ∧
        framework.AngularMomentumPreparationResultAt selection ∧
          framework.barrierIntegralApproximationAppliedAt
                selection.waveConfiguration selection.barrier
                  selection.energy selection.regime := by
  rcases radial with
    ⟨_setup, unknown, radialEquation, preparation,
      barrierIntegral, _attenuation, _coupling,
      _probability, _rate, _positive, _spontaneous, _equationSix⟩
  exact
    ⟨unknown, radialEquation, preparation, barrierIntegral⟩

theorem radial_decay_retains_prior_s_wave_preparation_logic
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (radial : framework.EstablishedRadialDecayAt selection) :
    framework.AngularMomentumPreparationResultAt selection := by
  rcases radial with
    ⟨_setup, _unknown, _radialEquation, preparation, _rest⟩
  exact preparation

theorem radial_decay_retains_equation_six_formula
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (radial : framework.EstablishedRadialDecayAt selection) :
    framework.EquationSixRadialDecayFormulaAt selection := by
  rcases radial with
    ⟨_setup, _unknown, _radialEquation, _preparation,
      _barrierIntegral, _attenuation, _coupling,
      _probability, _rate, _positive, _spontaneous, equationSix⟩
  exact equationSix

private theorem established_radial_decay_retains_shared_outputs
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (radial : framework.EstablishedRadialDecayAt selection) :
    framework.radialWaveAttenuatedAt
        selection.waveConfiguration selection.system
          selection.interiorState selection.exteriorChannel
            selection.barrier selection.energy selection.regime ∧
      framework.radialInteriorExteriorCouplingNonzeroAt
          selection.waveConfiguration selection.system
            selection.interiorState selection.exteriorChannel
              selection.barrier selection.energy selection.regime ∧
        framework.positiveEscapeProbabilityAt
            selection.waveConfiguration selection.system
              selection.interiorState selection.exteriorChannel
                selection.barrier selection.energy selection.regime ∧
          framework.radialDecayRateObtainedFromBarrierAt
              selection.decayRate selection.waveConfiguration
                selection.system selection.interiorState
                  selection.exteriorChannel selection.barrier
                    selection.energy selection.regime ∧
            framework.positiveDecayConstantAt
                selection.decayRate selection.system selection.regime ∧
              framework.spontaneousAlphaEmissionAt
                selection.system selection.decayRate selection.regime := by
  rcases radial with
    ⟨_setup, _unknown, _radialEquation,
      _preparation, _barrierIntegral,
      attenuation, coupling, probability, rate, positive, spontaneous,
      _equationSix⟩
  exact ⟨attenuation, coupling, probability, rate, positive, spontaneous⟩

noncomputable def referenceRadialAction
    (framework : AlphaDecayFramework T) : Real :=
  BarrierMechanics.barrierAction (framework.potentialValueAt framework.nuclearPotential)
    framework.referenceEnergyValue framework.referenceInnerTurningRadiusValue
    framework.referenceOuterTurningRadiusValue

/-- The selected finite comparison regime. The error constants and small
cutoffs must be supplied; the source does not provide certified numerical
values for them. The Coulomb model freezes the reference charge and prefactor. -/
def EquationSevenDomainAt
    (framework : AlphaDecayFramework T) : Prop :=
  0 < framework.alphaMassValue ∧
    0 < framework.planckConstantValue ∧
    0 < framework.coulombScaleValueAt framework.lowerSystem ∧
    0 < framework.referenceEnergyValue ∧
    0 < framework.energyIncrementValue ∧
    1 < framework.logarithmBaseValue ∧
    0 < framework.decayPrefactorValueAt framework.lowerSystem framework.lowerEnergy ∧
    0 < framework.decayRateValueAt framework.higherDecayRate ∧
    0 ≤ framework.referenceInnerTurningRadiusValue ∧
    framework.referenceInnerTurningRadiusValue < framework.referenceOuterTurningRadiusValue ∧
    framework.energyValueAt framework.lowerEnergy = framework.referenceEnergyValue ∧
    framework.energyValueAt framework.higherEnergy =
      framework.referenceEnergyValue + framework.energyIncrementValue ∧
    framework.referenceInnerTurningRadiusValue =
      framework.innerTurningRadiusAt framework.lowerBarrier framework.lowerEnergy ∧
    framework.referenceOuterTurningRadiusValue =
      framework.outerTurningRadiusAt framework.lowerBarrier framework.lowerEnergy ∧
    framework.referenceOuterTurningRadiusValue =
      framework.coulombScaleValueAt framework.lowerSystem / framework.referenceEnergyValue ∧
    0 < framework.comparisonRelativeScaleValue ∧ framework.comparisonRelativeScaleValue < 1 ∧
    framework.energyIncrementValue / framework.referenceEnergyValue ≤ framework.comparisonRelativeScaleValue ∧
    0 < framework.coulombCutoffRadiusValue ∧
    framework.referenceInnerTurningRadiusValue ≤ framework.coulombCutoffRadiusValue ∧
    framework.coulombCutoffRadiusValue < framework.referenceOuterTurningRadiusValue ∧
    Real.sqrt (framework.coulombCutoffRadiusValue / framework.referenceOuterTurningRadiusValue) ≤
      framework.comparisonRelativeScaleValue ∧
    0 ≤ framework.coulombRelativeErrorFactorValue ∧
    0 ≤ framework.modelLogErrorAllowanceValue ∧
    0 ≤ framework.linearizationLogErrorAllowanceValue ∧
    framework.decayPrefactorEnergyDependenceNeglectedAt
      framework.lowerSystem framework.lowerEnergy framework.comparisonRegime

/-- The p. 211 short-distance replacement keeps its sqrt(r'/r2) relative
scale. This quantitative estimate is an explicit obligation, not an
automatic consequence of an unknown nuclear potential. -/
def CoulombReplacementEstimateAt
    (framework : AlphaDecayFramework T) : Prop :=
  (∀ radius, framework.coulombCutoffRadiusValue ≤ radius ->
    framework.potentialValueAt framework.nuclearPotential radius =
      framework.coulombScaleValueAt framework.lowerSystem / radius) ∧
    IntervalIntegrable (fun radius =>
      Real.sqrt (framework.potentialValueAt framework.nuclearPotential radius - framework.referenceEnergyValue))
      MeasureTheory.volume framework.referenceInnerTurningRadiusValue framework.referenceOuterTurningRadiusValue ∧
    IntervalIntegrable (fun radius =>
      Real.sqrt (framework.coulombScaleValueAt framework.lowerSystem / radius - framework.referenceEnergyValue))
      MeasureTheory.volume 0 (framework.coulombScaleValueAt framework.lowerSystem / framework.referenceEnergyValue) ∧
    |framework.referenceRadialAction -
      BarrierMechanics.coulombAction (framework.coulombScaleValueAt framework.lowerSystem) framework.referenceEnergyValue| ≤
      framework.coulombRelativeErrorFactorValue *
        Real.sqrt (framework.coulombCutoffRadiusValue / framework.referenceOuterTurningRadiusValue) *
        |BarrierMechanics.coulombAction (framework.coulombScaleValueAt framework.lowerSystem) framework.referenceEnergyValue|

def CoulombLogModelTransferAt
    (framework : AlphaDecayFramework T) : Prop :=
  |framework.logarithmValueAt (framework.decayRateValueAt framework.higherDecayRate) -
      framework.referenceCoulombLogRateAt (framework.energyValueAt framework.higherEnergy)| ≤
    framework.modelLogErrorAllowanceValue

def CoulombTaylorRemainderAt
    (framework : AlphaDecayFramework T) : Prop :=
  |framework.referenceCoulombLogRateAt (framework.referenceEnergyValue + framework.energyIncrementValue) -
      (framework.logRateInterceptValue + framework.theoreticalLogSlopeValue * framework.energyIncrementValue)| ≤
    framework.linearizationLogErrorAllowanceValue

/-- Raw analysis and model-transfer inputs for the p. 211 branch, whose
4 pi exponent is not identified with the literal equation-(6) branch. -/
def EquationSevenCalculationAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.EquationSevenDomainAt ∧ framework.CoulombReplacementEstimateAt ∧
    HasDerivAt (BarrierMechanics.coulombAction (framework.coulombScaleValueAt framework.lowerSystem))
      (-(Real.pi * framework.coulombScaleValueAt framework.lowerSystem) /
        (4 * Real.rpow framework.referenceEnergyValue (3 / 2 : Real))) framework.referenceEnergyValue ∧
    HasDerivAt (BarrierMechanics.coulombAction (framework.coulombScaleValueAt framework.lowerSystem))
      (-(Real.pi * framework.coulombScaleValueAt framework.lowerSystem) /
        (4 * Real.rpow (framework.referenceEnergyValue + framework.energyIncrementValue) (3 / 2 : Real)))
      (framework.referenceEnergyValue + framework.energyIncrementValue) ∧
    framework.CoulombLogModelTransferAt ∧ framework.CoulombTaylorRemainderAt

/-- Equation (7)'s displayed coefficient has natural-log normalization.
An arbitrary selected base divides it by log(base). The actual derivative
and finite approximation errors are retained in the output. -/
def EquationSevenApproximateLogSlopeFormulaAt
    (framework : AlphaDecayFramework T) : Prop :=
  framework.EquationSevenDomainAt ∧ framework.CoulombReplacementEstimateAt ∧
    HasDerivAt framework.referenceCoulombLogRateAt framework.theoreticalLogSlopeValue
      framework.referenceEnergyValue ∧
    framework.theoreticalLogSlopeValue =
      BarrierMechanics.printedNaturalLogSlope framework.alphaMassValue framework.planckConstantValue
        (framework.coulombScaleValueAt framework.lowerSystem) framework.referenceEnergyValue /
        Real.log framework.logarithmBaseValue ∧
    |framework.logarithmValueAt (framework.decayRateValueAt framework.higherDecayRate) -
      (framework.logRateInterceptValue + framework.theoreticalLogSlopeValue * framework.energyIncrementValue)| ≤
      framework.modelLogErrorAllowanceValue + framework.linearizationLogErrorAllowanceValue ∧
    deriv framework.referenceCoulombLogRateAt (framework.referenceEnergyValue + framework.energyIncrementValue) <
      framework.theoreticalLogSlopeValue

theorem coulomb_derivative_and_remainders_derive_equation_seven
    (framework : AlphaDecayFramework T)
    (calculation : framework.EquationSevenCalculationAt) :
    framework.EquationSevenApproximateLogSlopeFormulaAt := by
  rcases calculation with ⟨domain, replacement, derivative, higherDerivative, transfer, taylor⟩
  rcases domain with ⟨mass, h, charge, energy, increment, base, prefactor, rate,
    inner, outer, lowerEnergy, higherEnergy, rest⟩
  have slope := BarrierMechanics.coulomb_action_derivative_establishes_log_slope
    framework.alphaMassValue framework.planckConstantValue
    (framework.decayPrefactorValueAt framework.lowerSystem framework.lowerEnergy)
    (framework.coulombScaleValueAt framework.lowerSystem) framework.logarithmBaseValue
    framework.referenceEnergyValue h prefactor base energy derivative
  have slopeValue : framework.theoreticalLogSlopeValue =
      BarrierMechanics.printedNaturalLogSlope framework.alphaMassValue framework.planckConstantValue
        (framework.coulombScaleValueAt framework.lowerSystem) framework.referenceEnergyValue /
        Real.log framework.logarithmBaseValue := slope.deriv
  refine ⟨⟨mass, h, charge, energy, increment, base, prefactor, rate,
    inner, outer, lowerEnergy, higherEnergy, rest⟩, replacement, ?_, slopeValue, ?_, ?_⟩
  · rw [slopeValue]
    exact slope
  · unfold CoulombLogModelTransferAt at transfer
    unfold CoulombTaylorRemainderAt at taylor
    rw [higherEnergy] at transfer
    calc
      _ = |(framework.logarithmValueAt (framework.decayRateValueAt framework.higherDecayRate) -
            framework.referenceCoulombLogRateAt (framework.referenceEnergyValue + framework.energyIncrementValue)) +
          (framework.referenceCoulombLogRateAt (framework.referenceEnergyValue + framework.energyIncrementValue) -
            (framework.logRateInterceptValue + framework.theoreticalLogSlopeValue * framework.energyIncrementValue))| := by
              congr 1
              ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add transfer taylor)
  · have highSlope := BarrierMechanics.coulomb_action_derivative_establishes_log_slope
      framework.alphaMassValue framework.planckConstantValue
      (framework.decayPrefactorValueAt framework.lowerSystem framework.lowerEnergy)
      (framework.coulombScaleValueAt framework.lowerSystem) framework.logarithmBaseValue
      (framework.referenceEnergyValue + framework.energyIncrementValue)
      h prefactor base (add_pos energy increment) higherDerivative
    change deriv (BarrierMechanics.coulombLogRate _ _ _ _ _) _ < _
    rw [highSlope.deriv, slopeValue]
    exact BarrierMechanics.coulomb_log_slope_decreases_with_energy _ _ _ _ _ _
      mass h charge base energy (lt_add_of_pos_right _ increment)

/-- The reference-model intercept is not definitionally the observed lower
rate. Its calibration allowance is separate from the higher-rate model and
Taylor allowances; Gamow pp. 211-212 supplies no certified values for them. -/
noncomputable def equationSevenRateComparison
    (framework : AlphaDecayFramework T) (referenceError : Real) : LogRateComparison.Data where
  lowerRate := framework.decayRateValueAt framework.lowerDecayRate
  higherRate := framework.decayRateValueAt framework.higherDecayRate
  logBase := framework.logarithmBaseValue
  intercept := framework.logRateInterceptValue
  slope := framework.theoreticalLogSlopeValue
  energyIncrement := framework.energyIncrementValue
  lowerError := referenceError
  higherError := framework.modelLogErrorAllowanceValue + framework.linearizationLogErrorAllowanceValue

theorem equation_seven_with_reference_calibration_establishes_two_endpoint_comparison
    (framework : AlphaDecayFramework T)
    (formula : framework.EquationSevenApproximateLogSlopeFormulaAt)
    (referenceError : Real) (errorNonnegative : 0 ≤ referenceError)
    (lowerPositive : 0 < framework.decayRateValueAt framework.lowerDecayRate)
    (calibration : (framework.equationSevenRateComparison referenceError).ReferenceCalibration) :
    (framework.equationSevenRateComparison referenceError).CalibratedComparison := by
  rcases formula with ⟨domain, replacement, derivative, slope, approximation, curvature⟩
  rcases domain with ⟨mass, h, charge, energy, increment, base, prefactor, higherPositive,
    inner, outer, lowerEnergy, higherEnergy, lowerTurning, higherTurning, coulombTurning,
    scalePositive, scaleSmall, incrementSmall, cutoffPositive, innerCutoff, cutoffOuter,
    cutoffSmall, coulombError, modelError, taylorError, frozenPrefactor⟩
  have slopePositive : 0 < framework.theoreticalLogSlopeValue := by
    rw [slope]
    unfold BarrierMechanics.printedNaturalLogSlope
    exact div_pos (div_pos (by positivity)
      (mul_pos h (Real.rpow_pos_of_pos energy _))) (Real.log_pos base)
  exact ⟨⟨lowerPositive, higherPositive, base, slopePositive, increment,
    errorNonnegative, add_nonneg modelError taylorError⟩, calibration, approximation⟩

theorem equation_seven_and_calibration_bound_the_actual_log_rate_ratio
    (framework : AlphaDecayFramework T)
    (formula : framework.EquationSevenApproximateLogSlopeFormulaAt)
    (referenceError : Real) (errorNonnegative : 0 ≤ referenceError)
    (lowerPositive : 0 < framework.decayRateValueAt framework.lowerDecayRate)
    (calibration : (framework.equationSevenRateComparison referenceError).ReferenceCalibration) :
    |framework.logarithmValueAt
        (framework.decayRateValueAt framework.higherDecayRate /
          framework.decayRateValueAt framework.lowerDecayRate) -
        framework.theoreticalLogSlopeValue * framework.energyIncrementValue| ≤
      referenceError + (framework.modelLogErrorAllowanceValue + framework.linearizationLogErrorAllowanceValue) :=
  (framework.equationSevenRateComparison referenceError).calibrated_comparison_bounds_the_actual_log_rate_ratio
    (framework.equation_seven_with_reference_calibration_establishes_two_endpoint_comparison
      formula referenceError errorNonnegative lowerPositive calibration)

/-- A sufficient quantitative alternative to importing empirical rate order.
It does not discharge the paper's unknown-potential or error-estimate inputs. -/
theorem equation_seven_with_a_resolved_margin_derives_faster_decay
    (framework : AlphaDecayFramework T)
    (calculation : framework.EquationSevenCalculationAt)
    (referenceError : Real) (errorNonnegative : 0 ≤ referenceError)
    (lowerPositive : 0 < framework.decayRateValueAt framework.lowerDecayRate)
    (calibration : (framework.equationSevenRateComparison referenceError).ReferenceCalibration)
    (resolved : (framework.equationSevenRateComparison referenceError).ResolvesTrend) :
    framework.fasterDecayRateThanAt framework.higherDecayRate framework.lowerDecayRate
      framework.comparisonRegime :=
  (framework.equationSevenRateComparison referenceError).resolved_calibrated_comparison_has_faster_actual_decay
    (framework.equation_seven_with_reference_calibration_establishes_two_endpoint_comparison
      (framework.coulomb_derivative_and_remainders_derive_equation_seven calculation)
      referenceError errorNonnegative lowerPositive calibration) resolved

def GeigerNuttallCalculation
    (framework : AlphaDecayFramework T) : Prop :=
  framework.EstablishedRadialDecayAt framework.lowerSelection →
    framework.EstablishedRadialDecayAt framework.higherSelection →
      framework.nuclearPotentialProfilesComparableAt
          framework.lowerSystem framework.lowerBarrier
            framework.higherSystem framework.higherBarrier
              framework.comparisonRegime ∧
        framework.higherAlphaEnergyThan
            framework.higherEnergy framework.lowerEnergy ∧
          framework.greaterBarrierPenetrationAt
              framework.higherRadialWave framework.higherSystem
                framework.higherBarrier framework.higherEnergy
                  framework.lowerRadialWave framework.lowerSystem
                    framework.lowerBarrier framework.lowerEnergy
                      framework.comparisonRegime ∧
            framework.fasterDecayRateThanAt
                framework.higherDecayRate framework.lowerDecayRate
                  framework.comparisonRegime ∧
              framework.qualitativeGeigerNuttallTrendAt
                  framework.lowerSystem framework.lowerEnergy
                    framework.lowerDecayRate framework.higherSystem
                      framework.higherEnergy framework.higherDecayRate
                        framework.comparisonRegime ∧
                framework.approximateLogLinearLawDerivedAt
                    framework.geigerNuttallLaw framework.higherEnergy
                      framework.higherDecayRate
                        framework.comparisonRegime ∧
                  framework.theoreticalSlopeOrderAgreesWithDataAt
                      framework.geigerNuttallLaw
                        framework.comparisonRegime ∧
                    framework.slightNonlinearityPredictedAt
                        framework.geigerNuttallLaw
                          framework.comparisonRegime ∧
                      framework.nonlinearityConsistentWithDataAt
                          framework.geigerNuttallLaw
                            framework.comparisonRegime ∧
                        framework.barrierMechanismSupportedByComparisonAt
                          framework.nuclearPotential framework.geigerNuttallLaw
                            framework.comparisonRegime ∧
                          framework.EquationSevenCalculationAt

def EstablishedGeigerNuttallComparison
    (framework : AlphaDecayFramework T) : Prop :=
  framework.EstablishedRadialDecayAt framework.lowerSelection ∧
    framework.EstablishedRadialDecayAt framework.higherSelection ∧
      framework.nuclearPotentialProfilesComparableAt
          framework.lowerSystem framework.lowerBarrier
            framework.higherSystem framework.higherBarrier
              framework.comparisonRegime ∧
        framework.higherAlphaEnergyThan
            framework.higherEnergy framework.lowerEnergy ∧
          framework.greaterBarrierPenetrationAt
              framework.higherRadialWave framework.higherSystem
                framework.higherBarrier framework.higherEnergy
                  framework.lowerRadialWave framework.lowerSystem
                    framework.lowerBarrier framework.lowerEnergy
                      framework.comparisonRegime ∧
            framework.fasterDecayRateThanAt
                framework.higherDecayRate framework.lowerDecayRate
                  framework.comparisonRegime ∧
              framework.qualitativeGeigerNuttallTrendAt
                  framework.lowerSystem framework.lowerEnergy
                    framework.lowerDecayRate framework.higherSystem
                      framework.higherEnergy framework.higherDecayRate
                        framework.comparisonRegime ∧
                framework.approximateLogLinearLawDerivedAt
                    framework.geigerNuttallLaw framework.higherEnergy
                      framework.higherDecayRate
                        framework.comparisonRegime ∧
                  framework.theoreticalSlopeOrderAgreesWithDataAt
                      framework.geigerNuttallLaw
                        framework.comparisonRegime ∧
                    framework.slightNonlinearityPredictedAt
                        framework.geigerNuttallLaw
                          framework.comparisonRegime ∧
                      framework.nonlinearityConsistentWithDataAt
                          framework.geigerNuttallLaw
                            framework.comparisonRegime ∧
                        framework.barrierMechanismSupportedByComparisonAt
                          framework.nuclearPotential framework.geigerNuttallLaw
                            framework.comparisonRegime ∧
                          framework.EquationSevenApproximateLogSlopeFormulaAt

theorem comparable_radial_barriers_establish_the_qualified_geiger_nuttall_result
    (framework : AlphaDecayFramework T)
    (lower :
      framework.EstablishedRadialDecayAt framework.lowerSelection)
    (higher :
      framework.EstablishedRadialDecayAt framework.higherSelection)
    (calculation : framework.GeigerNuttallCalculation) :
    framework.EstablishedGeigerNuttallComparison := by
  rcases calculation lower higher with
    ⟨comparable, ordered, penetration, faster, trend, law, slope,
      nonlinearity, consistent, supported, inputs⟩
  exact ⟨lower, higher, comparable, ordered, penetration, faster, trend, law, slope,
    nonlinearity, consistent, supported,
    framework.coulomb_derivative_and_remainders_derive_equation_seven inputs⟩

theorem geiger_nuttall_result_retains_equation_seven_formula
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    framework.EquationSevenApproximateLogSlopeFormulaAt := by
  rcases result with
    ⟨_lower, _higher, _comparable, _ordered, _penetration, _faster,
      _trend, _law, _slope, _nonlinearity, _consistent, _supported,
      equationSeven⟩
  exact equationSeven

/-- The source comparison orders the selected physical energies and rates. -/
theorem geiger_nuttall_result_retains_strict_energy_and_rate_order
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    framework.energyValueAt framework.lowerEnergy <
        framework.energyValueAt framework.higherEnergy ∧
      framework.decayRateValueAt framework.lowerDecayRate <
        framework.decayRateValueAt framework.higherDecayRate :=
  ⟨result.2.2.2.1, result.2.2.2.2.2.1⟩

def QualifiedScope (framework : AlphaDecayFramework T) : Prop :=
  framework.exactNuclearPotentialUnknownAt
      framework.lowerSystem framework.nuclearDecayRegime ∧
    framework.GammaAssociationScopeAt
      framework.lowerSystem framework.nuclearDecayRegime

theorem qualified_scope_retains_gamma_accompaniment_and_open_causation
    (framework : AlphaDecayFramework T)
    (scope : framework.QualifiedScope) :
    framework.gammaRadiationAccompaniesAlphaEmissionAt
        framework.lowerSystem framework.nuclearDecayRegime ∧
      framework.preparationTransitionMayCauseGammaRadiationAt
          framework.sWavePreparationTransition framework.lowerSystem
            framework.nuclearDecayRegime ∧
        ¬framework.preparationTransitionGammaMechanismEstablishedAt
          framework.sWavePreparationTransition framework.lowerSystem := by
  rcases scope with ⟨_unknown, gammaScope⟩
  exact gammaScope

def CompleteScopedResult (framework : AlphaDecayFramework T) : Prop :=
  framework.EstablishedRectangularBarrierPenetration ∧
    framework.EstablishedDampedOutgoingDecay ∧
      framework.EstablishedRadialDecayAt framework.lowerSelection ∧
        framework.EstablishedRadialDecayAt framework.higherSelection ∧
          framework.EstablishedGeigerNuttallComparison ∧
            framework.QualifiedScope

theorem independent_calculations_establish_complete_gamow_result
    (framework : AlphaDecayFramework T)
    (rectangular : framework.EstablishedRectangularBarrierPenetration)
    (damped : framework.EstablishedDampedOutgoingDecay)
    (lower :
      framework.EstablishedRadialDecayAt framework.lowerSelection)
    (higher :
      framework.EstablishedRadialDecayAt framework.higherSelection)
    (comparison : framework.EstablishedGeigerNuttallComparison)
    (scope : framework.QualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨rectangular, damped, lower, higher, comparison, scope⟩

/-- The completed paper result retains the real energy/decay-rate ordering. -/
theorem complete_result_retains_strict_energy_and_rate_order
    (framework : AlphaDecayFramework T)
    (result : framework.CompleteScopedResult) :
    framework.energyValueAt framework.lowerEnergy <
        framework.energyValueAt framework.higherEnergy ∧
      framework.decayRateValueAt framework.lowerDecayRate <
        framework.decayRateValueAt framework.higherDecayRate :=
  framework.geiger_nuttall_result_retains_strict_energy_and_rate_order
    result.2.2.2.2.1

def toFiniteBarrierMetastableDecayContext
    (framework : AlphaDecayFramework T) :
    FiniteBarrierMetastableDecayContext
      T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime where
  selectedLowerEnergyDecay := framework.lowerSelection
  selectedHigherEnergyDecay := framework.higherSelection
  metastableInteriorStateAt := framework.alphaParticleInteriorStateAt
  exteriorOutgoingChannelAt := framework.outgoingAlphaChannelAt
  finiteBarrierSeparatesAt := framework.nuclearBarrierFiniteAt
  selectedEnergyBelowBarrierAt := framework.emittedEnergyBelowBarrierAt
  classicalEscapeExcludedAt := framework.classicalForbiddenIntervalAt
  waveAttenuatedInBarrierAt := framework.radialWaveAttenuatedAt
  nonzeroInteriorExteriorCouplingAt :=
    framework.radialInteriorExteriorCouplingNonzeroAt
  positiveEscapeProbabilityAt := framework.positiveEscapeProbabilityAt
  decayRateObtainedFromBarrierCouplingAt :=
    framework.radialDecayRateObtainedFromBarrierAt
  positiveDecayRateAt := framework.positiveDecayConstantAt
  spontaneousMetastableDecayAt := framework.spontaneousAlphaEmissionAt
  comparableBarrierProfilesAt :=
    framework.nuclearPotentialProfilesComparableAt
  higherEnergyThan := framework.higherAlphaEnergyThan
  greaterBarrierPenetrationAt := framework.greaterBarrierPenetrationAt
  fasterDecayRateThanAt := framework.fasterDecayRateThanAt
  qualitativeEnergyRateTrendAt :=
    framework.qualitativeGeigerNuttallTrendAt

def finiteBarrierDecayModel
    (framework : AlphaDecayFramework T) :
    FiniteBarrierDecayComparisonModel
      T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime :=
  framework.toFiniteBarrierMetastableDecayContext.modelAt
    framework.lowerSelection framework.higherSelection

/--
Gamow's transition probability and decay constant occupy an objective-chance
role only when the selected escape probability, calculated positive decay
constant, and spontaneous-emission interpretation all hold together.
-/
def toObjectiveChanceContext
    (framework : AlphaDecayFramework T) :
    ObjectiveChanceContext
      (BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate T.Regime)
      T.Channel T.Rate T.Regime where
  objectiveChance := fun selection channel rate regime =>
    channel = selection.exteriorChannel ∧
      rate = selection.decayRate ∧
        regime = selection.regime ∧
          framework.positiveEscapeProbabilityAt
              selection.waveConfiguration selection.system
                selection.interiorState channel selection.barrier
                  selection.energy regime ∧
            framework.radialDecayRateObtainedFromBarrierAt
                rate selection.waveConfiguration selection.system
                  selection.interiorState channel selection.barrier
                    selection.energy regime ∧
              framework.positiveDecayConstantAt
                  rate selection.system regime ∧
                framework.spontaneousAlphaEmissionAt
                  selection.system rate regime

/-- The named Gamow comparison retains every selected datum and relation. -/
theorem finite_barrier_decay_model_retains_paper_semantics
    (framework : AlphaDecayFramework T) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.SelectedFiniteBarrierDecaySemanticsAt
        framework.finiteBarrierDecayModel :=
  rfl

/--
The paper's two selected finite-barrier setups, comparable nuclear-potential
profiles, and energy ordering supply exactly the shared pre-calculation
comparison setup. No penetration, rate, or Geiger-Nuttall output is used.
-/
theorem potential_barrier_setups_realize_shared_selected_comparable_decay_setup
    (framework : AlphaDecayFramework T)
    (lowerSetup :
      framework.PotentialBarrierSetupAt framework.lowerSelection)
    (higherSetup :
      framework.PotentialBarrierSetupAt framework.higherSelection)
    (comparable :
      framework.nuclearPotentialProfilesComparableAt
        framework.lowerSystem framework.lowerBarrier
          framework.higherSystem framework.higherBarrier
            framework.comparisonRegime)
    (ordered :
      framework.higherAlphaEnergyThan
        framework.higherEnergy framework.lowerEnergy) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.SelectedComparableDecaySetupAt
        framework.finiteBarrierDecayModel := by
  refine
    ⟨framework.finite_barrier_decay_model_retains_paper_semantics, ?_⟩
  exact
    ⟨⟨lowerSetup.2.2.2.1, lowerSetup.2.2.2.2.1,
        lowerSetup.2.2.2.2.2.1, lowerSetup.2.2.2.2.2.2.1,
        lowerSetup.2.2.2.2.2.2.2⟩,
      ⟨higherSetup.2.2.2.1, higherSetup.2.2.2.2.1,
        higherSetup.2.2.2.2.2.1, higherSetup.2.2.2.2.2.2.1,
        higherSetup.2.2.2.2.2.2.2⟩,
      comparable, ordered⟩

def toFiniteBarrierMetastableDecayInterpretation
    (framework : AlphaDecayFramework T) :
    FiniteBarrierMetastableDecayInterpretation
      GamowTheory GamowWorld
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime where
  theoryUsesFiniteBarrierDecayModel := fun theory model =>
    theory = .waveMechanicalAlphaDecay ∧
      model = framework.finiteBarrierDecayModel ∧
        framework.theoryUsesSelectedDecayComparisonAt
          theory
          model.lowerEnergySelection.system
          model.lowerEnergySelection.interiorState
          model.lowerEnergySelection.exteriorChannel
          model.lowerEnergySelection.barrier
          model.lowerEnergySelection.energy
          model.lowerEnergySelection.waveConfiguration
          model.lowerEnergySelection.decayRate
          model.higherEnergySelection.system
          model.higherEnergySelection.interiorState
          model.higherEnergySelection.exteriorChannel
          model.higherEnergySelection.barrier
          model.higherEnergySelection.energy
          model.higherEnergySelection.waveConfiguration
          model.higherEnergySelection.decayRate
          model.higherEnergySelection.regime
  finiteBarrierDecayModelRepresentsWorld := fun model world =>
    world = .radioactiveNuclearFamily ∧
      model = framework.finiteBarrierDecayModel ∧
        framework.selectedDecayComparisonRepresentsWorldAt
          model.lowerEnergySelection.system
          model.lowerEnergySelection.interiorState
          model.lowerEnergySelection.exteriorChannel
          model.lowerEnergySelection.barrier
          model.lowerEnergySelection.energy
          model.lowerEnergySelection.waveConfiguration
          model.lowerEnergySelection.decayRate
          model.higherEnergySelection.system
          model.higherEnergySelection.interiorState
          model.higherEnergySelection.exteriorChannel
          model.higherEnergySelection.barrier
          model.higherEnergySelection.energy
          model.higherEnergySelection.waveConfiguration
          model.higherEnergySelection.decayRate
          model.higherEnergySelection.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedClaimAt
      theory
      model.lowerEnergySelection.system
      model.lowerEnergySelection.interiorState
      model.lowerEnergySelection.exteriorChannel
      model.lowerEnergySelection.barrier
      model.lowerEnergySelection.energy
      model.lowerEnergySelection.waveConfiguration
      model.lowerEnergySelection.decayRate
      model.higherEnergySelection.system
      model.higherEnergySelection.interiorState
      model.higherEnergySelection.exteriorChannel
      model.higherEnergySelection.barrier
      model.higherEnergySelection.energy
      model.higherEnergySelection.waveConfiguration
      model.higherEnergySelection.decayRate
      model.higherEnergySelection.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedClaimAt
      world
      model.lowerEnergySelection.system
      model.lowerEnergySelection.interiorState
      model.lowerEnergySelection.exteriorChannel
      model.lowerEnergySelection.barrier
      model.lowerEnergySelection.energy
      model.lowerEnergySelection.waveConfiguration
      model.lowerEnergySelection.decayRate
      model.higherEnergySelection.system
      model.higherEnergySelection.interiorState
      model.higherEnergySelection.exteriorChannel
      model.higherEnergySelection.barrier
      model.higherEnergySelection.energy
      model.higherEnergySelection.waveConfiguration
      model.higherEnergySelection.decayRate
      model.higherEnergySelection.regime claim

private theorem local_radial_decay_makes_shared_route_applicable
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (result : framework.EstablishedRadialDecayAt selection) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.FiniteBarrierDecayRouteApplicableAt
        framework.finiteBarrierDecayModel selection := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  let model := framework.finiteBarrierDecayModel
  have radialOutputs :=
    framework.established_radial_decay_retains_shared_outputs
      selection result
  have setup : shared.SelectedMetastableDecaySetupAt model selection :=
    ⟨result.1.2.2.2.1, result.1.2.2.2.2.1,
      result.1.2.2.2.2.2.1, result.1.2.2.2.2.2.2.1,
      result.1.2.2.2.2.2.2.2⟩
  have waveCalculation : shared.BarrierWaveCalculationAt model selection := by
    intro _
    exact ⟨radialOutputs.1, radialOutputs.2.1⟩
  have rateCalculation : shared.EscapeRateCalculationAt model selection := by
    intro _ _
    exact
      ⟨radialOutputs.2.2.1, radialOutputs.2.2.2.1,
        radialOutputs.2.2.2.2.1⟩
  have interpretation :
      shared.SpontaneousDecayInterpretationAt model selection := by
    intro _ _ _
    exact radialOutputs.2.2.2.2.2
  exact
    shared.setup_calculations_and_interpretation_make_decay_route_applicable
      model selection setup waveCalculation rateCalculation interpretation

private theorem local_radial_decay_realizes_shared_decay
    (framework : AlphaDecayFramework T)
    (selection :
      BarrierDecaySelection
        T.System T.State T.Channel T.Barrier T.Energy T.Wave T.Rate
          T.Regime)
    (result : framework.EstablishedRadialDecayAt selection) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.EstablishedFiniteBarrierMetastableDecayAt
        framework.finiteBarrierDecayModel selection :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.applicable_decay_route_establishes_finite_barrier_metastable_decay
      framework.finiteBarrierDecayModel selection
        (framework.local_radial_decay_makes_shared_route_applicable
          selection result)

/-- The selected radial tunneling route and Gamow's actual damped amplitude
jointly realize a nonvacuous, correctly conditioned shared decay law. -/
theorem damped_radial_decay_realizes_memoryless_finite_barrier_decay
    (framework : AlphaDecayFramework T)
    (damped : framework.EstablishedDampedOutgoingDecay)
    (radial :
      framework.EstablishedRadialDecayAt framework.lowerSelection) :
    framework.finiteBarrierDecayModel.NonvacuousMemorylessFiniteBarrierDecayAt
      framework.lowerSelection
        framework.simpleBarrierFormulaReadout.selectedExponentialSurvivalReadout :=
  ⟨framework.toFiniteBarrierMetastableDecayContext
      |>.applicable_decay_route_exhibits_nonvacuous_finite_barrier_decay
        framework.finiteBarrierDecayModel framework.lowerSelection
          (framework.local_radial_decay_makes_shared_route_applicable
            framework.lowerSelection radial),
    framework.damped_outgoing_decay_realizes_memoryless_exponential_survival
      damped⟩

theorem local_geiger_nuttall_result_establishes_shared_finite_barrier_decay
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.EstablishedFiniteBarrierMetastableDecayComparisonAt
        framework.finiteBarrierDecayModel := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  let model := framework.finiteBarrierDecayModel
  have lowerShared :=
    framework.local_radial_decay_realizes_shared_decay
      framework.lowerSelection result.1
  have higherShared :=
    framework.local_radial_decay_realizes_shared_decay
      framework.higherSelection result.2.1
  have selectedComparisonSetup :=
    framework
      |>.potential_barrier_setups_realize_shared_selected_comparable_decay_setup
        result.1.1 result.2.1.1 result.2.2.1 result.2.2.2.1
  have penetration :
      shared.PenetrationComparisonCalculationAt model := by
    intro _
    exact result.2.2.2.2.1
  have rate :
      shared.RateComparisonCalculationAt model := by
    intro _ _
    exact result.2.2.2.2.2.1
  have interpretation :
      shared.EnergyRateTrendInterpretationAt model := by
    intro _ _ _
    exact result.2.2.2.2.2.2.1
  exact
    shared
      |>.applicable_comparison_route_establishes_finite_barrier_decay_trend
        model
        (shared
          |>.decay_results_and_comparison_calculations_make_route_applicable
            model selectedComparisonSetup.1 lowerShared higherShared
              selectedComparisonSetup.2
                penetration rate interpretation)

/--
Gamow's radial-wave calculation realizes the shared mechanistic explanation
for both selected decays. The endpoint explains the positive spontaneous-
decay rates through finite-barrier wave activity; it does not classify those
rates as objective chances or determine individual decay times.
-/
theorem
    local_geiger_nuttall_result_realizes_both_mechanistic_decay_explanations
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    (framework.finiteBarrierDecayModel
      |>.DirectMechanisticFiniteBarrierDecayExplanationAt
        framework.lowerSelection) ∧
      (framework.finiteBarrierDecayModel
        |>.DirectMechanisticFiniteBarrierDecayExplanationAt
          framework.higherSelection) :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.established_comparison_realizes_both_mechanistic_decay_explanations
      (framework
        |>.local_geiger_nuttall_result_establishes_shared_finite_barrier_decay
          result)

/-!
Gamow's typed source relation distinguishes the lower and higher radial
applications while retaining their common rectangular matching and damped
outgoing-state calculations.
-/
def gamowFiniteBarrierDecayDerivationObtains
    (framework : AlphaDecayFramework T) :
    GamowFiniteBarrierDecayDerivation -> Prop
  | .dampedOutgoingStateAndLowerRadialTransfer =>
      framework.ClassicalObstructionAndRejectedAlternative ∧
        framework.RectangularBarrierCalculation ∧
          framework.DampedOutgoingDecayCalculation ∧
            framework.RadialDecayCalculationAt framework.lowerSelection
  | .dampedOutgoingStateAndHigherRadialTransfer =>
      framework.ClassicalObstructionAndRejectedAlternative ∧
        framework.RectangularBarrierCalculation ∧
          framework.DampedOutgoingDecayCalculation ∧
            framework.PotentialBarrierSetupAt framework.higherSelection ∧
              framework.RadialDecayCalculationAt framework.higherSelection

/-- Gamow's raw source contracts construct both shared one-decay routes. -/
theorem gamow_source_inputs_make_both_shared_decay_routes_applicable
    (framework : AlphaDecayFramework T)
    (setup : framework.ClassicalObstructionAndRejectedAlternative)
    (rectangularCalculation : framework.RectangularBarrierCalculation)
    (dampedCalculation : framework.DampedOutgoingDecayCalculation)
    (higherSetup :
      framework.PotentialBarrierSetupAt framework.higherSelection)
    (lowerRadialCalculation :
      framework.RadialDecayCalculationAt framework.lowerSelection)
    (higherRadialCalculation :
      framework.RadialDecayCalculationAt framework.higherSelection) :
    (framework.toFiniteBarrierMetastableDecayContext
      |>.FiniteBarrierDecayRouteApplicableAt
        framework.finiteBarrierDecayModel framework.lowerSelection) ∧
      (framework.toFiniteBarrierMetastableDecayContext
        |>.FiniteBarrierDecayRouteApplicableAt
          framework.finiteBarrierDecayModel framework.higherSelection) := by
  have penetration :=
    framework.finite_barrier_wave_matching_establishes_nonzero_attenuated_penetration
      setup rectangularCalculation
  have damped :=
    framework.outgoing_flux_and_damping_establish_a_positive_decay_constant
      penetration dampedCalculation
  have lowerRadial :=
    framework.radial_barrier_integral_establishes_alpha_decay
      damped framework.lowerSelection setup.1 lowerRadialCalculation
  have higherRadial :=
    framework.radial_barrier_integral_establishes_alpha_decay
      damped framework.higherSelection higherSetup higherRadialCalculation
  exact
    ⟨framework.local_radial_decay_makes_shared_route_applicable
        framework.lowerSelection lowerRadial,
      framework.local_radial_decay_makes_shared_route_applicable
        framework.higherSelection higherRadial⟩

/--
Gamow's source-stage barrier calculation realizes both selected mechanistic
decay explanations before the Geiger-Nuttall comparison is formed. The route
executes rectangular wave matching, outgoing-state damping, and the two radial
barrier transfers. It imports neither the later energy-rate comparison nor an
objective-chance classification.

Primary-source anchors: journal pp. 204-209 for the finite barrier,
attenuated nonzero penetration, and damped outgoing state; pp. 209-211 for
the two selected radial barrier transfers and positive spontaneous alpha
decay rates.
-/
theorem gamow_source_inputs_realize_both_mechanistic_decay_explanations
    (framework : AlphaDecayFramework T)
    (setup : framework.ClassicalObstructionAndRejectedAlternative)
    (rectangularCalculation : framework.RectangularBarrierCalculation)
    (dampedCalculation : framework.DampedOutgoingDecayCalculation)
    (higherSetup :
      framework.PotentialBarrierSetupAt framework.higherSelection)
    (lowerRadialCalculation :
      framework.RadialDecayCalculationAt framework.lowerSelection)
    (higherRadialCalculation :
      framework.RadialDecayCalculationAt framework.higherSelection) :
    (framework.finiteBarrierDecayModel
      |>.DirectMechanisticFiniteBarrierDecayExplanationAt
        framework.lowerSelection) ∧
      (framework.finiteBarrierDecayModel
        |>.DirectMechanisticFiniteBarrierDecayExplanationAt
          framework.higherSelection) := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have routes :=
    framework.gamow_source_inputs_make_both_shared_decay_routes_applicable
      setup rectangularCalculation dampedCalculation higherSetup
        lowerRadialCalculation higherRadialCalculation
  exact
    ⟨shared.applicable_decay_route_realizes_mechanistic_explanation
        framework.finiteBarrierDecayModel framework.lowerSelection routes.1,
      shared.applicable_decay_route_realizes_mechanistic_explanation
        framework.finiteBarrierDecayModel framework.higherSelection
          routes.2⟩

/-!
Gamow's raw barrier calculations realize both source-sensitive mechanisms.
The lower and higher radial applications remain distinct derivations, and
neither theorem consumes the Geiger-Nuttall comparison, objective-chance
semantics, an established shared decay, or the ordinary mechanism.
-/
theorem
    damped_outgoing_radial_transfers_realize_both_source_mechanistic_decay_explanations
    (framework : AlphaDecayFramework T)
    (setup : framework.ClassicalObstructionAndRejectedAlternative)
    (rectangularCalculation : framework.RectangularBarrierCalculation)
    (dampedCalculation : framework.DampedOutgoingDecayCalculation)
    (higherSetup :
      framework.PotentialBarrierSetupAt framework.higherSelection)
    (lowerRadialCalculation :
      framework.RadialDecayCalculationAt framework.lowerSelection)
    (higherRadialCalculation :
      framework.RadialDecayCalculationAt framework.higherSelection) :
    (framework.finiteBarrierDecayModel
      |>.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
        framework.lowerSelection
          .dampedOutgoingStateAndLowerRadialTransfer
            framework.gamowFiniteBarrierDecayDerivationObtains) ∧
      (framework.finiteBarrierDecayModel
        |>.DirectSourceMechanisticFiniteBarrierDecayExplanationAt
          framework.higherSelection
            .dampedOutgoingStateAndHigherRadialTransfer
              framework.gamowFiniteBarrierDecayDerivationObtains) := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have routes :=
    framework.gamow_source_inputs_make_both_shared_decay_routes_applicable
      setup rectangularCalculation dampedCalculation higherSetup
        lowerRadialCalculation higherRadialCalculation
  have lowerSource :
      framework.gamowFiniteBarrierDecayDerivationObtains
        .dampedOutgoingStateAndLowerRadialTransfer :=
    ⟨setup, rectangularCalculation, dampedCalculation,
      lowerRadialCalculation⟩
  have higherSource :
      framework.gamowFiniteBarrierDecayDerivationObtains
        .dampedOutgoingStateAndHigherRadialTransfer :=
    ⟨setup, rectangularCalculation, dampedCalculation, higherSetup,
      higherRadialCalculation⟩
  exact
    ⟨shared
        |>.source_derivation_and_applicable_decay_route_realize_source_mechanistic_explanation
          framework.finiteBarrierDecayModel framework.lowerSelection
            .dampedOutgoingStateAndLowerRadialTransfer
              framework.gamowFiniteBarrierDecayDerivationObtains
                lowerSource routes.1,
      shared
        |>.source_derivation_and_applicable_decay_route_realize_source_mechanistic_explanation
          framework.finiteBarrierDecayModel framework.higherSelection
            .dampedOutgoingStateAndHigherRadialTransfer
              framework.gamowFiniteBarrierDecayDerivationObtains
                higherSource routes.2⟩

/--
Journal pp. 205-209 establish the classically forbidden finite barrier,
attenuated nonzero penetration, outgoing-wave damping, and positive decay
constant. Pages 210-212 transfer that route to two selected radial waves and,
under the comparable-family approximation, relate higher energy to greater
penetration and faster decay. Thus the source route realizes every physical
relation in the shared comparison without promoting the approximate
Geiger-Nuttall formula to an exact law.
-/
theorem local_geiger_nuttall_result_exhibits_nonvacuous_shared_decay
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    framework.finiteBarrierDecayModel
      |>.NonvacuousFiniteBarrierMetastableDecayComparisonAt :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.established_comparison_exhibits_nonvacuous_finite_barrier_decay
      (framework
        |>.local_geiger_nuttall_result_establishes_shared_finite_barrier_decay
          result)

/--
Gamow's finite barrier supports survival and escape. His paper does not
classify the nuclear state as ontically complete or incomplete.
-/
theorem gamow_decay_realizes_physical_probability_branching
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    (framework.finiteBarrierDecayModel.toMetastableDecayProbabilityDescription
      |>.PredictivelyBranchesAt
        framework.finiteBarrierDecayModel
          framework.finiteBarrierDecayModel.lowerEnergySelection) ∧
      (framework.finiteBarrierDecayModel.toMetastableDecayPossibilityContext
        |>.PhysicallyBranchesAt
          framework.finiteBarrierDecayModel.lowerEnergySelection) := by
  exact
    (framework.finiteBarrierDecayModel
      |>.nonvacuous_decay_realizes_sound_physical_branching
        framework.finiteBarrierDecayModel.lowerEnergySelection
          (framework
            |>.local_geiger_nuttall_result_exhibits_nonvacuous_shared_decay
              result).1).2

/-
Source: journal pp. 205-211, especially the nonzero transition probability in
Section 2 and the decay-constant calculation around equation (5) and the
radial decay formula. The bridge classifies those selected positive rates as
objective chances only together with Gamow's spontaneous-emission output.
-/
theorem local_geiger_nuttall_result_realizes_both_objective_decay_chances
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison) :
    framework.toObjectiveChanceContext.objectiveChance
        framework.lowerSelection framework.lowerExteriorChannel
          framework.lowerDecayRate framework.comparisonRegime ∧
      framework.toObjectiveChanceContext.objectiveChance
        framework.higherSelection framework.higherExteriorChannel
          framework.higherDecayRate framework.comparisonRegime := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have decays :=
    shared.established_comparison_exposes_both_decay_results
      (framework
        |>.local_geiger_nuttall_result_establishes_shared_finite_barrier_decay
          result)
  constructor
  · apply shared.established_decay_with_objective_chance_semantics_realizes_chance
      framework.lowerSelection framework.toObjectiveChanceContext
        framework.lowerSelection decays.1
    intro probability obtained positive spontaneous
    exact ⟨rfl, rfl, rfl, probability, obtained, positive, spontaneous⟩
  · apply shared.established_decay_with_objective_chance_semantics_realizes_chance
      framework.higherSelection framework.toObjectiveChanceContext
        framework.higherSelection decays.2
    intro probability obtained positive spontaneous
    exact ⟨rfl, rfl, rfl, probability, obtained, positive, spontaneous⟩

theorem shared_decay_establishes_theory_model_grounding
    (framework : AlphaDecayFramework T)
    (lowerSetup :
      framework.PotentialBarrierSetupAt framework.lowerSelection)
    (higherSetup :
      framework.PotentialBarrierSetupAt framework.higherSelection)
    (comparable :
      framework.nuclearPotentialProfilesComparableAt
        framework.lowerSystem framework.lowerBarrier
          framework.higherSystem framework.higherBarrier
            framework.comparisonRegime)
    (ordered :
      framework.higherAlphaEnergyThan
        framework.higherEnergy framework.lowerEnergy)
    (theoryUse :
      framework.theoryUsesSelectedDecayComparisonAt
        .waveMechanicalAlphaDecay
          framework.lowerSystem framework.lowerInteriorState
            framework.lowerExteriorChannel framework.lowerBarrier
              framework.lowerEnergy framework.lowerRadialWave
                framework.lowerDecayRate
                framework.higherSystem framework.higherInteriorState
                  framework.higherExteriorChannel framework.higherBarrier
                    framework.higherEnergy framework.higherRadialWave
                      framework.higherDecayRate
                      framework.comparisonRegime)
    (worldRepresentation :
      framework.selectedDecayComparisonRepresentsWorldAt
        framework.lowerSystem framework.lowerInteriorState
          framework.lowerExteriorChannel framework.lowerBarrier
            framework.lowerEnergy framework.lowerRadialWave
              framework.lowerDecayRate
              framework.higherSystem framework.higherInteriorState
                framework.higherExteriorChannel framework.higherBarrier
                  framework.higherEnergy framework.higherRadialWave
                    framework.higherDecayRate
                    framework.comparisonRegime .radioactiveNuclearFamily)
    (theoryTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .waveMechanicalAlphaDecay
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerRadialWave
                    framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherRadialWave
                          framework.higherDecayRate
                          framework.comparisonRegime claim)
    (worldTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.worldRealizesSharedClaimAt
            .radioactiveNuclearFamily
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerRadialWave
                    framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherRadialWave
                          framework.higherDecayRate
                          framework.comparisonRegime claim) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.TheoryModelGroundingAt
        framework.toFiniteBarrierMetastableDecayInterpretation
          .waveMechanicalAlphaDecay .radioactiveNuclearFamily
            framework.finiteBarrierDecayModel := by
  apply framework.toFiniteBarrierMetastableDecayContext
    |>.theory_model_inputs_establish_grounding
      framework.toFiniteBarrierMetastableDecayInterpretation
      .waveMechanicalAlphaDecay .radioactiveNuclearFamily
      framework.finiteBarrierDecayModel
  · exact
      framework
        |>.potential_barrier_setups_realize_shared_selected_comparable_decay_setup
          lowerSetup higherSetup comparable ordered
  · exact ⟨rfl, rfl, theoryUse⟩
  · exact ⟨rfl, rfl, worldRepresentation⟩
  · exact theoryTransfer
  · exact worldTransfer

theorem local_result_establishes_grounded_shared_decay
    (framework : AlphaDecayFramework T)
    (result : framework.EstablishedGeigerNuttallComparison)
    (theoryUse :
      framework.theoryUsesSelectedDecayComparisonAt
        .waveMechanicalAlphaDecay
          framework.lowerSystem framework.lowerInteriorState
            framework.lowerExteriorChannel framework.lowerBarrier
              framework.lowerEnergy framework.lowerRadialWave
                framework.lowerDecayRate
                framework.higherSystem framework.higherInteriorState
                  framework.higherExteriorChannel framework.higherBarrier
                    framework.higherEnergy framework.higherRadialWave
                      framework.higherDecayRate
                      framework.comparisonRegime)
    (worldRepresentation :
      framework.selectedDecayComparisonRepresentsWorldAt
        framework.lowerSystem framework.lowerInteriorState
          framework.lowerExteriorChannel framework.lowerBarrier
            framework.lowerEnergy framework.lowerRadialWave
              framework.lowerDecayRate
              framework.higherSystem framework.higherInteriorState
                framework.higherExteriorChannel framework.higherBarrier
                  framework.higherEnergy framework.higherRadialWave
                    framework.higherDecayRate
                    framework.comparisonRegime .radioactiveNuclearFamily)
    (theoryTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .waveMechanicalAlphaDecay
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerRadialWave
                    framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherRadialWave
                          framework.higherDecayRate
                          framework.comparisonRegime claim)
    (worldTransfer :
      ∀ claim,
        (framework.toFiniteBarrierMetastableDecayContext
          |>.ClaimHoldsAt framework.finiteBarrierDecayModel claim) →
          framework.worldRealizesSharedClaimAt
            .radioactiveNuclearFamily
              framework.lowerSystem framework.lowerInteriorState
                framework.lowerExteriorChannel framework.lowerBarrier
                  framework.lowerEnergy framework.lowerRadialWave
                    framework.lowerDecayRate
                    framework.higherSystem framework.higherInteriorState
                      framework.higherExteriorChannel framework.higherBarrier
                        framework.higherEnergy framework.higherRadialWave
                          framework.higherDecayRate
                          framework.comparisonRegime claim) :
    framework.toFiniteBarrierMetastableDecayContext
      |>.TheoryModelGroundedFiniteBarrierMetastableDecayAt
        framework.toFiniteBarrierMetastableDecayInterpretation
          .waveMechanicalAlphaDecay .radioactiveNuclearFamily
            framework.finiteBarrierDecayModel := by
  let shared := framework.toFiniteBarrierMetastableDecayContext
  have established :=
    framework.local_geiger_nuttall_result_establishes_shared_finite_barrier_decay
      result
  exact
    shared.established_comparison_and_grounding_establish_grounded_result
      framework.toFiniteBarrierMetastableDecayInterpretation
        .waveMechanicalAlphaDecay .radioactiveNuclearFamily
          framework.finiteBarrierDecayModel
      established
      (framework.shared_decay_establishes_theory_model_grounding
        result.1.1 result.2.1.1 result.2.2.1 result.2.2.2.1
        theoryUse worldRepresentation theoryTransfer worldTransfer)

theorem grounded_gamow_decay_transfers_every_shared_claim
    (framework : AlphaDecayFramework T)
    (grounded :
      framework.toFiniteBarrierMetastableDecayContext
        |>.TheoryModelGroundedFiniteBarrierMetastableDecayAt
          framework.toFiniteBarrierMetastableDecayInterpretation
            .waveMechanicalAlphaDecay .radioactiveNuclearFamily
              framework.finiteBarrierDecayModel) :
    ∀ claim,
      (framework.toFiniteBarrierMetastableDecayContext
        |>.toTheoryModelContext
          framework.toFiniteBarrierMetastableDecayInterpretation
        |>.theoryEntails
          (FiniteBarrierMetastableDecayContext.theoryAt
            .waveMechanicalAlphaDecay
              framework.finiteBarrierDecayModel)
          claim ()) ∧
        (framework.toFiniteBarrierMetastableDecayContext
          |>.toTheoryModelContext
            framework.toFiniteBarrierMetastableDecayInterpretation
          |>.trueIn
            (FiniteBarrierMetastableDecayContext.worldAt
              .radioactiveNuclearFamily
                framework.finiteBarrierDecayModel)
            claim ()) :=
  framework.toFiniteBarrierMetastableDecayContext
    |>.grounded_decay_transfers_all_claims_to_theory_and_world
      framework.toFiniteBarrierMetastableDecayInterpretation grounded

namespace Countermodels

def gamowPositiveRateWithoutExponentialSurvival :=
  ExponentialMetastableSurvivalReadout.Countermodels.positiveRateWithoutExponentialSurvival

theorem a_positive_decay_constant_does_not_supply_the_survival_law :
    0 < gamowPositiveRateWithoutExponentialSurvival.decayRateValue ∧
      ¬gamowPositiveRateWithoutExponentialSurvival.PositiveExponentialSurvivalLawAt :=
  ExponentialMetastableSurvivalReadout.Countermodels.positive_decay_rate_does_not_supply_exponential_survival

structure ReducedForbiddenBarrierReadout where
  alphaEnergyValue : Real
  barrierHeightValue : Real
  barrierWidthValue : Real
  planckConstantValue : Real
  decayRateValue : Real
  imaginaryEnergyValue : Real

def ClassicallyForbiddenBarrierAt
    (readout : ReducedForbiddenBarrierReadout) : Prop :=
  0 < readout.alphaEnergyValue /\
    readout.alphaEnergyValue < readout.barrierHeightValue /\
      0 < readout.barrierWidthValue /\ 0 < readout.planckConstantValue

def ComplexEnergyDampingAt
    (readout : ReducedForbiddenBarrierReadout) : Prop :=
  0 < readout.decayRateValue /\
    readout.imaginaryEnergyValue =
      readout.planckConstantValue * readout.decayRateValue /
        (4 * Real.pi)

def forbiddenBarrierWithoutComplexEnergy : ReducedForbiddenBarrierReadout where
  alphaEnergyValue := 1
  barrierHeightValue := 2
  barrierWidthValue := 1
  planckConstantValue := 1
  decayRateValue := 1
  imaginaryEnergyValue := 0

structure ReducedGammaPreparationReadout where
  angularMomentumOrder : Nat
  interiorPotentialValue : Real
  effectivePotentialValue : Real
  higherAngularMomentumDampingValue : Real
  sWaveDampingValue : Real
  transitionEnergyGapValue : Real
  gammaEnergyValue : Real
  preparationTransitionRateValue : Real
  gammaEmissionRateValue : Real

def ExpectedTransitionGammaAssociationAt
    (readout : ReducedGammaPreparationReadout) : Prop :=
  0 < readout.angularMomentumOrder /\
    readout.interiorPotentialValue < readout.effectivePotentialValue /\
      0 < readout.higherAngularMomentumDampingValue /\
        readout.higherAngularMomentumDampingValue <
          readout.sWaveDampingValue /\
          0 < readout.transitionEnergyGapValue /\
            0 < readout.gammaEnergyValue

def GammaMechanismEstablishedAt
    (readout : ReducedGammaPreparationReadout) : Prop :=
  0 < readout.preparationTransitionRateValue /\
    readout.gammaEnergyValue = readout.transitionEnergyGapValue /\
      readout.gammaEmissionRateValue =
        readout.preparationTransitionRateValue

def expectedGammaAssociationWithoutMechanism :
    ReducedGammaPreparationReadout where
  angularMomentumOrder := 1
  interiorPotentialValue := 1
  effectivePotentialValue := 2
  higherAngularMomentumDampingValue := 1
  sWaveDampingValue := 2
  transitionEnergyGapValue := 2
  gammaEnergyValue := 1
  preparationTransitionRateValue := 0
  gammaEmissionRateValue := 0

structure ReducedGeigerNuttallReadout where
  lowerAlphaEnergyValue : Real
  higherAlphaEnergyValue : Real
  lowerDecayRateValue : Real
  higherDecayRateValue : Real
  logarithmBaseValue : Real
  logRateInterceptValue : Real
  logRateSlopeValue : Real

/-- Ordered emitted energies and positive decay constants are only setup. -/
def OrderedEnergiesAndPositiveRatesAt
    (readout : ReducedGeigerNuttallReadout) : Prop :=
  0 < readout.lowerAlphaEnergyValue ∧
    readout.lowerAlphaEnergyValue < readout.higherAlphaEnergyValue ∧
      0 < readout.lowerDecayRateValue ∧
        0 < readout.higherDecayRateValue

/-- Gamow's actual comparison requires increasing physical decay constants. -/
def IncreasingDecayRatesAt
    (readout : ReducedGeigerNuttallReadout) : Prop :=
  readout.lowerDecayRateValue < readout.higherDecayRateValue

def orderedEnergiesWithoutFasterDecay : ReducedGeigerNuttallReadout where
  lowerAlphaEnergyValue := 1
  higherAlphaEnergyValue := 2
  lowerDecayRateValue := 2
  higherDecayRateValue := 1
  logarithmBaseValue := 2
  logRateInterceptValue := 0
  logRateSlopeValue := 0

def QualitativeEnergyRateTrendAt
    (readout : ReducedGeigerNuttallReadout) : Prop :=
  0 < readout.lowerAlphaEnergyValue /\
    readout.lowerAlphaEnergyValue < readout.higherAlphaEnergyValue /\
      0 < readout.lowerDecayRateValue /\
        readout.lowerDecayRateValue < readout.higherDecayRateValue /\
          1 < readout.logarithmBaseValue

def ExactLogLinearLawAt
    (readout : ReducedGeigerNuttallReadout) : Prop :=
  Real.log readout.lowerDecayRateValue /
      Real.log readout.logarithmBaseValue =
        readout.logRateInterceptValue +
          readout.logRateSlopeValue * readout.lowerAlphaEnergyValue /\
    Real.log readout.higherDecayRateValue /
      Real.log readout.logarithmBaseValue =
        readout.logRateInterceptValue +
          readout.logRateSlopeValue * readout.higherAlphaEnergyValue

def qualitativeTrendWithoutExactLaw : ReducedGeigerNuttallReadout where
  lowerAlphaEnergyValue := 1
  higherAlphaEnergyValue := 2
  lowerDecayRateValue := 1
  higherDecayRateValue := 2
  logarithmBaseValue := 2
  logRateInterceptValue := 0
  logRateSlopeValue := 0

structure ReducedEquationSixModel where
  rate : Real
  prefactor : Real
  exponent : Real

def hasPositiveDecayRate
    (model : ReducedEquationSixModel) : Prop :=
  0 < model.rate

def retainsEquationSixExponentialShape
    (model : ReducedEquationSixModel) : Prop :=
  model.rate = model.prefactor * Real.exp (-model.exponent)

def wrongEquationSixRateModel : ReducedEquationSixModel :=
  { rate := 2
    prefactor := 1
    exponent := 0 }

structure ReducedEquationFiveModel where
  rate : Real
  prefactor : Real
  probabilityExponent : Real

def hasNamedDampedOutgoingCalculation
    (model : ReducedEquationFiveModel) : Prop :=
  0 < model.rate /\ 0 < model.prefactor /\ 0 ≤ model.probabilityExponent

def retainsEquationFiveSimpleDecayFormula
    (model : ReducedEquationFiveModel) : Prop :=
  model.rate = model.prefactor * Real.exp (-model.probabilityExponent)

def wrongNamedDampedOutgoingCalculation : ReducedEquationFiveModel :=
  { rate := 2
    prefactor := 1
    probabilityExponent := 0 }

theorem higher_angular_momentum_damping_does_not_supply_direct_escape
    (framework : AlphaDecayFramework T)
    (smallerDamping :
      framework.higherAngularMomentumHasSmallerDampingAt
        framework.higherAngularMomentum framework.lowerSystem
          framework.nuclearDecayRegime)
    (notDirect :
      ¬framework.directAlphaEscapeAt
        framework.higherAngularMomentum framework.lowerSystem
          framework.nuclearDecayRegime) :
    ¬(framework.higherAngularMomentumHasSmallerDampingAt
          framework.higherAngularMomentum framework.lowerSystem
            framework.nuclearDecayRegime ->
        framework.directAlphaEscapeAt
          framework.higherAngularMomentum framework.lowerSystem
            framework.nuclearDecayRegime) := by
  intro implication
  exact notDirect (implication smallerDamping)

theorem gamma_accompaniment_does_not_supply_transition_causation
    (framework : AlphaDecayFramework T)
    (accompanies :
      framework.gammaRadiationAccompaniesAlphaEmissionAt
        framework.lowerSystem framework.nuclearDecayRegime)
    (notCause :
      ¬framework.preparationTransitionMayCauseGammaRadiationAt
        framework.sWavePreparationTransition framework.lowerSystem
          framework.nuclearDecayRegime) :
    ¬(framework.gammaRadiationAccompaniesAlphaEmissionAt
          framework.lowerSystem framework.nuclearDecayRegime ->
        framework.preparationTransitionMayCauseGammaRadiationAt
          framework.sWavePreparationTransition framework.lowerSystem
            framework.nuclearDecayRegime) := by
  intro implication
  exact notCause (implication accompanies)

theorem a_classically_forbidden_barrier_does_not_supply_the_complex_energy_step :
    ClassicallyForbiddenBarrierAt forbiddenBarrierWithoutComplexEnergy /\
      ¬ComplexEnergyDampingAt forbiddenBarrierWithoutComplexEnergy := by
  constructor
  · norm_num [ClassicallyForbiddenBarrierAt,
      forbiddenBarrierWithoutComplexEnergy]
  · intro damping
    have imaginaryPart := damping.2
    have positiveImaginaryPart : 0 < (1 : Real) / (4 * Real.pi) := by
      positivity
    norm_num [forbiddenBarrierWithoutComplexEnergy] at imaginaryPart

theorem an_expected_transition_gamma_association_is_not_an_established_mechanism :
    ExpectedTransitionGammaAssociationAt
        expectedGammaAssociationWithoutMechanism /\
      ¬GammaMechanismEstablishedAt
        expectedGammaAssociationWithoutMechanism := by
  norm_num [ExpectedTransitionGammaAssociationAt,
    GammaMechanismEstablishedAt, expectedGammaAssociationWithoutMechanism]

theorem a_qualitative_energy_rate_trend_does_not_supply_an_exact_linear_law :
    QualitativeEnergyRateTrendAt qualitativeTrendWithoutExactLaw /\
      ¬ExactLogLinearLawAt qualitativeTrendWithoutExactLaw := by
  constructor
  · norm_num [QualitativeEnergyRateTrendAt, qualitativeTrendWithoutExactLaw]
  · intro exactLaw
    have logTwoPositive : 0 < Real.log (2 : Real) :=
      Real.log_pos (by norm_num)
    have logTwoNonzero : Real.log (2 : Real) ≠ 0 :=
      ne_of_gt logTwoPositive
    have higherLaw := exactLaw.2
    norm_num [qualitativeTrendWithoutExactLaw, logTwoNonzero] at higherLaw

/-- Energy ordering and positive rates do not supply the barrier mechanism. -/
theorem ordered_energies_and_positive_rates_do_not_force_faster_decay :
    OrderedEnergiesAndPositiveRatesAt orderedEnergiesWithoutFasterDecay ∧
      ¬IncreasingDecayRatesAt orderedEnergiesWithoutFasterDecay := by
  norm_num [OrderedEnergiesAndPositiveRatesAt, IncreasingDecayRatesAt,
    orderedEnergiesWithoutFasterDecay]

theorem positive_decay_rate_does_not_supply_equation_six_exponential_formula :
    hasPositiveDecayRate wrongEquationSixRateModel ∧
      ¬retainsEquationSixExponentialShape wrongEquationSixRateModel := by
  norm_num [hasPositiveDecayRate, retainsEquationSixExponentialShape,
    wrongEquationSixRateModel]

theorem named_damped_outgoing_calculation_does_not_supply_equation_five_formula :
    hasNamedDampedOutgoingCalculation wrongNamedDampedOutgoingCalculation ∧
      ¬retainsEquationFiveSimpleDecayFormula
        wrongNamedDampedOutgoingCalculation := by
  norm_num [hasNamedDampedOutgoingCalculation,
    retainsEquationFiveSimpleDecayFormula,
    wrongNamedDampedOutgoingCalculation]

end Countermodels

end AlphaDecayFramework

end PhysicsLogic.Papers.Gamow1928
