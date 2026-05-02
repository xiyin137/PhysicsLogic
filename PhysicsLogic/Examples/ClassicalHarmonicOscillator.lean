import PhysicsLogic.ClassicalMechanics.Hamiltonian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Classical Harmonic Oscillator

Concrete one-dimensional Hamiltonian mechanics for
`H(q,p) = p^2/(2m) + k q^2/2`.  This file is deliberately example-level:
it derives the partial derivatives, Hamilton equations for the sinusoidal
solution, and the conserved energy value from explicit formulas.
-/

namespace PhysicsLogic.Examples.ClassicalHarmonicOscillator

open PhysicsLogic.ClassicalMechanics

noncomputable section

/-- The scalar one-dimensional harmonic oscillator Hamiltonian. -/
def oscillatorHamiltonian (m k q p : ℝ) : ℝ :=
  p ^ 2 / (2 * m) + k * q ^ 2 / 2

/-- The same Hamiltonian as a one-coordinate `ClassicalMechanics.Hamiltonian`. -/
def phaseOscillatorHamiltonian (m k : ℝ) : Hamiltonian 1 :=
  fun q p _t => oscillatorHamiltonian m k (q 0) (p 0)

/-- The momentum derivative of the oscillator Hamiltonian is `p/m`. -/
theorem oscillatorHamiltonian_partial_p
    (m k q p : ℝ) (hm : m ≠ 0) :
    deriv (fun p' => oscillatorHamiltonian m k q p') p = p / m := by
  have h_deriv :
      HasDerivAt (fun p' => oscillatorHamiltonian m k q p') (p / m) p := by
    unfold oscillatorHamiltonian
    have h_square : HasDerivAt (fun p' : ℝ => p' ^ 2) (2 * p) p := by
      simpa using (hasDerivAt_id p).pow 2
    have h_kinetic :
        HasDerivAt (fun p' : ℝ => p' ^ 2 / (2 * m))
          ((2 * p) / (2 * m)) p := by
      simpa using h_square.div_const (2 * m)
    have h_potential :
        HasDerivAt (fun _ : ℝ => k * q ^ 2 / 2) 0 p := by
      simpa using hasDerivAt_const p (k * q ^ 2 / 2)
    have h_sum := h_kinetic.add h_potential
    convert h_sum using 1
    field_simp [hm]
    ring
  exact h_deriv.deriv

/-- The coordinate derivative of the oscillator Hamiltonian is `k q`. -/
theorem oscillatorHamiltonian_partial_q (m k q p : ℝ) :
    deriv (fun q' => oscillatorHamiltonian m k q' p) q = k * q := by
  have h_deriv :
      HasDerivAt (fun q' => oscillatorHamiltonian m k q' p) (k * q) q := by
    unfold oscillatorHamiltonian
    have h_kinetic :
        HasDerivAt (fun _ : ℝ => p ^ 2 / (2 * m)) 0 q := by
      simpa using hasDerivAt_const q (p ^ 2 / (2 * m))
    have h_square : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * q) q := by
      simpa using (hasDerivAt_id q).pow 2
    have h_potential :
        HasDerivAt (fun q' : ℝ => k * q' ^ 2 / 2) ((k * (2 * q)) / 2) q := by
      simpa using ((h_square.const_mul k).div_const 2)
    have h_sum := h_kinetic.add h_potential
    convert h_sum using 1
    ring
  exact h_deriv.deriv

/-- Scalar Hamilton equations for the one-dimensional oscillator. -/
structure SatisfiesOscillatorHamiltonEquations
    (m k : ℝ) (q p : ℝ → ℝ) : Prop where
  position_law : ∀ t, HasDerivAt q (p t / m) t
  momentum_law : ∀ t, HasDerivAt p (-k * q t) t

/-- Hamiltonian energy is locally conserved along any differentiable scalar
trajectory satisfying the oscillator Hamilton equations. -/
theorem oscillatorHamiltonian_energy_hasDerivAt_zero
    (m k : ℝ) (hm : m ≠ 0) (q p : ℝ → ℝ) (t : ℝ)
    (hq : HasDerivAt q (p t / m) t)
    (hp : HasDerivAt p (-k * q t) t) :
    HasDerivAt (fun s => oscillatorHamiltonian m k (q s) (p s)) 0 t := by
  unfold oscillatorHamiltonian
  have hkin :
      HasDerivAt (fun s => (p s) ^ 2 / (2 * m))
        ((2 * p t * (-k * q t)) / (2 * m)) t := by
    simpa using (hp.pow 2).div_const (2 * m)
  have hpot :
      HasDerivAt (fun s => k * (q s) ^ 2 / 2)
        ((k * (2 * q t * (p t / m))) / 2) t := by
    simpa using ((hq.pow 2).const_mul k).div_const 2
  have hsum := hkin.add hpot
  convert hsum using 1
  field_simp [hm]
  ring

/-- The standard sinusoidal oscillator position with amplitude coordinates
`A` and `B`. -/
def sinusoidalPosition (A B ω : ℝ) : ℝ → ℝ :=
  fun t => A * Real.cos (ω * t) + B * Real.sin (ω * t)

/-- The conjugate momentum `p = m qdot` for `sinusoidalPosition`. -/
def sinusoidalMomentum (m A B ω : ℝ) : ℝ → ℝ :=
  fun t => m * ω * (-A * Real.sin (ω * t) + B * Real.cos (ω * t))

private theorem cos_omega_hasDerivAt (ω t : ℝ) :
    HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  simpa [mul_comm, mul_left_comm, mul_assoc]
    using (Real.hasDerivAt_cos (ω * t)).comp t hlin

private theorem sin_omega_hasDerivAt (ω t : ℝ) :
    HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  simpa [mul_comm, mul_left_comm, mul_assoc]
    using (Real.hasDerivAt_sin (ω * t)).comp t hlin

/-- The derivative of the displayed sinusoidal position. -/
theorem sinusoidalPosition_hasDerivAt (A B ω t : ℝ) :
    HasDerivAt (sinusoidalPosition A B ω)
      (ω * (-A * Real.sin (ω * t) + B * Real.cos (ω * t))) t := by
  unfold sinusoidalPosition
  have hcos :
      HasDerivAt (fun s => Real.cos (ω * s))
        (-ω * Real.sin (ω * t)) t :=
    cos_omega_hasDerivAt ω t
  have hsin :
      HasDerivAt (fun s => Real.sin (ω * s))
        (ω * Real.cos (ω * t)) t :=
    sin_omega_hasDerivAt ω t
  have h := (hcos.const_mul A).add (hsin.const_mul B)
  convert h using 1
  ring

/-- The derivative of the displayed oscillator momentum. -/
theorem sinusoidalMomentum_hasDerivAt (m A B ω t : ℝ) :
    HasDerivAt (sinusoidalMomentum m A B ω)
      (-m * ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t))) t := by
  unfold sinusoidalMomentum
  have hsin := sin_omega_hasDerivAt ω t
  have hcos := cos_omega_hasDerivAt ω t
  have hinner :
      HasDerivAt
        (fun s => -A * Real.sin (ω * s) + B * Real.cos (ω * s))
        (-A * (ω * Real.cos (ω * t)) +
          B * (-ω * Real.sin (ω * t))) t := by
    exact (hsin.const_mul (-A)).add (hcos.const_mul B)
  have h := hinner.const_mul (m * ω)
  convert h using 1
  ring

/-- The sinusoidal position/momentum pair solves Hamilton's equations when
`k = mω^2`. -/
theorem sinusoidalSolution_satisfiesHamiltonEquations
    (m A B ω : ℝ) (hm : m ≠ 0) :
    SatisfiesOscillatorHamiltonEquations m (m * ω ^ 2)
      (sinusoidalPosition A B ω) (sinusoidalMomentum m A B ω) := by
  constructor
  · intro t
    convert sinusoidalPosition_hasDerivAt A B ω t using 1
    unfold sinusoidalMomentum
    field_simp [hm]
  · intro t
    convert sinusoidalMomentum_hasDerivAt m A B ω t using 1
    unfold sinusoidalPosition
    ring

/-- Along the exact sinusoidal solution, the oscillator energy reduces to the
amplitude constant `(mω²/2)(A²+B²)`. -/
theorem sinusoidalSolution_energy_eq_amplitude
    (m A B ω t : ℝ) (hm : m ≠ 0) :
    oscillatorHamiltonian m (m * ω ^ 2)
      (sinusoidalPosition A B ω t) (sinusoidalMomentum m A B ω t) =
        (m * ω ^ 2 / 2) * (A ^ 2 + B ^ 2) := by
  unfold oscillatorHamiltonian sinusoidalPosition sinusoidalMomentum
  field_simp [hm]
  ring_nf
  calc
    ω ^ 2 * A ^ 2 * Real.sin (ω * t) ^ 2 +
        ω ^ 2 * A ^ 2 * Real.cos (ω * t) ^ 2 +
        ω ^ 2 * Real.sin (ω * t) ^ 2 * B ^ 2 +
        ω ^ 2 * B ^ 2 * Real.cos (ω * t) ^ 2
        = ω ^ 2 * A ^ 2 *
            (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) +
          ω ^ 2 * B ^ 2 *
            (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by
          ring
    _ = ω ^ 2 * A ^ 2 + ω ^ 2 * B ^ 2 := by
      rw [Real.sin_sq_add_cos_sq (ω * t)]
      ring

/-- Energy conservation for the exact sinusoidal oscillator follows from the
derived Hamilton equations, not from an assumed conservation field. -/
theorem sinusoidalSolution_energy_hasDerivAt_zero
    (m A B ω t : ℝ) (hm : m ≠ 0) :
    HasDerivAt
      (fun s =>
        oscillatorHamiltonian m (m * ω ^ 2)
          (sinusoidalPosition A B ω s) (sinusoidalMomentum m A B ω s))
      0 t := by
  exact oscillatorHamiltonian_energy_hasDerivAt_zero
    m (m * ω ^ 2) hm
    (sinusoidalPosition A B ω) (sinusoidalMomentum m A B ω) t
    ((sinusoidalSolution_satisfiesHamiltonEquations m A B ω hm).position_law t)
    ((sinusoidalSolution_satisfiesHamiltonEquations m A B ω hm).momentum_law t)

end

end PhysicsLogic.Examples.ClassicalHarmonicOscillator
