import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Massless Plane-Wave Scalar Example

This file proves a one-dimensional slice of the massless Klein-Gordon
calculation for the left-moving plane wave
`φ(t,x) = sin(k (x - t))`.  Unlike the affine scalar example, the cancellation
uses actual trigonometric derivative theorems from Mathlib.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.MasslessPlaneWaveScalar

noncomputable section

/-- Left-moving massless plane wave in a `t,x` slice. -/
def leftMovingWave (k t x : ℝ) : ℝ :=
  Real.sin (k * (x - t))

private theorem sin_phase_time_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.sin (k * (x - τ)))
      (-k * Real.cos (k * (x - t))) t := by
  have hphase : HasDerivAt (fun τ : ℝ => k * (x - τ)) (-k) t := by
    have hx : HasDerivAt (fun _τ : ℝ => x) 0 t := hasDerivAt_const t x
    have hid : HasDerivAt (fun τ : ℝ => τ) 1 t := hasDerivAt_id t
    have hsub := hx.sub hid
    convert hsub.const_mul k using 1
    ring
  simpa [mul_comm, mul_left_comm, mul_assoc]
    using (Real.hasDerivAt_sin (k * (x - t))).comp t hphase

/-- First time derivative of the left-moving wave. -/
theorem leftMovingWave_time_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun τ : ℝ => leftMovingWave k τ x)
      (-k * Real.cos (k * (x - t))) t := by
  simpa [leftMovingWave] using sin_phase_time_hasDerivAt k t x

private theorem cos_phase_time_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.cos (k * (x - τ)))
      (k * Real.sin (k * (x - t))) t := by
  have hphase : HasDerivAt (fun τ : ℝ => k * (x - τ)) (-k) t := by
    have hx : HasDerivAt (fun _τ : ℝ => x) 0 t := hasDerivAt_const t x
    have hid : HasDerivAt (fun τ : ℝ => τ) 1 t := hasDerivAt_id t
    have hsub := hx.sub hid
    convert hsub.const_mul k using 1
    ring
  have hcos := (Real.hasDerivAt_cos (k * (x - t))).comp t hphase
  convert hcos using 1
  ring

/-- Second time derivative of the left-moving wave. -/
theorem leftMovingWave_timeSecond_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun τ : ℝ => -k * Real.cos (k * (x - τ)))
      (-(k ^ 2) * Real.sin (k * (x - t))) t := by
  have h := (cos_phase_time_hasDerivAt k t x).const_mul (-k)
  convert h using 1
  ring

private theorem sin_phase_space_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (k * (y - t)))
      (k * Real.cos (k * (x - t))) x := by
  have hphase : HasDerivAt (fun y : ℝ => k * (y - t)) k x := by
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have ht : HasDerivAt (fun _y : ℝ => t) 0 x := hasDerivAt_const x t
    have hsub := hid.sub ht
    convert hsub.const_mul k using 1
    ring
  simpa [mul_comm, mul_left_comm, mul_assoc]
    using (Real.hasDerivAt_sin (k * (x - t))).comp x hphase

/-- First spatial derivative of the left-moving wave. -/
theorem leftMovingWave_space_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun y : ℝ => leftMovingWave k t y)
      (k * Real.cos (k * (x - t))) x := by
  simpa [leftMovingWave] using sin_phase_space_hasDerivAt k t x

private theorem cos_phase_space_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (k * (y - t)))
      (-k * Real.sin (k * (x - t))) x := by
  have hphase : HasDerivAt (fun y : ℝ => k * (y - t)) k x := by
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have ht : HasDerivAt (fun _y : ℝ => t) 0 x := hasDerivAt_const x t
    have hsub := hid.sub ht
    convert hsub.const_mul k using 1
    ring
  have hcos := (Real.hasDerivAt_cos (k * (x - t))).comp x hphase
  convert hcos using 1
  ring

/-- Second spatial derivative of the left-moving wave. -/
theorem leftMovingWave_spaceSecond_hasDerivAt (k t x : ℝ) :
    HasDerivAt (fun y : ℝ => k * Real.cos (k * (y - t)))
      (-(k ^ 2) * Real.sin (k * (x - t))) x := by
  have h := (cos_phase_space_hasDerivAt k t x).const_mul k
  convert h using 1
  ring

/-- The flat massless wave-operator residual `-∂ₜ²φ + ∂ₓ²φ`. -/
def masslessWaveResidual (timeSecond spaceSecond : ℝ) : ℝ :=
  -timeSecond + spaceSecond

/-- The left-moving plane wave solves the massless wave equation in this
one-dimensional spatial slice. -/
theorem leftMovingWave_solves_massless_wave_equation (k t x : ℝ) :
    HasDerivAt (fun τ : ℝ => -k * Real.cos (k * (x - τ)))
        (-(k ^ 2) * Real.sin (k * (x - t))) t ∧
      HasDerivAt (fun y : ℝ => k * Real.cos (k * (y - t)))
        (-(k ^ 2) * Real.sin (k * (x - t))) x ∧
      masslessWaveResidual
        (-(k ^ 2) * Real.sin (k * (x - t)))
        (-(k ^ 2) * Real.sin (k * (x - t))) = 0 := by
  refine ⟨leftMovingWave_timeSecond_hasDerivAt k t x,
    leftMovingWave_spaceSecond_hasDerivAt k t x, ?_⟩
  unfold masslessWaveResidual
  ring

end

end PhysicsLogic.Examples.MasslessPlaneWaveScalar
