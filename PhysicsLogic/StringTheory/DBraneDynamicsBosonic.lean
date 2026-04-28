import PhysicsLogic.StringTheory.Conventions
import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
# Bosonic D-Brane Dynamics

Section 13 is no longer represented by source-claim packages.  This file keeps
the finite algebraic substrate that can be checked directly in Lean: open/closed
worldsheet dimension bookkeeping, normalization consequences, disc tachyon and
Chan-Paton formulas, D-brane effective-action identities, graviton-dilaton
exchange simplification, and the `c = 1` ZZ/FZZT energy relations.

Full moduli-space integration, boundary CFT crossing, tachyon condensation,
derivative corrections to DBI, and matrix-model long-string duality remain
future theorem frontiers.
-/

/-- Real dimension of the bosonic open+closed moduli space
`M_{h,n;b,m}` from Section 13.1.  Integer arguments make plumbing identities
literal algebra rather than partial subtraction on natural numbers. -/
def openClosedBosonicModuliDimension
    (genus boundaries closedPunctures openPunctures : ℤ) : ℤ :=
  6 * genus - 6 + 3 * boundaries + 2 * closedPunctures + openPunctures

/-- Open-string plumbing adds one gluing modulus to the sum of the two
component moduli dimensions. -/
theorem openClosedBosonicModuliDimension_open_plumbing
    (h1 h2 b1 b2 n1 n2 m1 m2 : ℤ) :
    openClosedBosonicModuliDimension (h1 + h2) (b1 + b2 - 1)
        (n1 + n2) (m1 + m2 - 2) =
      openClosedBosonicModuliDimension h1 b1 n1 m1 +
        openClosedBosonicModuliDimension h2 b2 n2 m2 + 1 := by
  unfold openClosedBosonicModuliDimension
  ring

/-- Pinching an internal open-string strip trades one boundary for two open
punctures and leaves one plumbing modulus. -/
theorem openClosedBosonicModuliDimension_open_loop_pinching
    (genus boundaries closedPunctures openPunctures : ℤ) :
    openClosedBosonicModuliDimension genus boundaries closedPunctures
        openPunctures =
      openClosedBosonicModuliDimension genus (boundaries - 1) closedPunctures
        (openPunctures + 2) + 1 := by
  unfold openClosedBosonicModuliDimension
  ring

/-- Open-string one-particle normalization constant `K_o = -1/alpha'`. -/
noncomputable def openStringNormalizationKo (alphaPrime : ℝ) : ℝ :=
  -(1 / alphaPrime)

/-- The Section 13.1 normalization choice recovers the unit residue factor
`-1` after multiplying by `alpha'`. -/
theorem openStringNormalizationKo_mul_alphaPrime {alphaPrime : ℝ}
    (h_alpha : alphaPrime ≠ 0) :
    openStringNormalizationKo alphaPrime * alphaPrime = -1 := by
  unfold openStringNormalizationKo
  field_simp [h_alpha]

/-- Reduced disc three-open-tachyon amplitude
`A_3 = -2 g_o / alpha'`. -/
noncomputable def discThreeOpenTachyonReducedAmplitude
    (alphaPrime openCoupling : ℝ) : ℝ :=
  -(2 * openCoupling / alphaPrime)

/-- The displayed disc three-tachyon amplitude has numerator `-2 g_o`. -/
theorem discThreeOpenTachyonReducedAmplitude_mul_alphaPrime
    {alphaPrime openCoupling : ℝ} (h_alpha : alphaPrime ≠ 0) :
    discThreeOpenTachyonReducedAmplitude alphaPrime openCoupling *
        alphaPrime =
      -2 * openCoupling := by
  unfold discThreeOpenTachyonReducedAmplitude
  field_simp [h_alpha]

/-- Cubic tachyon potential term in the low-energy disc effective action. -/
noncomputable def openTachyonCubicPotentialTerm
    (alphaPrime openCoupling tachyonField : ℝ) : ℝ :=
  -(openCoupling / (3 * alphaPrime)) * tachyonField ^ (3 : ℕ)

/-- At unit field value, the cubic potential coefficient is the three-point
amplitude divided by the `3!` symmetry factor. -/
theorem openTachyonCubicPotentialTerm_unit_field
    {alphaPrime openCoupling : ℝ} (h_alpha : alphaPrime ≠ 0) :
    openTachyonCubicPotentialTerm alphaPrime openCoupling 1 =
      discThreeOpenTachyonReducedAmplitude alphaPrime openCoupling / 6 := by
  unfold openTachyonCubicPotentialTerm discThreeOpenTachyonReducedAmplitude
  field_simp [h_alpha]
  ring

/-- Chan-Paton matrix mode count for a stack of coincident bosonic D-branes. -/
def chanPatonMatrixModeCount (stackSize : ℕ) : ℕ :=
  stackSize * stackSize

/-- A nonempty stack has a positive Chan-Paton matrix sector. -/
theorem chanPatonMatrixModeCount_pos {stackSize : ℕ}
    (h_stack : 0 < stackSize) :
    0 < chanPatonMatrixModeCount stackSize := by
  unfold chanPatonMatrixModeCount
  exact Nat.mul_pos h_stack h_stack

/-- Massless oscillator multiplicity in the closed bosonic cylinder channel. -/
def bosonicClosedMasslessMultiplicity (spacetimeDimension : ℕ) : ℕ :=
  spacetimeDimension - 2

/-- Bosonic D-brane tension formula from the open-string coupling convention. -/
theorem bosonicDbraneTensionFromOpen_denominator_recovery
    {alphaPrime openCoupling : ℝ}
    (h_alpha : alphaPrime ≠ 0) (h_open : openCoupling ≠ 0) :
    bosonicDbraneTensionFromOpen alphaPrime openCoupling *
        (2 * Real.pi ^ (2 : ℕ) * alphaPrime * openCoupling ^ (2 : ℕ)) =
      1 := by
  unfold bosonicDbraneTensionFromOpen
  have h_pi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [h_alpha, h_open, h_pi_ne]

/-- T-dual radius `R' = alpha' / R`. -/
noncomputable def tDualRadius (alphaPrime radius : ℝ) : ℝ :=
  alphaPrime / radius

/-- T-dual coupling `g_s' = sqrt(alpha') g_s / R`. -/
noncomputable def tDualStringCoupling
    (alphaPrime radius stringCoupling : ℝ) : ℝ :=
  Real.sqrt alphaPrime / radius * stringCoupling

/-- Circle factor in the sphere-amplitude normalization, up to the common
constant `2 pi`. -/
noncomputable def compactCircleAmplitudeNormalization
    (radius stringCoupling : ℝ) : ℝ :=
  2 * Real.pi * radius / stringCoupling ^ (2 : ℕ)

/-- T-duality preserves the compact-circle normalization factor
`V_R g_s^{-2}`. -/
theorem tDual_circle_normalization_preserved
    {alphaPrime radius stringCoupling : ℝ}
    (h_alpha : 0 < alphaPrime) (h_radius : radius ≠ 0)
    (h_string : stringCoupling ≠ 0) :
    compactCircleAmplitudeNormalization
        (tDualRadius alphaPrime radius)
        (tDualStringCoupling alphaPrime radius stringCoupling) =
      compactCircleAmplitudeNormalization radius stringCoupling := by
  unfold compactCircleAmplitudeNormalization tDualRadius tDualStringCoupling
  have h_sqrt_ne : Real.sqrt alphaPrime ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 h_alpha)
  have h_alpha_ne : alphaPrime ≠ 0 := ne_of_gt h_alpha
  field_simp [h_radius, h_string, h_sqrt_ne, h_alpha_ne]
  rw [Real.sq_sqrt (le_of_lt h_alpha)]

/-- Gauge-invariant worldvolume combination `B + 2 pi alpha' F`. -/
noncomputable def gaugeInvariantBPlusF
    (alphaPrime bFieldPullback fieldStrength : ℝ) : ℝ :=
  bFieldPullback + 2 * Real.pi * alphaPrime * fieldStrength

/-- The compensating `B`-field/worldvolume-gauge transformation leaves
`B + 2 pi alpha' F` unchanged. -/
theorem gaugeInvariantBPlusF_shift
    {alphaPrime bFieldPullback fieldStrength lambda : ℝ}
    (h_alpha : alphaPrime ≠ 0) :
    gaugeInvariantBPlusF alphaPrime (bFieldPullback + lambda)
        (fieldStrength - lambda / (2 * Real.pi * alphaPrime)) =
      gaugeInvariantBPlusF alphaPrime bFieldPullback fieldStrength := by
  unfold gaugeInvariantBPlusF
  have h_pi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [h_alpha, h_pi_ne]
  ring

/-- Born-Infeld square-root factor for the Section 13.4.2 D2 example. -/
noncomputable def d2BornInfeldFactor (alphaPrime fieldStrength12 : ℝ) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi * alphaPrime * fieldStrength12) ^ (2 : ℕ))

/-- T-dual D1 displacement slope induced by the D2 gauge field. -/
noncomputable def tDualGaugeDisplacementSlope
    (alphaPrime fieldStrength12 : ℝ) : ℝ :=
  -(2 * Real.pi * alphaPrime * fieldStrength12)

/-- The D2 Born-Infeld square root is the T-dual D1 tilt square root. -/
theorem d2BornInfeldFactor_eq_tdual_tilt
    (alphaPrime fieldStrength12 : ℝ) :
    d2BornInfeldFactor alphaPrime fieldStrength12 =
      Real.sqrt
        (1 + tDualGaugeDisplacementSlope alphaPrime fieldStrength12 ^ (2 : ℕ)) := by
  unfold d2BornInfeldFactor tDualGaugeDisplacementSlope
  apply congrArg Real.sqrt
  ring

/-- Dilaton contribution to the parallel Dp-brane massless exchange bracket. -/
noncomputable def bosonicDbraneDilatonExchangeCoefficient (p : ℝ) : ℝ :=
  6 * ((p - 11) / 12) ^ (2 : ℕ)

/-- Graviton contribution after contracting the brane stress tensor with the
de-Donder propagator trace structure. -/
noncomputable def bosonicDbraneGravitonExchangeCoefficient (p : ℝ) : ℝ :=
  (1 / 2) * (2 * (p + 1) - (p + 1) ^ (2 : ℕ) / 12)

/-- Total massless graviton+dilaton bracket in the Section 13.5 exchange
amplitude. -/
noncomputable def bosonicDbraneMasslessExchangeBracket (p : ℝ) : ℝ :=
  bosonicDbraneDilatonExchangeCoefficient p +
    bosonicDbraneGravitonExchangeCoefficient p

/-- The dilaton and graviton contractions simplify to the universal coefficient
`6`, matching the cylinder massless term. -/
theorem bosonicDbraneMasslessExchangeBracket_eq_six (p : ℝ) :
    bosonicDbraneMasslessExchangeBracket p = 6 := by
  unfold bosonicDbraneMasslessExchangeBracket
    bosonicDbraneDilatonExchangeCoefficient
    bosonicDbraneGravitonExchangeCoefficient
  ring

/-- `c = 1` ZZ-brane mass
`M_ZZ = 1 / (4 pi sqrt(alpha') g_s)`. -/
noncomputable def cOneZzBraneMass
    (alphaPrime stringCoupling : ℝ) : ℝ :=
  1 / (4 * Real.pi * Real.sqrt alphaPrime * stringCoupling)

/-- The displayed ZZ-brane mass recovers unit numerator after multiplication by
its denominator. -/
theorem cOneZzBraneMass_denominator_recovery
    {alphaPrime stringCoupling : ℝ}
    (h_alpha : 0 < alphaPrime) (h_string : stringCoupling ≠ 0) :
    cOneZzBraneMass alphaPrime stringCoupling *
        (4 * Real.pi * Real.sqrt alphaPrime * stringCoupling) = 1 := by
  unfold cOneZzBraneMass
  have h_sqrt_ne : Real.sqrt alphaPrime ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 h_alpha)
  have h_pi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [h_sqrt_ne, h_pi_ne, h_string]

/-- Positive string coupling and slope give positive ZZ-brane mass. -/
theorem cOneZzBraneMass_pos {alphaPrime stringCoupling : ℝ}
    (h_alpha : 0 < alphaPrime) (h_string : 0 < stringCoupling) :
    0 < cOneZzBraneMass alphaPrime stringCoupling := by
  unfold cOneZzBraneMass
  positivity

/-- Quadratic truncation of the rolling-tachyon energy
`E(lambda) = mu (1 - pi^2 lambda^2)`. -/
noncomputable def rollingTachyonEnergyQuadratic
    (fermiLevel lambda : ℝ) : ℝ :=
  fermiLevel * (1 - Real.pi ^ (2 : ℕ) * lambda ^ (2 : ℕ))

/-- The quadratic rolling-tachyon truncation lowers the energy by
`mu pi^2 lambda^2`. -/
theorem rollingTachyonEnergyQuadratic_drop
    (fermiLevel lambda : ℝ) :
    rollingTachyonEnergyQuadratic fermiLevel lambda - fermiLevel =
      -(fermiLevel * Real.pi ^ (2 : ℕ) * lambda ^ (2 : ℕ)) := by
  unfold rollingTachyonEnergyQuadratic
  ring

/-- Boundary-primary weight in the real-parameter FZZT diagonal strip spectrum. -/
noncomputable def fzztBoundaryPrimaryWeight (liouvilleMomentum : ℝ) : ℝ :=
  1 + liouvilleMomentum ^ (2 : ℕ)

/-- Real FZZT diagonal primaries have weight at least one, so no relevant
boundary deformation occurs in this real slice. -/
theorem fzztBoundaryPrimaryWeight_ge_one (liouvilleMomentum : ℝ) :
    1 ≤ fzztBoundaryPrimaryWeight liouvilleMomentum := by
  unfold fzztBoundaryPrimaryWeight
  nlinarith [sq_nonneg liouvilleMomentum]

/-- Fundamental-string tension in the same convention as the ZZ-FZZT length
comparison. -/
noncomputable def fundamentalStringTension (alphaPrime : ℝ) : ℝ :=
  1 / (2 * Real.pi * alphaPrime)

/-- Asymptotic separation between a real FZZT brane and the ZZ brane. -/
noncomputable def zzFzztSeparation (alphaPrime sParameter : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt alphaPrime * sParameter

/-- Mass-shell energy of the open string stretched between ZZ and FZZT(s). -/
noncomputable def zzFzztOpenStringEnergy
    (alphaPrime sParameter : ℝ) : ℝ :=
  sParameter / Real.sqrt alphaPrime

/-- For real positive `s`, the ZZ-FZZT energy is fundamental-string tension
times the displayed spatial separation. -/
theorem zzFzzt_energy_eq_tension_mul_length
    {alphaPrime sParameter : ℝ} (h_alpha : 0 < alphaPrime) :
    fundamentalStringTension alphaPrime *
        zzFzztSeparation alphaPrime sParameter =
      zzFzztOpenStringEnergy alphaPrime sParameter := by
  unfold fundamentalStringTension zzFzztSeparation zzFzztOpenStringEnergy
  have h_sqrt_ne : Real.sqrt alphaPrime ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 h_alpha)
  have h_alpha_ne : alphaPrime ≠ 0 := ne_of_gt h_alpha
  have h_pi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [h_sqrt_ne, h_alpha_ne, h_pi_ne]
  rw [Real.sq_sqrt (le_of_lt h_alpha)]

/-- Long-string renormalized energy in the `s -> infinity`,
`omega -> infinity` scaling window. -/
noncomputable def longStringRenormalizedEnergy
    (alphaPrime sParameter omega : ℝ) : ℝ :=
  omega - 2 * sParameter / Real.sqrt alphaPrime

/-- If the bare energy is written as the divergent leading term plus a finite
part, the long-string subtraction recovers that finite part. -/
theorem longStringRenormalizedEnergy_recovery
    {alphaPrime sParameter epsilon : ℝ} :
    longStringRenormalizedEnergy alphaPrime sParameter
        (2 * sParameter / Real.sqrt alphaPrime + epsilon) = epsilon := by
  unfold longStringRenormalizedEnergy
  ring

end PhysicsLogic.StringTheory
