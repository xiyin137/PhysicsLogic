import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import PhysicsLogic.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false
open scoped BigOperators

/-!
Section 16 D-instanton content is represented here by explicit finite
non-perturbative formulae and residual checks.  The former source-claim package
layer for transseries, `c=1` ZZ instantons, type-IIB D(-1) instantons,
open+closed zero-mode gauge fixing, normalization extraction, and multi-instanton
IKKT reduction has been retired.  Full moduli-space integration, supermoduli
measures, and matrix-integral localization remain future theorem frontiers.
-/

/-- A three-sector truncation of the closed-string non-perturbative transseries. -/
structure DInstantonTransseriesTruncation where
  perturbativeSector : ComplexAmplitude
  oneInstantonSector : ComplexAmplitude
  higherInstantonSector : ComplexAmplitude

/-- The finite truncated amplitude `A_pert + A_1 + A_higher`. -/
def dInstantonTransseriesAmplitude
    (data : DInstantonTransseriesTruncation) : ComplexAmplitude :=
  data.perturbativeSector + data.oneInstantonSector + data.higherInstantonSector

/-- Subtracting the perturbative sector leaves precisely the displayed
non-perturbative sectors in the finite truncation. -/
theorem dInstantonTransseries_nonperturbative_part
    (data : DInstantonTransseriesTruncation) :
    dInstantonTransseriesAmplitude data - data.perturbativeSector =
      data.oneInstantonSector + data.higherInstantonSector := by
  simp [dInstantonTransseriesAmplitude]
  ring

/-- Dimensionless instanton action data used after choosing string units. -/
structure DInstantonSectorData where
  stringCoupling : DimensionlessCoupling
  instantonAction : DimensionlessCoefficient

/-- Semiclassical instanton weight `exp(-S/g_s)`. -/
noncomputable def dInstantonBoltzmannWeight
    (data : DInstantonSectorData) : ProbabilityWeight :=
  Real.exp (-(data.instantonAction / data.stringCoupling))

/-- Instanton weights are strictly positive for every real input. -/
theorem dInstantonBoltzmannWeight_pos (data : DInstantonSectorData) :
    0 < dInstantonBoltzmannWeight data := by
  exact Real.exp_pos _

/-- Additivity of the action gives multiplicativity of the semiclassical
instanton weights at fixed nonzero coupling. -/
theorem dInstantonBoltzmannWeight_mul_of_add_action
    {g action₁ action₂ : ℝ} (hg : g ≠ 0) :
    dInstantonBoltzmannWeight ⟨g, action₁ + action₂⟩ =
      dInstantonBoltzmannWeight ⟨g, action₁⟩ *
        dInstantonBoltzmannWeight ⟨g, action₂⟩ := by
  unfold dInstantonBoltzmannWeight
  rw [show -((action₁ + action₂) / g) =
      -(action₁ / g) + -(action₂ / g) by
    field_simp [hg]
    ring]
  rw [Real.exp_add]

/-- `c=1` ZZ-instanton action in the normalized finite model,
`S_ZZ = 1/(2 g_s)`. -/
noncomputable def cOneZzInstantonAction (gₛ : DimensionlessCoupling) : ℝ :=
  1 / (2 * gₛ)

/-- The ZZ-instanton action is positive at positive string coupling. -/
theorem cOneZzInstantonAction_pos {gₛ : DimensionlessCoupling}
    (hgₛ : 0 < gₛ) :
    0 < cOneZzInstantonAction gₛ := by
  unfold cOneZzInstantonAction
  positivity

/-- Leading ZZ sector weight obtained from the action. -/
noncomputable def cOneZzInstantonWeight
    (gₛ : DimensionlessCoupling) : ProbabilityWeight :=
  Real.exp (-(cOneZzInstantonAction gₛ))

/-- Type-IIB axio-dilaton `tau = tau1 + i tau2`. -/
def typeIIBAxioDilaton (tau1 tau2 : ℝ) : ComplexDimensionless :=
  (tau1 : ℂ) + (tau2 : ℂ) * Complex.I

/-- D(-1)-instanton action `-2 pi i tau`. -/
noncomputable def dMinusOneInstantonAction (tau1 tau2 : ℝ) :
    ComplexActionValue :=
  -2 * (Real.pi : ℂ) * Complex.I * typeIIBAxioDilaton tau1 tau2

/-- Anti-D(-1)-instanton action `2 pi i conjugate(tau)`. -/
noncomputable def antiDMinusOneInstantonAction (tau1 tau2 : ℝ) :
    ComplexActionValue :=
  2 * (Real.pi : ℂ) * Complex.I * star (typeIIBAxioDilaton tau1 tau2)

/-- The D(-1)-instanton action has real part `2 pi tau2` and imaginary part
`-2 pi tau1`. -/
theorem dMinusOneInstantonAction_components (tau1 tau2 : ℝ) :
    (dMinusOneInstantonAction tau1 tau2).re = 2 * Real.pi * tau2 ∧
      (dMinusOneInstantonAction tau1 tau2).im = -(2 * Real.pi * tau1) := by
  constructor
  · simp [dMinusOneInstantonAction, typeIIBAxioDilaton]
  · simp [dMinusOneInstantonAction, typeIIBAxioDilaton]

/-- The anti-instanton action has the same Euclidean real part and opposite
axion-dependent imaginary part in this convention. -/
theorem antiDMinusOneInstantonAction_components (tau1 tau2 : ℝ) :
    (antiDMinusOneInstantonAction tau1 tau2).re = 2 * Real.pi * tau2 ∧
      (antiDMinusOneInstantonAction tau1 tau2).im = 2 * Real.pi * tau1 := by
  constructor
  · simp [antiDMinusOneInstantonAction, typeIIBAxioDilaton]
  · simp [antiDMinusOneInstantonAction, typeIIBAxioDilaton]

/-- Positivity of the D(-1) Euclidean action follows from `tau2 > 0`. -/
theorem dMinusOneInstantonAction_realPart_pos {tau1 tau2 : ℝ}
    (h_tau2 : 0 < tau2) :
    0 < (dMinusOneInstantonAction tau1 tau2).re := by
  have h_components := dMinusOneInstantonAction_components tau1 tau2
  rw [h_components.1]
  positivity

/-- Zero-mode gauge-volume replacement for the singular Faddeev-Popov factor. -/
structure DInstantonZeroModeGaugeData where
  faddeevPopovIntegral : ℝ
  gaugeOrbitVolume : ℝ

/-- Gauge-fixed zero-mode measure after division by the gauge-orbit volume. -/
noncomputable def dInstantonZeroModeGaugeFixedMeasure
    (data : DInstantonZeroModeGaugeData) : ℝ :=
  data.faddeevPopovIntegral / data.gaugeOrbitVolume

/-- Multiplying the repaired measure by the nonzero gauge volume recovers the
original Faddeev-Popov integral. -/
theorem dInstantonZeroModeGaugeFixedMeasure_mul_volume
    (data : DInstantonZeroModeGaugeData)
    (h_volume : data.gaugeOrbitVolume ≠ 0) :
    dInstantonZeroModeGaugeFixedMeasure data * data.gaugeOrbitVolume =
      data.faddeevPopovIntegral := by
  unfold dInstantonZeroModeGaugeFixedMeasure
  field_simp [h_volume]

/-- Power-law normalization model for the single-instanton zero-mode measure. -/
noncomputable def singleDInstantonZeroModeNormalization
    (tau2 : ℝ) : ℝ :=
  1 / tau2 ^ 7

/-- The displayed zero-mode normalization is positive at positive `tau2`. -/
theorem singleDInstantonZeroModeNormalization_pos {tau2 : ℝ}
    (h_tau2 : 0 < tau2) :
    0 < singleDInstantonZeroModeNormalization tau2 := by
  unfold singleDInstantonZeroModeNormalization
  positivity

/-- Leading finite model for the type-IIB single-instanton `R^4` coefficient. -/
noncomputable def leadingSingleDInstantonRFourCoefficient
    (tau2 : ℝ) : ℝ :=
  4 * Real.pi * (1 / tau2 ^ 3)

/-- The leading `R^4` coefficient is positive at positive `tau2`. -/
theorem leadingSingleDInstantonRFourCoefficient_pos {tau2 : ℝ}
    (h_tau2 : 0 < tau2) :
    0 < leadingSingleDInstantonRFourCoefficient tau2 := by
  unfold leadingSingleDInstantonRFourCoefficient
  positivity

/-- Chan-Paton matrix zero-mode count for a stack of `k` D-instantons. -/
def chanPatonMatrixZeroModeCount (k : ℕ) : ℕ :=
  k * k

/-- Positive instanton number gives a positive Chan-Paton matrix mode count. -/
theorem chanPatonMatrixZeroModeCount_pos {k : ℕ} (hk : 0 < k) :
    0 < chanPatonMatrixZeroModeCount k := by
  unfold chanPatonMatrixZeroModeCount
  exact Nat.mul_pos hk hk

/-- A finite positive-term proxy for the IKKT divisor/localization sum. -/
noncomputable def ikktPositiveTermSum (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sum
    (fun d => if d = 0 then (0 : ℝ) else 1 / ((d : ℝ) ^ 2))

/-- Every term in the finite IKKT proxy sum is nonnegative, hence the whole
truncation is nonnegative. -/
theorem ikktPositiveTermSum_nonneg (k : ℕ) :
    0 ≤ ikktPositiveTermSum k := by
  unfold ikktPositiveTermSum
  exact Finset.sum_nonneg (by
    intro d _hd
    by_cases h_zero : d = 0
    · simp [h_zero]
    · have h_cast : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h_zero
      simp [h_zero])

end PhysicsLogic.StringTheory
