import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

open PhysicsLogic.QFT.PathIntegral

set_option autoImplicit false

/-- Abstract worldsheet point with one chosen local coordinate chart.
    Physical content is encoded through reparameterization-invariant structures below. -/
structure WorldsheetPoint where
  τ : ℝ
  σ : ℝ

/-- Reparameterization data (diffeomorphism-level abstraction): map with two-sided inverse. -/
structure Reparametrization where
  map : WorldsheetPoint → WorldsheetPoint
  inv : WorldsheetPoint → WorldsheetPoint
  left_inv : ∀ p : WorldsheetPoint, inv (map p) = p
  right_inv : ∀ p : WorldsheetPoint, map (inv p) = p

abbrev Embedding (D : ℕ) := WorldsheetPoint → Fin D → ℝ
abbrev WorldsheetMetric := WorldsheetPoint → WorldsheetPoint → ℝ

/-- Reparameterized embedding `X ∘ ρ`. -/
def Embedding.reparametrize {D : ℕ} (X : Embedding D) (ρ : Reparametrization) : Embedding D :=
  fun p => X (ρ.map p)

/-- Pullback metric under a reparameterization map. -/
def WorldsheetMetric.pullback (h : WorldsheetMetric) (ρ : Reparametrization) : WorldsheetMetric :=
  fun p q => h (ρ.map p) (ρ.map q)

/-- Minimal Nambu-Goto action data with reparameterization invariance. -/
structure NambuGotoData (D : ℕ) where
  tension : TensionScale
  action : ComplexActionFunctional (Embedding D)
  reparam_invariant :
    ∀ (ρ : Reparametrization) (X : Embedding D),
      action.eval (Embedding.reparametrize X ρ) = action.eval X

/-- Minimal Polyakov action data with reparameterization invariance. -/
structure PolyakovData (D : ℕ) where
  inverseStringTension : StringSlope
  action : ComplexActionFunctional (WorldsheetMetric × Embedding D)
  reparam_invariant :
    ∀ (ρ : Reparametrization) (h : WorldsheetMetric) (X : Embedding D),
      action.eval (WorldsheetMetric.pullback h ρ, Embedding.reparametrize X ρ) =
        action.eval (h, X)

/-- On-shell equivalence relation between NG and Polyakov actions.
    For each embedding `X`, there exists a worldsheet metric `h` (an on-shell
    representative for that embedding) such that the two actions agree. -/
def NambuGotoPolyakovEquivalent {D : ℕ}
    (ng : NambuGotoData D) (poly : PolyakovData D) : Prop :=
  ∃ onShellMetric : WorldsheetMetric → Embedding D → Prop,
    ∀ (embedding : Embedding D),
      ∃ metric : WorldsheetMetric,
        onShellMetric metric embedding ∧
          ng.action.eval embedding = poly.action.eval (metric, embedding)

/-- Regge trajectory relation for rotating closed strings. -/
def ReggeTrajectory (tension : TensionScale) (energy : Energy) (spin : ScalingDimension) : Prop :=
  energy.value ^ (2 : ℕ) = 4 * Real.pi * tension.value * spin

/-- Energy of the folded rotating closed string with angular speed `ω`.

Section 2 evaluates the canonical Hamiltonian as `E = 2πT / ω` after the
stationarity condition sets the folded endpoint radius to `R = 1 / ω`. -/
noncomputable def foldedClosedStringEnergy
    (tension : TensionScale) (ω : ℝ) : Energy :=
  ⟨(2 * Real.pi * tension.value) / ω⟩

/-- Angular momentum of the folded rotating closed string:
`J = πT / ω^2`. -/
noncomputable def foldedClosedStringSpin
    (tension : TensionScale) (ω : ℝ) : ScalingDimension :=
  (Real.pi * tension.value) / (ω ^ (2 : ℕ))

/-- The folded rotating closed string satisfies the zero-intercept Regge law
`E^2 = 4πTJ` by substituting the canonical `E` and `J` formulas. -/
theorem foldedClosedString_reggeTrajectory
    (tension : TensionScale) (ω : ℝ) (hω : ω ≠ 0) :
    ReggeTrajectory tension
      (foldedClosedStringEnergy tension ω)
      (foldedClosedStringSpin tension ω) := by
  rw [ReggeTrajectory, foldedClosedStringEnergy, foldedClosedStringSpin]
  field_simp [hω]
  ring_nf

/-- Free-boson Virasoro `c` for `D` target-space coordinates. -/
def bosonicMatterC (D : ℕ) : ℤ :=
  (D : ℤ)

/-- Central charge of a fermionic `bc` ghost system with `b`-field conformal
weight `weight`: `c_bc = -2 (6 weight^2 - 6 weight + 1)`. -/
def bcGhostC (weight : ℤ) : ℤ :=
  -2 * (6 * weight ^ (2 : ℕ) - 6 * weight + 1)

/-- Total gauge-fixed bosonic-string central charge `c_total = D - 26`. -/
def bosonicTotalC (D : ℕ) : ℤ :=
  bosonicMatterC D + bcGhostC 2

/-- Data-level Weyl-anomaly cancellation in bosonic string quantization.

The record carries the matter and ghost central charges together with the
physical laws tying them to the free target-coordinate CFT and the gauge-fixed
`bc` ghost sector.  Criticality is the cancellation law, and the dimension
constraint below is derived from these fields. -/
structure BosonicWeylCriticalityData (D : ℕ) where
  matterCentralCharge : ℤ
  ghostCentralCharge : ℤ
  matterCentralCharge_eq_freeBosons :
    matterCentralCharge = bosonicMatterC D
  ghostCentralCharge_eq_bcGhosts :
    ghostCentralCharge = bcGhostC 2
  totalCentralCharge_cancels :
    matterCentralCharge + ghostCentralCharge = 0

/-- Vanishing of the explicit total central charge is equivalent to the
critical bosonic dimension. -/
theorem bosonicTotalCentralCharge_zero_iff_dimension_eq_26 (D : ℕ) :
    bosonicTotalC D = 0 ↔ D = 26 := by
  constructor
  · intro h
    simp [bosonicTotalC, bosonicMatterC, bcGhostC] at h
    omega
  · intro h
    subst h
    norm_num [bosonicTotalC, bosonicMatterC, bcGhostC]

/-- In bosonic quantization, central-charge cancellation with the `bc` ghost sector
forces the matter central charge to 26, hence `D = 26` for free bosons. -/
theorem BosonicWeylCriticalityData.dimension_eq_26
    {D : ℕ} (data : BosonicWeylCriticalityData D) : (D : ℤ) = 26 := by
  have h_total : bosonicTotalC D = 0 := by
    rw [bosonicTotalC, ← data.matterCentralCharge_eq_freeBosons,
      ← data.ghostCentralCharge_eq_bcGhosts]
    exact data.totalCentralCharge_cancels
  have h_dim : D = 26 :=
    (bosonicTotalCentralCharge_zero_iff_dimension_eq_26 D).mp h_total
  exact_mod_cast h_dim

/-- Weyl-anomaly cancellation condition for bosonic string quantization.
The anomaly coefficient is the explicit total central charge `D - 26`, so the
consistency condition is formula-level rather than a source-claim token. -/
def BosonicWeylAnomalyCancellation (D : ℕ) : Prop :=
  bosonicTotalC D = 0

end PhysicsLogic.StringTheory
