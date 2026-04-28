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

/-- Minimal Nambu-Goto data package. -/
structure NambuGotoData (D : ℕ) where
  tension : TensionScale
  action : ComplexActionFunctional (Embedding D)
  reparam_invariant :
    ∀ (ρ : Reparametrization) (X : Embedding D),
      action.eval (Embedding.reparametrize X ρ) = action.eval X

/-- Minimal Polyakov data package. -/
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

/-- Section-02 canonical interface name for Nambu-Goto worldsheet data. -/
abbrev NambuGotoModel (D : ℕ) := NambuGotoData D

/-- Section-02 canonical interface name for Polyakov worldsheet data. -/
abbrev PolyakovModel (D : ℕ) := PolyakovData D

/-- Regge trajectory relation for rotating closed strings. -/
def ReggeTrajectory (tension : TensionScale) (energy : Energy) (spin : ScalingDimension) : Prop :=
  energy.value ^ (2 : ℕ) = 4 * Real.pi * tension.value * spin

/-- Section-02 canonical interface name for the rotating-string Regge law. -/
def ReggeTrajectoryLaw (tension : TensionScale) (energy : Energy) (spin : ScalingDimension) : Prop :=
  ReggeTrajectory tension energy spin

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

/-- Data-level Weyl-anomaly cancellation condition in bosonic string quantization. -/
structure BosonicWeylCriticalityData (D : ℕ) where
  matterCentralCharge : ℤ
  ghostCentralCharge : ℤ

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

/-- Bosonic Weyl-criticality package:
free-boson matter central charge, `bc` ghost central charge, and total anomaly
cancellation.  The critical dimension is then a theorem, not a hard-coded
constant or a hidden `Nonempty` witness. -/
def BosonicWeylCriticalityPackage {D : ℕ}
    (data : BosonicWeylCriticalityData D) : Prop :=
  data.matterCentralCharge = bosonicMatterC D ∧
  data.ghostCentralCharge = bcGhostC 2 ∧
  data.matterCentralCharge + data.ghostCentralCharge = 0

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
    {D : ℕ} (data : BosonicWeylCriticalityData D)
    (h_pkg : BosonicWeylCriticalityPackage data) : (D : ℤ) = 26 := by
  rcases h_pkg with ⟨h_matter_charge, h_ghost_charge, h_cancel⟩
  have h_total : bosonicTotalC D = 0 := by
    rw [bosonicTotalC, ← h_matter_charge, ← h_ghost_charge]
    exact h_cancel
  have h_dim : D = 26 :=
    (bosonicTotalCentralCharge_zero_iff_dimension_eq_26 D).mp h_total
  exact_mod_cast h_dim

/-- Weyl-anomaly cancellation package for bosonic string quantization.
The anomaly coefficient is the explicit total central charge `D - 26`, so the
consistency condition is formula-level rather than a source-claim token. -/
def BosonicWeylAnomalyCancellation (D : ℕ) : Prop :=
  bosonicTotalC D = 0

/-- Section-02 canonical criticality interface: bosonic Weyl-anomaly cancellation
as explicit total-central-charge cancellation. -/
def CriticalBosonicCondition (D : ℕ) : Prop :=
  BosonicWeylAnomalyCancellation D

/-- The canonical Section-02 criticality condition is exactly `D = 26`. -/
theorem criticalBosonicCondition_iff_dimension_eq_26 (D : ℕ) :
    CriticalBosonicCondition D ↔ D = 26 := by
  rw [CriticalBosonicCondition, BosonicWeylAnomalyCancellation]
  exact bosonicTotalCentralCharge_zero_iff_dimension_eq_26 D

end PhysicsLogic.StringTheory
