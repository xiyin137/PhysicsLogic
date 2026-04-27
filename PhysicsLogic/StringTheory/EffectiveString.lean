import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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

/-- Effective-string assumption: NG and Polyakov classical actions are equivalent. -/
def nambu_goto_polyakov_equivalence_via_assumption {D : ℕ}
    (ng : NambuGotoData D)
    (poly : PolyakovData D)
    (h_source : StringSourceClaim
      AssumptionId.stringEffectiveNgPolyakovEquivalence
      (NambuGotoPolyakovEquivalent ng poly)) :
    NambuGotoPolyakovEquivalent ng poly :=
  h_source.discharge

/-- Effective-string assumption: classical Regge trajectory relation. -/
def regge_trajectory_via_assumption
    (tension : TensionScale) (energy : Energy) (spin : ScalingDimension)
    (h_source : StringSourceClaim
      AssumptionId.stringEffectiveReggeTrajectory
      (ReggeTrajectory tension energy spin)) :
    ReggeTrajectory tension energy spin :=
  h_source.discharge

/-- Data-level Weyl-anomaly cancellation condition in bosonic string quantization. -/
structure BosonicWeylCriticalityData (D : ℕ) where
  matterCentralCharge : ℤ
  ghostCentralCharge : ℤ

/-- Bosonic Weyl-criticality package:
free-boson matter central charge, `bc` ghost central charge, and total anomaly
cancellation.  The critical dimension is then a theorem, not a hard-coded
constant or a hidden `Nonempty` witness. -/
def BosonicWeylCriticalityPackage {D : ℕ}
    (data : BosonicWeylCriticalityData D) : Prop :=
  data.matterCentralCharge = (D : ℤ) ∧
  data.ghostCentralCharge = -26 ∧
  data.matterCentralCharge + data.ghostCentralCharge = 0

/-- In bosonic quantization, central-charge cancellation with the `bc` ghost sector
forces the matter central charge to 26, hence `D = 26` for free bosons. -/
theorem BosonicWeylCriticalityData.dimension_eq_26
    {D : ℕ} (data : BosonicWeylCriticalityData D)
    (h_pkg : BosonicWeylCriticalityPackage data) : (D : ℤ) = 26 := by
  rcases h_pkg with ⟨h_matter_charge, h_ghost_charge, h_cancel⟩
  have h_matter :
      data.matterCentralCharge = -data.ghostCentralCharge :=
    eq_neg_of_add_eq_zero_left h_cancel
  rw [h_ghost_charge] at h_matter
  have h_matter26 : data.matterCentralCharge = 26 := by
    simpa using h_matter
  calc
    (D : ℤ) = data.matterCentralCharge := by simp [h_matter_charge]
    _ = 26 := h_matter26

/-- Weyl-anomaly cancellation package for bosonic string quantization.
This is modeled as consistency data, not as a hard-coded numeric definition. -/
def BosonicWeylAnomalyCancellation (D : ℕ) : Prop :=
  ∃ data : BosonicWeylCriticalityData D, BosonicWeylCriticalityPackage data

/-- Section-02 canonical criticality interface: bosonic Weyl-anomaly cancellation
as a consistency package (not a hard-coded dimension value). -/
def CriticalBosonicCondition (D : ℕ) : Prop :=
  BosonicWeylAnomalyCancellation D

/-- Weyl-anomaly cancellation in the bosonic theory implies `D = 26`
as a theorem, not as a definitional abbreviation. -/
theorem bosonic_weyl_anomaly_cancellation_implies_dimension_eq_26
    {D : ℕ} (h : BosonicWeylAnomalyCancellation D) : (D : ℤ) = 26 := by
  rcases h with ⟨data, h_pkg⟩
  exact data.dimension_eq_26 h_pkg

/-- Nat-valued form of bosonic criticality consequence: `D = 26`. -/
theorem bosonic_weyl_anomaly_cancellation_implies_dimension_26
    {D : ℕ} (h : BosonicWeylAnomalyCancellation D) : D = 26 := by
  exact Int.ofNat.inj (bosonic_weyl_anomaly_cancellation_implies_dimension_eq_26 h)

/-- Criticality assumption: bosonic-string Weyl-anomaly cancellation package. -/
def bosonic_weyl_anomaly_cancellation_via_assumption
    (D : ℕ)
    (h_source : StringSourceClaim
      AssumptionId.stringBosonicCriticalDimension
      (BosonicWeylAnomalyCancellation D)) :
    BosonicWeylAnomalyCancellation D :=
  h_source.discharge

/-- Section-02 canonical criticality theorem wrapper. -/
def critical_bosonic_condition_via_assumption
    (D : ℕ)
    (h_source : StringSourceClaim
      AssumptionId.stringBosonicCriticalDimension
      (CriticalBosonicCondition D)) :
    CriticalBosonicCondition D :=
  h_source.discharge

end PhysicsLogic.StringTheory
