import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
# RNS Superstring Quantization

This file keeps the Section 6 superstring quantization lane at the level where
Lean can currently do work: finite central-charge accounting, picture-number
bookkeeping, GSO chirality choices, closed RNS level formulas, and BRST
cohomology algebra.  The retired source-claim packages for full super-Polyakov
gauge fixing, full BRST-current OPEs, spacetime supersymmetry currents, and
complete massless vertex-operator classification do not live here as theorem
surrogates.
-/

/-- Endomorphisms of a complex state space. -/
abbrev Endomorphism (State : Type*) [AddCommGroup State] [Module ℂ State] :=
  Module.End ℂ State

/-- Operator commutator on endomorphisms. -/
def opComm {State : Type*} [AddCommGroup State] [Module ℂ State]
    (A B : Endomorphism State) : Endomorphism State :=
  A * B - B * A

/-- Matter central-charge accounting for `D` free bosons plus `D` Majorana
fermions in the RNS worldsheet theory. -/
noncomputable def rnsMatterC (D : ℕ) : ℝ :=
  (D : ℝ) + (D : ℝ) / 2

/-- Combine the `bc` and `beta gamma` ghost central-charge contributions. -/
noncomputable def superGhostCFromComponents (bc betaGamma : ℝ) : ℝ :=
  bc + betaGamma

/-- Total RNS worldsheet central-charge accounting with ghost weights
`c_bc = -26` and `c_beta_gamma = 11`. -/
noncomputable def rnsTotalC (D : ℕ) : ℝ :=
  rnsMatterC D + superGhostCFromComponents (-26) 11

/-- The RNS matter accounting is `D + D/2 = (3/2)D`. -/
theorem rnsMatterC_eq_three_halves (D : ℕ) :
    rnsMatterC D = (3 / 2 : ℝ) * (D : ℝ) := by
  calc
    rnsMatterC D = (D : ℝ) + (D : ℝ) / 2 := by rfl
    _ = (3 / 2 : ℝ) * (D : ℝ) := by ring

/-- The superconformal ghost components add to `-15`. -/
theorem superGhostC_components_eq_minus_fifteen :
    superGhostCFromComponents (-26) 11 = (-15 : ℝ) := by
  calc
    superGhostCFromComponents (-26) 11 = (-26 : ℝ) + 11 := by rfl
    _ = (-15 : ℝ) := by norm_num

/-- The total RNS central charge is `(3/2)D - 15`. -/
theorem rnsTotalC_eq_three_halves_minus_fifteen (D : ℕ) :
    rnsTotalC D = (3 / 2 : ℝ) * (D : ℝ) - 15 := by
  calc
    rnsTotalC D = rnsMatterC D + superGhostCFromComponents (-26) 11 := by rfl
    _ = (3 / 2 : ℝ) * (D : ℝ) + (-15 : ℝ) := by
      rw [rnsMatterC_eq_three_halves, superGhostC_components_eq_minus_fifteen]
    _ = (3 / 2 : ℝ) * (D : ℝ) - 15 := by ring

/-- Vanishing total RNS central charge selects the ten-dimensional critical
superstring. -/
theorem rns_totalC_zero_iff_dimension_ten (D : ℕ) :
    rnsTotalC D = 0 ↔ D = 10 := by
  constructor
  · intro h_total
    have h_linear : (3 / 2 : ℝ) * (D : ℝ) - 15 = 0 := by
      calc
        (3 / 2 : ℝ) * (D : ℝ) - 15 = rnsTotalC D := by
          rw [rnsTotalC_eq_three_halves_minus_fifteen]
        _ = 0 := h_total
    have h_cast : (D : ℝ) = 10 := by nlinarith
    exact Nat.cast_injective h_cast
  · intro hD
    subst D
    calc
      rnsTotalC 10 = (3 / 2 : ℝ) * (10 : ℝ) - 15 :=
        rnsTotalC_eq_three_halves_minus_fifteen 10
      _ = 0 := by norm_num

/-- NS and R worldsheet fermion sectors. -/
inductive WorldsheetFermionSector where
  | neveuSchwarz
  | ramond
  deriving DecidableEq, Repr

/-- Normal-ordering shift in the open-string NS/R mass formula. -/
def sectorNormalOrderingShift : WorldsheetFermionSector → ℚ
  | .neveuSchwarz => -1 / 2
  | .ramond => 0

/-- Dimensionless open-sector level value before multiplying by `1/alpha'`. -/
def openSectorLevelValue
    (sector : WorldsheetFermionSector) (oscillatorLevel : ℚ) : ℚ :=
  oscillatorLevel + sectorNormalOrderingShift sector

/-- The first NS oscillator level is massless after the `-1/2` shift. -/
theorem neveuSchwarz_half_level_is_massless :
    openSectorLevelValue WorldsheetFermionSector.neveuSchwarz (1 / 2) = 0 := by
  calc
    openSectorLevelValue WorldsheetFermionSector.neveuSchwarz (1 / 2)
        = (1 / 2 : ℚ) + (-1 / 2) := by rfl
    _ = 0 := by norm_num

/-- The Ramond ground level is massless because its normal-ordering shift is zero. -/
theorem ramond_ground_level_is_massless :
    openSectorLevelValue WorldsheetFermionSector.ramond 0 = 0 := by
  calc
    openSectorLevelValue WorldsheetFermionSector.ramond 0 = (0 : ℚ) + 0 := by rfl
    _ = 0 := by norm_num

/-- Genus-dependent picture-number shift `2g - 2`. -/
def genusPictureShift (genus : ℕ) : ℤ :=
  2 * (genus : ℤ) - 2

/-- Adding a handle raises the picture-number shift by two. -/
theorem genusPictureShift_succ_succ (genus : ℕ) :
    genusPictureShift (genus + 1) = genusPictureShift genus + 2 := by
  calc
    genusPictureShift (genus + 1) = 2 * ((genus : ℤ) + 1) - 2 := by
      simp [genusPictureShift, Nat.cast_add]
    _ = (2 * (genus : ℤ) - 2) + 2 := by ring
    _ = genusPictureShift genus + 2 := by rfl

/-- Chiralities retained by a chiral GSO projection. -/
inductive GSOChirality where
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Type-II variants distinguished by relative left/right chirality. -/
inductive TypeIIVariant where
  | iia
  | iib
  deriving DecidableEq, Repr

/-- Left and right chiralities selected by the type-II GSO projection. -/
structure TypeIIGSOChoice where
  left : GSOChirality
  right : GSOChirality
  deriving DecidableEq, Repr

/-- Opposite chirality. -/
def oppositeChirality : GSOChirality → GSOChirality
  | .plus => .minus
  | .minus => .plus

/-- Canonical type-II GSO choices: IIA has opposite chiralities, IIB the same. -/
def typeIIGSOChoice : TypeIIVariant → TypeIIGSOChoice
  | .iia => { left := .plus, right := .minus }
  | .iib => { left := .plus, right := .plus }

/-- A type-II GSO choice is chiral when left and right chiralities agree. -/
def typeIIGSOIsChiral (choice : TypeIIGSOChoice) : Prop :=
  choice.left = choice.right

/-- The canonical type-II choice is chiral exactly for IIB. -/
theorem typeIIGSOChoice_chiral_iff_iib (variant : TypeIIVariant) :
    typeIIGSOIsChiral (typeIIGSOChoice variant) ↔ variant = TypeIIVariant.iib := by
  cases variant
  · constructor
    · intro h_chiral
      simp [typeIIGSOIsChiral, typeIIGSOChoice] at h_chiral
    · intro h_variant
      cases h_variant
  · constructor
    · intro _h_chiral
      rfl
    · intro _h_variant
      simp [typeIIGSOIsChiral, typeIIGSOChoice]

/-- The canonical IIA choice uses opposite left and right chiralities. -/
theorem typeIIGSOChoice_iia_right_is_opposite_left :
    (typeIIGSOChoice TypeIIVariant.iia).right =
      oppositeChirality (typeIIGSOChoice TypeIIVariant.iia).left := by
  calc
    (typeIIGSOChoice TypeIIVariant.iia).right = GSOChirality.minus := by rfl
    _ = oppositeChirality GSOChirality.plus := by rfl
    _ = oppositeChirality (typeIIGSOChoice TypeIIVariant.iia).left := by rfl

/-- Oscillator levels for the closed type-II RNS mass formula after GSO projection. -/
structure ClosedRNSLevel where
  leftOscillator : ℕ
  rightOscillator : ℕ
  deriving DecidableEq, Repr

/-- Level matching for a closed RNS state. -/
def closedRNSLevelMatched (level : ClosedRNSLevel) : Prop :=
  level.leftOscillator = level.rightOscillator

/-- Closed type-II mass-squared formula `m^2 = (4/alpha') N`. -/
noncomputable def closedRNSMassSq (alphaPrime : ℝ) (level : ClosedRNSLevel) : ℝ :=
  (4 / alphaPrime) * (level.leftOscillator : ℝ)

/-- The level-zero closed RNS sector. -/
def closedRNSMasslessLevel : ClosedRNSLevel where
  leftOscillator := 0
  rightOscillator := 0

/-- Positive `alpha'` makes the closed RNS mass-squared formula nonnegative. -/
theorem closedRNSMassSq_nonnegative {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : ClosedRNSLevel) :
    0 ≤ closedRNSMassSq alphaPrime level := by
  have h_coeff : 0 ≤ (4 / alphaPrime : ℝ) := by positivity
  have h_level : 0 ≤ (level.leftOscillator : ℝ) := by exact Nat.cast_nonneg _
  calc
    0 ≤ (4 / alphaPrime : ℝ) * (level.leftOscillator : ℝ) :=
      mul_nonneg h_coeff h_level
    _ = closedRNSMassSq alphaPrime level := by rfl

/-- For a positive `alpha'` and a level-matched state, zero mass-squared is
equivalent to vanishing left and right oscillator levels. -/
theorem closedRNSMassSq_zero_iff_level_zero {alphaPrime : ℝ}
    (h_alpha : 0 < alphaPrime) (level : ClosedRNSLevel)
    (h_match : closedRNSLevelMatched level) :
    closedRNSMassSq alphaPrime level = 0 ↔
      level.leftOscillator = 0 ∧ level.rightOscillator = 0 := by
  constructor
  · intro h_mass
    have h_coeff_ne : (4 / alphaPrime : ℝ) ≠ 0 := by positivity
    have h_product : (4 / alphaPrime : ℝ) * (level.leftOscillator : ℝ) = 0 := by
      simpa [closedRNSMassSq] using h_mass
    have h_left_cast : (level.leftOscillator : ℝ) = 0 := by
      rcases mul_eq_zero.mp h_product with h_coeff_zero | h_level_zero
      · exact False.elim (h_coeff_ne h_coeff_zero)
      · exact h_level_zero
    have h_left : level.leftOscillator = 0 := Nat.cast_eq_zero.mp h_left_cast
    have h_right : level.rightOscillator = 0 := by
      rw [← h_match, h_left]
    exact ⟨h_left, h_right⟩
  · intro h_zero
    rcases h_zero with ⟨h_left, _h_right⟩
    calc
      closedRNSMassSq alphaPrime level =
          (4 / alphaPrime : ℝ) * (level.leftOscillator : ℝ) := by rfl
      _ = (4 / alphaPrime : ℝ) * (0 : ℝ) := by simp [h_left]
      _ = 0 := by ring

/-- A BRST complex packages a square-zero BRST charge on a complex state space. -/
structure SuperBRSTComplex where
  State : Type
  [stateAdd : AddCommGroup State]
  [stateModule : Module ℂ State]
  Q : Endomorphism State
  nilpotent : Q * Q = 0

attribute [instance] SuperBRSTComplex.stateAdd
attribute [instance] SuperBRSTComplex.stateModule

/-- BRST-closed state. -/
def SuperBRSTClosed (C : SuperBRSTComplex) (psi : C.State) : Prop :=
  C.Q psi = 0

/-- BRST-exact state. -/
def SuperBRSTExact (C : SuperBRSTComplex) (psi : C.State) : Prop :=
  ∃ chi : C.State, C.Q chi = psi

/-- Exact states are closed because the BRST charge squares to zero. -/
theorem superBRST_exact_is_closed (C : SuperBRSTComplex) (psi : C.State)
    (h_exact : SuperBRSTExact C psi) :
    SuperBRSTClosed C psi := by
  rcases h_exact with ⟨chi, h_chi⟩
  have h_apply : (C.Q * C.Q) chi = (0 : Endomorphism C.State) chi := by
    rw [C.nilpotent]
  calc
    C.Q psi = C.Q (C.Q chi) := by rw [← h_chi]
    _ = (C.Q * C.Q) chi := by rfl
    _ = (0 : Endomorphism C.State) chi := h_apply
    _ = 0 := by rfl

end PhysicsLogic.StringTheory
