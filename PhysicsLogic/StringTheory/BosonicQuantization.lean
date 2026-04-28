import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
# Bosonic String Quantization

This Section 3 lane keeps only Lean-visible bosonic-quantization substrate:
square-zero BRST algebra, integer level matching, and the closed bosonic
mass-shell formula.  The former source-claim packages for BRST cohomology,
Siegel-implies-level-matching, and the mass spectrum are retired from active
content; full BRST-current OPEs, DDF equivalence, and old-covariant
classification need separate theorem-bearing substrate before they return.
-/

/-- Abstract BRST complex for a complex state space. -/
structure BRSTComplex where
  State : Type
  [stateAdd : AddCommGroup State]
  [stateModule : Module ℂ State]
  Q : Module.End ℂ State
  nilpotent : Q * Q = 0

attribute [instance] BRSTComplex.stateAdd
attribute [instance] BRSTComplex.stateModule

/-- Linear subspace of BRST-closed states. -/
def BRSTClosedSubmodule (C : BRSTComplex) : Submodule ℂ C.State where
  carrier := {psi | C.Q psi = 0}
  zero_mem' := by simp
  add_mem' := by
    intro psi phi h_psi h_phi
    change C.Q (psi + phi) = 0
    rw [map_add, h_psi, h_phi, add_zero]
  smul_mem' := by
    intro c psi h_psi
    change C.Q (c • psi) = 0
    rw [map_smul, h_psi, smul_zero]

/-- Linear subspace of BRST-exact states, i.e. the image of `Q`. -/
def BRSTExactSubmodule (C : BRSTComplex) : Submodule ℂ C.State :=
  LinearMap.range C.Q

/-- BRST-closed state. -/
def BRSTClosed (C : BRSTComplex) (psi : C.State) : Prop :=
  psi ∈ BRSTClosedSubmodule C

/-- BRST-exact state. -/
def BRSTExact (C : BRSTComplex) (psi : C.State) : Prop :=
  psi ∈ BRSTExactSubmodule C

/-- Closed representatives differ by an exact state when they determine the
same BRST cohomology class. -/
def BRSTCohomologyRel (C : BRSTComplex)
    (psi phi : BRSTClosedSubmodule C) : Prop :=
  ((psi : C.State) - (phi : C.State)) ∈ BRSTExactSubmodule C

/-- The cohomology equivalence relation on closed representatives. -/
def BRSTCohomologySetoid (C : BRSTComplex) :
    Setoid (BRSTClosedSubmodule C) where
  r := BRSTCohomologyRel C
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro psi
      unfold BRSTCohomologyRel
      simp
    · intro psi phi h_diff
      unfold BRSTCohomologyRel at h_diff ⊢
      have h_neg :
          -((psi : C.State) - (phi : C.State)) ∈ BRSTExactSubmodule C :=
        (BRSTExactSubmodule C).neg_mem h_diff
      simpa [sub_eq_add_neg, add_comm] using h_neg
    · intro psi phi chi h_psi_phi h_phi_chi
      unfold BRSTCohomologyRel at h_psi_phi h_phi_chi ⊢
      have h_sum :
          ((psi : C.State) - (phi : C.State)) +
              ((phi : C.State) - (chi : C.State)) ∈ BRSTExactSubmodule C :=
        (BRSTExactSubmodule C).add_mem h_psi_phi h_phi_chi
      convert h_sum using 1
      abel

/-- BRST cohomology: closed states modulo exact differences. -/
noncomputable abbrev BRSTCohomology (C : BRSTComplex) : Type :=
  Quotient (BRSTCohomologySetoid C)

/-- The BRST cohomology class of a closed representative. -/
def BRSTCohomologyClass
    (C : BRSTComplex) (psi : C.State) (h_closed : BRSTClosed C psi) :
    BRSTCohomology C :=
  Quotient.mk (BRSTCohomologySetoid C) ⟨psi, h_closed⟩

/-- Physical representatives are closed states; exact differences are
identified by `BRSTCohomology`. -/
def BRSTPhysicalRepresentative (C : BRSTComplex) (psi : C.State) : Prop :=
  BRSTClosed C psi

/-- A chosen physical-state predicate selects exactly the closed
representatives whose gauge-equivalence classes live in BRST cohomology. -/
def PhysicalStatesAsBRSTCohomology
    (C : BRSTComplex) (isPhysical : C.State → Prop) : Prop :=
  ∀ psi : C.State, isPhysical psi ↔ BRSTClosed C psi

/-- Exact states are closed because the BRST charge squares to zero. -/
theorem brst_exact_is_closed (C : BRSTComplex) (psi : C.State)
    (h_exact : BRSTExact C psi) :
    BRSTClosed C psi := by
  rcases h_exact with ⟨chi, h_chi⟩
  have h_apply : (C.Q * C.Q) chi = (0 : Module.End ℂ C.State) chi := by
    rw [C.nilpotent]
  change C.Q psi = 0
  calc
    C.Q psi = C.Q (C.Q chi) := by rw [← h_chi]
    _ = (C.Q * C.Q) chi := by rfl
    _ = (0 : Module.End ℂ C.State) chi := h_apply
    _ = 0 := by rfl

/-- Left/right oscillator levels of a closed bosonic string state. -/
structure ClosedBosonicLevel where
  leftLevel : ℕ
  rightLevel : ℕ
  deriving DecidableEq, Repr

/-- Closed-string level matching. -/
def closedBosonicLevelMatched (level : ClosedBosonicLevel) : Prop :=
  level.leftLevel = level.rightLevel

/-- Section-03 compatibility predicate for level matching. -/
def SatisfiesLevelMatching (leftLevel rightLevel : ℕ) : Prop :=
  leftLevel = rightLevel

/-- Integer left-minus-right level mismatch. -/
def closedBosonicLevelMismatch (level : ClosedBosonicLevel) : ℤ :=
  (level.leftLevel : ℤ) - (level.rightLevel : ℤ)

/-- The Siegel-level constraint represented by vanishing `L_0 - L~_0`
mismatch after oscillator-level extraction. -/
def SatisfiesSiegelConstraint (level : ClosedBosonicLevel) : Prop :=
  closedBosonicLevelMismatch level = 0

/-- Section-03 canonical interface name for the Siegel-level constraint. -/
def SiegelConstraint (level : ClosedBosonicLevel) : Prop :=
  SatisfiesSiegelConstraint level

/-- Vanishing integer level mismatch is equivalent to level matching. -/
theorem closedBosonicLevelMismatch_zero_iff_levelMatched
    (level : ClosedBosonicLevel) :
    closedBosonicLevelMismatch level = 0 ↔ closedBosonicLevelMatched level := by
  constructor
  · intro h_zero
    have h_cast : (level.leftLevel : ℤ) = (level.rightLevel : ℤ) := by
      unfold closedBosonicLevelMismatch at h_zero
      omega
    exact Int.ofNat.inj h_cast
  · intro h_match
    unfold closedBosonicLevelMatched at h_match
    unfold closedBosonicLevelMismatch
    omega

/-- The Siegel-level constraint gives level matching by integer arithmetic on
the extracted left/right oscillator levels. -/
theorem siegelConstraint_implies_levelMatched
    (level : ClosedBosonicLevel) (h_siegel : SiegelConstraint level) :
    closedBosonicLevelMatched level := by
  have h_cast : (level.leftLevel : ℤ) = (level.rightLevel : ℤ) := by
    unfold SiegelConstraint SatisfiesSiegelConstraint closedBosonicLevelMismatch at h_siegel
    omega
  exact Int.ofNat.inj h_cast

/-- Closed bosonic string mass-squared formula
`m^2 = (4 / alpha') * (N - 1)` after level matching. -/
noncomputable def closedBosonicMassSq
    (alphaPrime : ℝ) (level : ClosedBosonicLevel) : ℝ :=
  (4 / alphaPrime) * ((level.leftLevel : ℝ) - 1)

/-- Formula predicate for the Section-03 closed bosonic mass spectrum. -/
def BosonicMassSpectrumFormula
    (alphaPrime : ℝ) (massSq : ℝ) (N : ℕ) : Prop :=
  massSq = (4 / alphaPrime) * ((N : ℝ) - 1)

/-- Closed bosonic mass shell: level matching plus the mass formula. -/
def BosonicMassShell
    (alphaPrime : ℝ) (massSq : ℝ) (level : ClosedBosonicLevel) : Prop :=
  closedBosonicLevelMatched level ∧
    massSq = closedBosonicMassSq alphaPrime level

/-- The closed bosonic tachyon level `N_L=N_R=0`. -/
def closedBosonicTachyonLevel : ClosedBosonicLevel where
  leftLevel := 0
  rightLevel := 0

/-- The first closed bosonic massless level `N_L=N_R=1`. -/
def closedBosonicFirstMasslessLevel : ClosedBosonicLevel where
  leftLevel := 1
  rightLevel := 1

/-- Local formula check: the tachyon level evaluates to `m^2 = -4 / alpha'`. -/
example (alphaPrime : ℝ) :
    closedBosonicMassSq alphaPrime closedBosonicTachyonLevel =
      -4 / alphaPrime := by
  calc
    closedBosonicMassSq alphaPrime closedBosonicTachyonLevel =
        (4 / alphaPrime) * ((0 : ℝ) - 1) := by
      simp [closedBosonicMassSq, closedBosonicTachyonLevel]
    _ = -4 / alphaPrime := by ring

/-- Local formula check: the first closed bosonic level has zero mass-squared. -/
example (alphaPrime : ℝ) :
    closedBosonicMassSq alphaPrime closedBosonicFirstMasslessLevel = 0 := by
  calc
    closedBosonicMassSq alphaPrime closedBosonicFirstMasslessLevel =
        (4 / alphaPrime) * ((1 : ℝ) - 1) := by
      simp [closedBosonicMassSq, closedBosonicFirstMasslessLevel]
    _ = 0 := by ring

/-- For positive `alpha'`, zero mass-squared forces the left oscillator level
to be exactly one. -/
theorem closedBosonicMassSq_zero_iff_level_one
    {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : ClosedBosonicLevel) :
    closedBosonicMassSq alphaPrime level = 0 ↔ level.leftLevel = 1 := by
  constructor
  · intro h_mass
    have h_coeff_ne : (4 / alphaPrime : ℝ) ≠ 0 := by positivity
    have h_product :
        (4 / alphaPrime : ℝ) * ((level.leftLevel : ℝ) - 1) = 0 := by
      simpa [closedBosonicMassSq] using h_mass
    have h_level_shift : (level.leftLevel : ℝ) - 1 = 0 := by
      rcases mul_eq_zero.mp h_product with h_coeff_zero | h_level_zero
      · exact False.elim (h_coeff_ne h_coeff_zero)
      · exact h_level_zero
    have h_cast : (level.leftLevel : ℝ) = (1 : ℝ) := by linarith
    norm_num at h_cast
    exact Nat.cast_injective h_cast
  · intro h_level
    calc
      closedBosonicMassSq alphaPrime level =
          (4 / alphaPrime : ℝ) * ((level.leftLevel : ℝ) - 1) := by rfl
      _ = (4 / alphaPrime : ℝ) * ((1 : ℝ) - 1) := by simp [h_level]
      _ = 0 := by ring

/-- With level matching and positive `alpha'`, zero mass-squared is equivalent
to the first massless closed bosonic level `N_L=N_R=1`. -/
theorem closedBosonicMassSq_zero_iff_massless_level
    {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : ClosedBosonicLevel) (h_match : closedBosonicLevelMatched level) :
    closedBosonicMassSq alphaPrime level = 0 ↔
      level.leftLevel = 1 ∧ level.rightLevel = 1 := by
  constructor
  · intro h_mass
    have h_left : level.leftLevel = 1 :=
      (closedBosonicMassSq_zero_iff_level_one h_alpha level).mp h_mass
    have h_right : level.rightLevel = 1 := by
      rw [← h_match, h_left]
    exact ⟨h_left, h_right⟩
  · intro h_levels
    exact (closedBosonicMassSq_zero_iff_level_one h_alpha level).mpr
      h_levels.left

/-- Raise a level-matched closed-string state by the same oscillator amount on
the left and right. -/
def closedBosonicRaiseLevel
    (level : ClosedBosonicLevel) (k : ℕ) : ClosedBosonicLevel where
  leftLevel := level.leftLevel + k
  rightLevel := level.rightLevel + k

/-- Simultaneously raising left and right oscillator levels preserves level
matching. -/
theorem closedBosonicRaiseLevel_preserves_levelMatched
    {level : ClosedBosonicLevel}
    (h_match : closedBosonicLevelMatched level) (k : ℕ) :
    closedBosonicLevelMatched (closedBosonicRaiseLevel level k) := by
  unfold closedBosonicLevelMatched closedBosonicRaiseLevel at *
  simp [h_match]

/-- Local formula check: raising both oscillator levels by `k` shifts the closed bosonic
mass-squared by `(4 / alpha') * k`. -/
example (alphaPrime : ℝ) (level : ClosedBosonicLevel) (k : ℕ) :
    closedBosonicMassSq alphaPrime (closedBosonicRaiseLevel level k) =
      closedBosonicMassSq alphaPrime level +
        (4 / alphaPrime) * (k : ℝ) := by
  simp [closedBosonicMassSq, closedBosonicRaiseLevel, Nat.cast_add]
  ring

/-- For positive `alpha'`, every positive simultaneous oscillator increment
strictly increases the closed bosonic mass-squared. -/
theorem closedBosonicMassSq_raiseLevel_gt
    {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : ClosedBosonicLevel) {k : ℕ} (h_k : 0 < k) :
    closedBosonicMassSq alphaPrime level <
      closedBosonicMassSq alphaPrime (closedBosonicRaiseLevel level k) := by
  simp only [closedBosonicMassSq, closedBosonicRaiseLevel, Nat.cast_add]
  have h_coeff : 0 < (4 / alphaPrime : ℝ) := by positivity
  have h_k_real : 0 < (k : ℝ) := by exact_mod_cast h_k
  nlinarith

end PhysicsLogic.StringTheory
