import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import PhysicsLogic.QuantumInformation.InformationTheorems

/-!
# AMPS Firewall Entropy Model

Reusable quantum-information substrate for the AMPS firewall contradiction.
The paper benchmark in `PhysicsLogic.Papers.AMPS` imports this theorem-bearing
model instead of owning the physics objects directly.
-/

namespace AMPS

set_option autoImplicit false

/-- An evaporating black hole tracked by initial and radiated entropy. -/
structure BlackHole where
  initialEntropy : ℝ
  radiatedEntropy : ℝ
  initialEntropy_nonneg : initialEntropy ≥ 0
  radiatedEntropy_nonneg : radiatedEntropy ≥ 0
  radiatedEntropy_le_initial : radiatedEntropy ≤ initialEntropy

/-- A black hole is old after at least half its initial entropy has radiated. -/
def BlackHole.is_old (bh : BlackHole) : Prop :=
  2 * bh.radiatedEntropy ≥ bh.initialEntropy

/-- AMPS black-hole entropy data as a reusable Page-time snapshot. -/
def BlackHole.toPageEntropySnapshot (bh : BlackHole) :
    PhysicsLogic.QuantumInformation.PageEntropySnapshot where
  initialEntropy := bh.initialEntropy
  radiatedEntropy := bh.radiatedEntropy
  initialEntropy_nonneg := bh.initialEntropy_nonneg
  radiatedEntropy_nonneg := bh.radiatedEntropy_nonneg
  radiatedEntropy_le_initial := bh.radiatedEntropy_le_initial

example (bh : BlackHole)
    (h_half : bh.radiatedEntropy ≥ bh.initialEntropy / 2) :
    bh.is_old := by
  unfold BlackHole.is_old
  linarith

/-- Entropy data for the four-partite AMPS system `E + L + A + B`.

`E` is early radiation, `L` is the late Hawking mode, `A` is its interior
partner, and `B` is the remaining black-hole interior.  The two factorization
fields are the imported quantum-information inputs; the theorem below only
uses their logical consequences. -/
structure AMPSSetup (bh : BlackHole) where
  S_E : ℝ
  S_L : ℝ
  S_A : ℝ
  S_EL : ℝ
  S_LA : ℝ
  S_total : ℝ
  schmidt_L_A : S_LA = 0 → S_L = S_A
  product_from_purity : S_total = 0 → S_LA = 0 → S_EL = S_E + S_L
  unitarity : S_total = 0
  eft : S_LA = 0
  page_theorem : bh.is_old → S_EL < S_E + S_L

/-- The AMPS firewall contradiction in entropy form. -/
theorem amps_firewall_paradox {bh : BlackHole} (setup : AMPSSetup bh)
    (h_old : bh.is_old) : False := by
  have h_product := setup.product_from_purity setup.unitarity setup.eft
  linarith [setup.page_theorem h_old]

noncomputable def mutual_info_EL {bh : BlackHole} (s : AMPSSetup bh) : ℝ :=
  s.S_E + s.S_L - s.S_EL

noncomputable def mutual_info_LA {bh : BlackHole} (s : AMPSSetup bh) : ℝ :=
  s.S_L + s.S_A - s.S_LA

example {bh : BlackHole} (setup : AMPSSetup bh) :
    mutual_info_LA setup = 2 * setup.S_L := by
  unfold mutual_info_LA
  linarith [setup.schmidt_L_A setup.eft, setup.eft]

example {bh : BlackHole} (setup : AMPSSetup bh) :
    mutual_info_EL setup = 0 := by
  unfold mutual_info_EL
  linarith [setup.product_from_purity setup.unitarity setup.eft]

example {bh : BlackHole} (setup : AMPSSetup bh)
    (h_old : bh.is_old) :
    mutual_info_EL setup > 0 := by
  unfold mutual_info_EL
  linarith [setup.page_theorem h_old]

/-- Mutual-information form of the AMPS contradiction. -/
theorem mutual_info_EL_zero_and_pos
    {bh : BlackHole} (setup : AMPSSetup bh)
    (h_old : bh.is_old) :
    mutual_info_EL setup = 0 ∧ mutual_info_EL setup > 0 := by
  constructor
  · unfold mutual_info_EL
    linarith [setup.product_from_purity setup.unitarity setup.eft]
  · unfold mutual_info_EL
    linarith [setup.page_theorem h_old]

/-- No-drama horizon condition expressed as late/interior mutual information. -/
def equivalence_principle {bh : BlackHole} (setup : AMPSSetup bh) : Prop :=
  mutual_info_LA setup > 0

example {bh : BlackHole} (setup : AMPSSetup bh)
    (h_nontrivial : setup.S_L > 0) :
    equivalence_principle setup := by
  unfold equivalence_principle
  unfold mutual_info_LA
  linarith [setup.schmidt_L_A setup.eft, setup.eft]

/-- Information-loss resolution: abandon global purity. -/
def resolution_information_loss (S_total : ℝ) : Prop :=
  S_total > 0

/-- Firewall resolution: abandon Hawking-pair purity. -/
def resolution_firewall (S_LA : ℝ) : Prop :=
  S_LA > 0

/-- Conditional entropy `S(L | E) = S(EL) - S(E)`. -/
noncomputable def conditional_entropy_L_given_E {bh : BlackHole}
    (s : AMPSSetup bh) : ℝ :=
  s.S_EL - s.S_E

example {bh : BlackHole} (setup : AMPSSetup bh) :
    conditional_entropy_L_given_E setup = setup.S_L := by
  unfold conditional_entropy_L_given_E
  linarith [setup.product_from_purity setup.unitarity setup.eft]

end AMPS
