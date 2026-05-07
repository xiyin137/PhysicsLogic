import PhysicsLogic.StatisticalMechanics.CompositeEntropy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# AMPS Firewall Entropy Model

Reusable quantum-information substrate for the AMPS firewall contradiction.
The paper benchmark in `PhysicsLogic.Papers.AMPS` imports this theorem-bearing
model instead of owning the physics objects directly.
-/

namespace AMPS

open PhysicsLogic.StatisticalMechanics

set_option autoImplicit false

/-- An evaporating black hole tracked by initial and radiated entropy. -/
structure BlackHole where
  initialEntropy : ℝ
  radiatedEntropy : ℝ
  initialEntropy_nonneg : initialEntropy ≥ 0
  radiatedEntropy_nonneg : radiatedEntropy ≥ 0
  radiatedEntropy_le_initial : radiatedEntropy ≤ initialEntropy

namespace BlackHole

/-- A black hole is old after at least half its initial entropy has radiated. -/
structure is_old (bh : BlackHole) : Prop where
  entropy_threshold : 2 * bh.radiatedEntropy ≥ bh.initialEntropy

end BlackHole

example (bh : BlackHole)
    (h_half : bh.radiatedEntropy ≥ bh.initialEntropy / 2) :
    bh.is_old := by
  exact ⟨by linarith⟩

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

namespace AMPSSetup

/-- Early/late entropy profile used by the AMPS mutual-information branch. -/
noncomputable def earlyLateEntropyProfile {bh : BlackHole} (setup : AMPSSetup bh) :
    EntropyPairProfile :=
  { kind := EntropyKind.entanglement
    leftEntropy := setup.S_E
    rightEntropy := setup.S_L
    pairEntropy := setup.S_EL }

/-- Late/interior entropy profile used by the no-drama Hawking-pair branch. -/
noncomputable def lateInteriorEntropyProfile {bh : BlackHole} (setup : AMPSSetup bh) :
    EntropyPairProfile :=
  { kind := EntropyKind.entanglement
    leftEntropy := setup.S_L
    rightEntropy := setup.S_A
    pairEntropy := setup.S_LA }

/-- Source-boundary certificate: global purity plus late/interior purity
factorizes the early/late split. -/
def earlyLateProductCertificate {bh : BlackHole} (setup : AMPSSetup bh) :
    ProductEntropyCertificate setup.earlyLateEntropyProfile where
  pair_entropy_additive :=
    setup.product_from_purity setup.unitarity setup.eft

/-- Page-time source-boundary certificate: old black holes have strict
early/late entropy correlation. -/
def earlyLateStrictCorrelationCertificate {bh : BlackHole}
    (setup : AMPSSetup bh) (h_old : bh.is_old) :
    StrictCorrelationCertificate setup.earlyLateEntropyProfile where
  pair_entropy_strict_subadditive := setup.page_theorem h_old

/-- No-drama source-boundary certificate: the late mode and its interior partner
form a pure bipartite entropy pair with equal reduced entropies. -/
def lateInteriorPureCertificate {bh : BlackHole} (setup : AMPSSetup bh) :
    PurePairEntropyCertificate setup.lateInteriorEntropyProfile where
  pair_entropy_zero := setup.eft
  subsystem_entropies_match := setup.schmidt_L_A setup.eft

end AMPSSetup

/-- The AMPS firewall contradiction in entropy form. -/
theorem amps_firewall_paradox {bh : BlackHole} (setup : AMPSSetup bh)
    (h_old : bh.is_old) : False := by
  have h_product := setup.product_from_purity setup.unitarity setup.eft
  linarith [setup.page_theorem h_old]

noncomputable def mutual_info_EL {bh : BlackHole} (s : AMPSSetup bh) : ℝ :=
  s.earlyLateEntropyProfile.mutualInformation

noncomputable def mutual_info_LA {bh : BlackHole} (s : AMPSSetup bh) : ℝ :=
  s.lateInteriorEntropyProfile.mutualInformation

example {bh : BlackHole} (setup : AMPSSetup bh) :
    mutual_info_LA setup = 2 * setup.S_L := by
  have h_pure := setup.lateInteriorPureCertificate
  have h_zero : setup.S_LA = 0 := by
    simpa [AMPSSetup.lateInteriorEntropyProfile] using
      h_pure.pair_entropy_zero
  have h_match : setup.S_L = setup.S_A := by
    simpa [AMPSSetup.lateInteriorEntropyProfile] using
      h_pure.subsystem_entropies_match
  simp [mutual_info_LA, EntropyPairProfile.mutualInformation,
    AMPSSetup.lateInteriorEntropyProfile]
  linarith

example {bh : BlackHole} (setup : AMPSSetup bh) :
    mutual_info_EL setup = 0 := by
  have h_product := setup.earlyLateProductCertificate
  have h_add : setup.S_EL = setup.S_E + setup.S_L := by
    simpa [AMPSSetup.earlyLateEntropyProfile] using
      h_product.pair_entropy_additive
  simp [mutual_info_EL, EntropyPairProfile.mutualInformation,
    AMPSSetup.earlyLateEntropyProfile]
  linarith

example {bh : BlackHole} (setup : AMPSSetup bh)
    (h_old : bh.is_old) :
    mutual_info_EL setup > 0 := by
  have h_correlation := setup.earlyLateStrictCorrelationCertificate h_old
  have h_subadditive : setup.S_EL < setup.S_E + setup.S_L := by
    simpa [AMPSSetup.earlyLateEntropyProfile] using
      h_correlation.pair_entropy_strict_subadditive
  simp [mutual_info_EL, EntropyPairProfile.mutualInformation,
    AMPSSetup.earlyLateEntropyProfile]
  linarith

/-- Mutual-information form of the AMPS contradiction. -/
theorem mutual_info_EL_zero_and_pos
    {bh : BlackHole} (setup : AMPSSetup bh)
    (h_old : bh.is_old) :
    mutual_info_EL setup = 0 ∧ mutual_info_EL setup > 0 := by
  constructor
  · have h_product := setup.earlyLateProductCertificate
    have h_add : setup.S_EL = setup.S_E + setup.S_L := by
      simpa [AMPSSetup.earlyLateEntropyProfile] using
        h_product.pair_entropy_additive
    simp [mutual_info_EL, EntropyPairProfile.mutualInformation,
      AMPSSetup.earlyLateEntropyProfile]
    linarith
  · have h_correlation := setup.earlyLateStrictCorrelationCertificate h_old
    have h_subadditive : setup.S_EL < setup.S_E + setup.S_L := by
      simpa [AMPSSetup.earlyLateEntropyProfile] using
        h_correlation.pair_entropy_strict_subadditive
    simp [mutual_info_EL, EntropyPairProfile.mutualInformation,
      AMPSSetup.earlyLateEntropyProfile]
    linarith

/-- No-drama horizon condition expressed as late/interior mutual information. -/
structure equivalence_principle {bh : BlackHole} (setup : AMPSSetup bh) : Prop where
  late_interior_mutual_info_positive : mutual_info_LA setup > 0

example {bh : BlackHole} (setup : AMPSSetup bh)
    (h_nontrivial : setup.S_L > 0) :
    equivalence_principle setup := by
  exact ⟨by
    have h_mi :
        mutual_info_LA setup = 2 * setup.S_L := by
      have h_pure := setup.lateInteriorPureCertificate
      have h_zero : setup.S_LA = 0 := by
        simpa [AMPSSetup.lateInteriorEntropyProfile] using
          h_pure.pair_entropy_zero
      have h_match : setup.S_L = setup.S_A := by
        simpa [AMPSSetup.lateInteriorEntropyProfile] using
          h_pure.subsystem_entropies_match
      simp [mutual_info_LA, EntropyPairProfile.mutualInformation,
        AMPSSetup.lateInteriorEntropyProfile]
      linarith
    linarith⟩

/-- Information-loss resolution: abandon global purity. -/
structure resolution_information_loss (S_total : ℝ) : Prop where
  total_entropy_positive : S_total > 0

/-- Firewall resolution: abandon Hawking-pair purity. -/
structure resolution_firewall (S_LA : ℝ) : Prop where
  late_interior_entropy_positive : S_LA > 0

/-- Conditional entropy `S(L | E) = S(EL) - S(E)`. -/
noncomputable def conditional_entropy_L_given_E {bh : BlackHole}
    (s : AMPSSetup bh) : ℝ :=
  s.S_EL - s.S_E

example {bh : BlackHole} (setup : AMPSSetup bh) :
    conditional_entropy_L_given_E setup = setup.S_L := by
  unfold conditional_entropy_L_given_E
  linarith [setup.product_from_purity setup.unitarity setup.eft]

end AMPS
