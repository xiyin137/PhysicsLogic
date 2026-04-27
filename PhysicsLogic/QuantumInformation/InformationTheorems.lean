import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.Entanglement
import PhysicsLogic.Assumptions
import Mathlib.Tactic

namespace PhysicsLogic.QuantumInformation

open Quantum QuantumInformation

/-- Structure for quantum information protocols -/
structure InformationProtocols (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) where
  /-- Reference ancilla input state for protocol initialization. -/
  ancillaState : PureState H
  /-- Quantum teleportation protocol output state on the receiver side. -/
  teleportation : PureState H → DensityOperator T.carrier → DensityOperator H
  /-- Dense coding protocol -/
  denseCoding : DensityOperator T.carrier → ℝ

/-- Structure for qubit information protocols with capacity results -/
structure QubitInformationProtocols
    (ip : InformationProtocols Qubit qubitTensorProduct) where
  /-- Dense coding achieves 2 bits per qubit with maximally entangled state -/
  dense_coding_capacity :
    ∃ (rho : DensityOperator QubitPair), ip.denseCoding rho = 2

/-- Structure for quantum error correction -/
structure QECCTheory (H : Type _) [QuantumStateSpace H] where
  /-- Type of quantum error correction codes [[n,k,d]] -/
  QECC : ℕ → ℕ → ℕ → Type _
  /-- Quantum Hamming bound -/
  quantum_hamming_bound : ∀ (n k d : ℕ), QECC n k d → Prop

/-- Structure for black hole information theory -/
structure BlackHoleInformation where
  /-- Bekenstein-Hawking entropy of the black hole as a function of time. -/
  blackHoleEntropy : TimeScale → EntropyMeasure
  /-- Entanglement entropy of Hawking radiation as a function of time. -/
  radiationEntropy : TimeScale → EntropyMeasure
  /-- Page time where the black-hole and radiation entropies cross. -/
  pageTime : TimeScale
  /-- Early-time regime of the evaporation process. -/
  earlyTime : TimeScale → Prop
  /-- Late-time regime after the Page transition. -/
  lateTime : TimeScale → Prop
  /-- Completion regime in which the black hole has evaporated in the model. -/
  evaporationComplete : TimeScale → Prop
  /-- Early times are not after the Page time. -/
  earlyTime_le_pageTime : ∀ t, earlyTime t → t ≤ pageTime
  /-- Late times are not before the Page time. -/
  pageTime_le_lateTime : ∀ t, lateTime t → pageTime ≤ t
  /-- The radiation entropy grows along the early branch of the Page curve. -/
  radiationEntropy_monotone_early :
    ∀ t₁ t₂, earlyTime t₁ → earlyTime t₂ → t₁ ≤ t₂ →
      radiationEntropy t₁ ≤ radiationEntropy t₂
  /-- The radiation entropy decreases along the late branch of the Page curve. -/
  radiationEntropy_antitone_late :
    ∀ t₁ t₂, lateTime t₁ → lateTime t₂ → t₁ ≤ t₂ →
      radiationEntropy t₂ ≤ radiationEntropy t₁
  /-- Entropy balance at the Page time. -/
  radiationEntropy_eq_blackHoleEntropy_at_pageTime :
    radiationEntropy pageTime = blackHoleEntropy pageTime
  /-- Unitary evaporation is represented by purified late radiation after
      completion, not merely by a crossing point. -/
  radiationEntropy_zero_after_evaporation :
    ∀ t, evaporationComplete t → radiationEntropy t = 0

/-- Entropy snapshot for a black hole at a fixed retarded time.  It records
only the Page-time entropy comparison data, not a full spacetime model. -/
structure PageEntropySnapshot where
  initialEntropy : EntropyMeasure
  radiatedEntropy : EntropyMeasure
  initialEntropy_nonneg : 0 ≤ initialEntropy
  radiatedEntropy_nonneg : 0 ≤ radiatedEntropy
  radiatedEntropy_le_initial : radiatedEntropy ≤ initialEntropy

/-- The Page-time criterion: at least half the initial entropy has been
radiated. -/
def PageEntropySnapshot.pastPageTime (snapshot : PageEntropySnapshot) : Prop :=
  2 * snapshot.radiatedEntropy ≥ snapshot.initialEntropy

def PageEntropySnapshot.remainingEntropy (snapshot : PageEntropySnapshot) :
    EntropyMeasure :=
  snapshot.initialEntropy - snapshot.radiatedEntropy

theorem PageEntropySnapshot.pastPageTime_of_radiated_ge_half
    (snapshot : PageEntropySnapshot)
    (h_half : snapshot.radiatedEntropy ≥ snapshot.initialEntropy / 2) :
    snapshot.pastPageTime := by
  unfold PageEntropySnapshot.pastPageTime
  linarith

theorem PageEntropySnapshot.remainingEntropy_nonneg
    (snapshot : PageEntropySnapshot) :
    0 ≤ snapshot.remainingEntropy := by
  unfold PageEntropySnapshot.remainingEntropy
  linarith [snapshot.radiatedEntropy_le_initial]

/-- Concrete Page-threshold entropy snapshot: a black hole with initial entropy
`2` and radiated entropy `1` is exactly at Page time. -/
def halfEvaporatedPageSnapshot : PageEntropySnapshot where
  initialEntropy := 2
  radiatedEntropy := 1
  initialEntropy_nonneg := by norm_num
  radiatedEntropy_nonneg := by norm_num
  radiatedEntropy_le_initial := by norm_num

theorem halfEvaporatedPageSnapshot_pastPageTime :
    halfEvaporatedPageSnapshot.pastPageTime := by
  norm_num [PageEntropySnapshot.pastPageTime, halfEvaporatedPageSnapshot]

theorem halfEvaporatedPageSnapshot_remainingEntropy :
    halfEvaporatedPageSnapshot.remainingEntropy = 1 := by
  change (2 : ℝ) - 1 = 1
  norm_num

/-- Teleportation classical cost (2 classical bits for qubits) -/
def teleportation_classical_cost : EntropyMeasure := 2

variable {H : Type _} [QuantumStateSpace H]

/-- Entropy functionals entering strong subadditivity for a fixed tripartite state space. -/
structure StrongSubadditivityData {HA HB HC : Type _}
    [QuantumStateSpace HA] [QuantumStateSpace HB] [QuantumStateSpace HC]
    (T_BC : TensorProductSpace HB HC)
    (T_A_BC : TensorProductSpace HA T_BC.carrier) where
  /-- Entropy of the full state ρ_{ABC}. -/
  entropyABC : DensityOperator T_A_BC.carrier → ℝ
  /-- Entropy of the reduced state ρ_{AB}. -/
  entropyAB : DensityOperator T_A_BC.carrier → ℝ
  /-- Entropy of the reduced state ρ_{BC}. -/
  entropyBC : DensityOperator T_A_BC.carrier → ℝ
  /-- Entropy of the reduced state ρ_B. -/
  entropyB : DensityOperator T_A_BC.carrier → ℝ

/-- Strong subadditivity as an imported mathematical-support handle.

    The theorem itself is not proved here; this definition marks the local
    assumption discharge explicitly. -/
def strong_subadditivity_via_assumption {HA HB HC : Type _}
  [QuantumStateSpace HA] [QuantumStateSpace HB] [QuantumStateSpace HC]
  (T_BC : TensorProductSpace HB HC)
  (T_A_BC : TensorProductSpace HA T_BC.carrier)
  (ssa : StrongSubadditivityData T_BC T_A_BC)
  (rho : DensityOperator T_A_BC.carrier)
  (h_phys : MathSupportAssumption AssumptionId.qiStrongSubadditivity
    (ssa.entropyABC rho + ssa.entropyB rho ≤ ssa.entropyAB rho + ssa.entropyBC rho)) :
  ssa.entropyABC rho + ssa.entropyB rho ≤ ssa.entropyAB rho + ssa.entropyBC rho :=
  h_phys.proof

/-- No-cloning theorem (Wootters-Zurek 1982, Dieks 1982).

    This is a THEOREM (provable from linearity of quantum mechanics), not an axiom itself.
    Takes a tensor product structure as parameter. -/
structure CloningMap (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) where
  /-- Candidate universal cloning map on two-copy states. -/
  map : T.carrier → T.carrier
  /-- Linearity constraint from quantum dynamics. -/
  linear : ∀ (a : ℂ) (ψ φ : T.carrier), map (a • ψ + φ) = a • map ψ + map φ

/-- A universal linear cloner would map a superposed input to the incoherent
sum of the cloned basis inputs. This is the algebraic obstruction behind the
no-cloning theorem; a genuine tensor product then contradicts this equality for
generic superpositions because cross terms are missing. -/
theorem universal_cloner_superposition_obstruction
  (T : TensorProductSpace H H)
  (ip : InformationProtocols H T)
  (cloning : CloningMap H T)
  (ψ φ : H)
  (hclone : ∀ psi : H,
    cloning.map (T.tensor psi ip.ancillaState.vec) = T.tensor psi psi) :
  cloning.map (T.tensor (ψ + φ) ip.ancillaState.vec) =
    T.tensor ψ ψ + T.tensor φ φ := by
  calc
    cloning.map (T.tensor (ψ + φ) ip.ancillaState.vec)
        = cloning.map (T.tensor ψ ip.ancillaState.vec +
            T.tensor φ ip.ancillaState.vec) := by
          rw [T.tensor_add_left]
    _ = cloning.map (T.tensor ψ ip.ancillaState.vec) +
          cloning.map (T.tensor φ ip.ancillaState.vec) := by
          simpa using
            (cloning.linear (1 : ℂ)
              (T.tensor ψ ip.ancillaState.vec)
              (T.tensor φ ip.ancillaState.vec))
    _ = T.tensor ψ ψ + T.tensor φ φ := by
          rw [hclone ψ, hclone φ]

/-- Concrete no-cloning contradiction once a pair of states has nonzero
superposition cross terms in the chosen tensor-product model. -/
theorem no_universal_cloner_from_cross_terms
  (T : TensorProductSpace H H)
  (ip : InformationProtocols H T)
  (ψ φ : H)
  (hcross :
    T.tensor (ψ + φ) (ψ + φ) ≠ T.tensor ψ ψ + T.tensor φ φ) :
  ¬∃ (cloning : CloningMap H T),
    ∀ (psi : H), cloning.map (T.tensor psi ip.ancillaState.vec) = T.tensor psi psi := by
  intro h
  rcases h with ⟨cloning, hclone⟩
  exact hcross ((hclone (ψ + φ)).symm.trans
    (universal_cloner_superposition_obstruction T ip cloning ψ φ hclone))

def no_cloning_via_assumption
  (T : TensorProductSpace H H)
  (ip : InformationProtocols H T)
  (h_phys : MathSupportAssumption AssumptionId.qiNoCloning
    (¬∃ (cloning : CloningMap H T),
      ∀ (psi : H), cloning.map (T.tensor psi ip.ancillaState.vec) = T.tensor psi psi)) :
  ¬∃ (cloning : CloningMap H T),
    ∀ (psi : H), cloning.map (T.tensor psi ip.ancillaState.vec) = T.tensor psi psi :=
  h_phys.proof

/-- Linear deleting-channel candidates acting on two-copy inputs. -/
structure DeletingMap (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) where
  /-- Candidate deleting map on two-copy states. -/
  map : T.carrier → T.carrier
  /-- Linearity constraint from quantum dynamics. -/
  linear : ∀ (a : ℂ) (ψ φ : T.carrier), map (a • ψ + φ) = a • map ψ + map φ

/-- No-deleting as an imported mathematical-support handle.

    The theorem itself is not proved here; this definition marks the local
    assumption discharge explicitly. -/
def no_deleting_via_assumption
  (T : TensorProductSpace H H)
  (h_phys : MathSupportAssumption AssumptionId.qiNoDeleting
    (¬∃ (deleting : DeletingMap H T) (blank : H),
      ∀ (psi : H), deleting.map (T.tensor psi psi) = T.tensor psi blank)) :
  ¬∃ (deleting : DeletingMap H T) (blank : H),
    ∀ (psi : H), deleting.map (T.tensor psi psi) = T.tensor psi blank :=
  h_phys.proof

/-- No-broadcasting theorem (Barnum et al. 1996).

    This is a THEOREM (provable from quantum mechanics), not an axiom itself. -/
structure BroadcastingMap (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) where
  /-- Candidate broadcasting map on density operators. -/
  map : DensityOperator H → DensityOperator T.carrier

/-- No-broadcasting as an imported mathematical-support handle.

    The theorem itself is not proved here; this definition marks the local
    assumption discharge explicitly. -/
def no_broadcasting_via_assumption
  (T : TensorProductSpace H H)
  (pt1 : PartialTrace1 T)
  (pt2 : PartialTrace2 T)
  (h_phys : MathSupportAssumption AssumptionId.qiNoBroadcasting
    (¬∃ (broadcast : BroadcastingMap H T),
      ∀ (rho : DensityOperator H),
        pt1.trace (broadcast.map rho) = rho ∧
        pt2.trace (broadcast.map rho) = rho)) :
  ¬∃ (broadcast : BroadcastingMap H T),
    ∀ (rho : DensityOperator H),
      pt1.trace (broadcast.map rho) = rho ∧
      pt2.trace (broadcast.map rho) = rho :=
  h_phys.proof

end PhysicsLogic.QuantumInformation
