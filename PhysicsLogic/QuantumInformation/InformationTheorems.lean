import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.Entanglement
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
  change 2 * snapshot.radiatedEntropy ≥ snapshot.initialEntropy
  linarith

theorem PageEntropySnapshot.remainingEntropy_nonneg
    (snapshot : PageEntropySnapshot) :
    0 ≤ snapshot.remainingEntropy := by
  change 0 ≤ snapshot.initialEntropy - snapshot.radiatedEntropy
  exact sub_nonneg.mpr snapshot.radiatedEntropy_le_initial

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

/-- Strong subadditivity inequality for a fixed tripartite entropy model. -/
def StrongSubadditivityInequality {HA HB HC : Type _}
    [QuantumStateSpace HA] [QuantumStateSpace HB] [QuantumStateSpace HC]
    {T_BC : TensorProductSpace HB HC}
    {T_A_BC : TensorProductSpace HA T_BC.carrier}
    (ssa : StrongSubadditivityData T_BC T_A_BC)
    (rho : DensityOperator T_A_BC.carrier) : Prop :=
  ssa.entropyABC rho + ssa.entropyB rho ≤ ssa.entropyAB rho + ssa.entropyBC rho

/-- Explicit imported-mathematics boundary for strong subadditivity. -/
structure StrongSubadditivityTheoremData {HA HB HC : Type _}
    [QuantumStateSpace HA] [QuantumStateSpace HB] [QuantumStateSpace HC]
    (T_BC : TensorProductSpace HB HC)
    (T_A_BC : TensorProductSpace HA T_BC.carrier)
    (ssa : StrongSubadditivityData T_BC T_A_BC) where
  inequality : ∀ rho : DensityOperator T_A_BC.carrier,
    StrongSubadditivityInequality ssa rho

/-- No-cloning theorem (Wootters-Zurek 1982, Dieks 1982).

    The obstruction below is proved from linearity plus tensor-product cross
    terms; no support token is needed for that finite algebraic core. -/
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

/-- In the concrete computational-basis qubit tensor product, cloning the
superposition `|0⟩+|1⟩` contains the cross terms `|01⟩` and `|10⟩`;
the incoherent sum of cloned basis states does not. -/
theorem qubitTensor_standardBasis_superposition_cross_terms :
    qubitTensorProduct.tensor (standardBasis.ket0 + standardBasis.ket1)
        (standardBasis.ket0 + standardBasis.ket1) ≠
      qubitTensorProduct.tensor standardBasis.ket0 standardBasis.ket0 +
        qubitTensorProduct.tensor standardBasis.ket1 standardBasis.ket1 := by
  intro h
  have hcoord := congrArg (fun v : QubitPair => v (1 : Fin 4)) h
  simp [qubitTensorProduct, qubitTensorBilinear, standardBasis,
    EuclideanSpace.single_apply] at hcoord
  have hrhs :
      ((EuclideanSpace.single (0 : Fin 4) (1 : ℂ) +
          EuclideanSpace.single (3 : Fin 4) (1 : ℂ) : QubitPair) (1 : Fin 4)) = 0 := by
    simp [EuclideanSpace.single_apply]
  exact one_ne_zero (hcoord.trans hrhs)

/-- Deleting-channel candidates acting on two-copy inputs.

No-deleting is a statement about reversible quantum dynamics, not arbitrary
linear maps that could throw away cross terms. The `preserves_inner` field is
the isometry requirement used in the obstruction theorem below. -/
structure DeletingMap (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) where
  /-- Candidate deleting map on two-copy states. -/
  map : T.carrier → T.carrier
  /-- Linearity constraint from quantum dynamics. -/
  linear : ∀ (a : ℂ) (ψ φ : T.carrier), map (a • ψ + φ) = a • map ψ + map φ
  /-- Reversible quantum dynamics preserves transition amplitudes. -/
  preserves_inner :
    ∀ ψ φ : T.carrier, @inner ℂ T.carrier _ (map ψ) (map φ) =
      @inner ℂ T.carrier _ ψ φ

/-- No universal deleting isometry can delete both members of a pair whose
transition amplitude is neither `0` nor `1`.

The proof is the standard inner-product obstruction: deleting would force
`⟪ψ,φ⟫^2 = ⟪ψ,φ⟫ ⟪blank,blank⟫`; for a normalized blank this says
`z^2 = z`, hence `z = 0` or `z = 1`. -/
theorem no_universal_deleter_from_overlap
  (T : TensorProductSpace H H)
  (ψ φ blank : H)
  (hblank_norm : @inner ℂ H _ blank blank = 1)
  (hoverlap_ne_zero : @inner ℂ H _ ψ φ ≠ 0)
  (hoverlap_ne_one : @inner ℂ H _ ψ φ ≠ 1) :
  ¬∃ (deleting : DeletingMap H T),
    ∀ (psi : H), deleting.map (T.tensor psi psi) = T.tensor psi blank := by
  intro h
  rcases h with ⟨deleting, hdelete⟩
  let z : ℂ := @inner ℂ H _ ψ φ
  have hinner := deleting.preserves_inner (T.tensor ψ ψ) (T.tensor φ φ)
  have hz_sq : z * z = z := by
    have hinner' :
        @inner ℂ T.carrier _ (T.tensor ψ blank) (T.tensor φ blank) =
          @inner ℂ T.carrier _ (T.tensor ψ ψ) (T.tensor φ φ) := by
      simpa [hdelete] using hinner
    have hcalc : z * (@inner ℂ H _ blank blank) = z * z := by
      simpa [z, T.inner_tensor] using hinner'
    rw [hblank_norm] at hcalc
    simpa using hcalc.symm
  have hfactor : z * (z - 1) = 0 := by
    calc
      z * (z - 1) = z * z - z := by ring
      _ = 0 := by rw [hz_sq]; ring
  cases mul_eq_zero.mp hfactor with
  | inl hz0 =>
      exact hoverlap_ne_zero (by simpa [z] using hz0)
  | inr hzminus =>
      have hz1 : z = 1 := sub_eq_zero.mp hzminus
      exact hoverlap_ne_one (by simpa [z] using hz1)

/-- No-broadcasting theorem (Barnum et al. 1996).

    This is a THEOREM (provable from quantum mechanics), not an axiom itself. -/
structure BroadcastingMap (H : Type _) [QuantumStateSpace H]
    (T : TensorProductSpace H H) where
  /-- Candidate broadcasting map on density operators. -/
  map : DensityOperator H → DensityOperator T.carrier

/-- No-broadcasting impossibility statement for the chosen tensor-product and
partial-trace interfaces. -/
def NoBroadcastingStatement
    (T : TensorProductSpace H H)
    (pt1 : PartialTrace1 T)
    (pt2 : PartialTrace2 T) : Prop :=
  ¬∃ (broadcast : BroadcastingMap H T),
    ∀ (rho : DensityOperator H),
      pt1.trace (broadcast.map rho) = rho ∧
      pt2.trace (broadcast.map rho) = rho

/-- Explicit imported-mathematics boundary for no-broadcasting. -/
structure NoBroadcastingTheoremData
    (T : TensorProductSpace H H)
    (pt1 : PartialTrace1 T)
    (pt2 : PartialTrace2 T) where
  no_broadcasting : NoBroadcastingStatement T pt1 pt2

end PhysicsLogic.QuantumInformation
