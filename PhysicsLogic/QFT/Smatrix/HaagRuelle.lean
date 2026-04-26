-- ModularPhysics/Core/QFT/Smatrix/HaagRuelle.lean
-- Haag-Ruelle Scattering Theory: Rigorous Construction of Asymptotic States
import PhysicsLogic.QFT.Smatrix.AsymptoticStates
import PhysicsLogic.QFT.Wightman
import PhysicsLogic.Assumptions
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.Smatrix

open SpaceTime Complex


/-!
# Haag-Ruelle Scattering Theory

The Haag-Ruelle theory provides a rigorous, non-perturbative construction
of asymptotic particle states and the S-matrix in relativistic QFT.

## Key features:
1. **NO interaction picture** (which doesn't exist non-perturbatively)
2. **NO adiabatic switching** (unphysical and leads to IR divergences)
3. Constructs asymptotic states directly from interacting field operators
4. Requires only Wightman axioms + mass gap + cluster decomposition

## References:
- Haag, "Quantum Field Theories with Composite Particles" (1958)
- Ruelle, "On the Asymptotic Condition in Quantum Field Theory" (1962)
- Hepp, "On the Connection between Wightman and LSZ QFT" (1966)
-/

/- ============= WAVE PACKETS WITH ENERGY-MOMENTUM SMEARING ============= -/

/-- Momentum-space test function f(p) supported near on-shell p² = m²

    For Haag-Ruelle theory, we need wave packets that:
    1. Are sharply peaked in momentum space near mass shell p² = m²
    2. Are smooth in position space (no sharp localization)
    3. Have compact support in momentum space (finite energy)

    The "velocity" of the wave packet is v⃗ = p⃗/E in the center. -/
structure MomentumSpaceWavePacket (m : InvariantMass) where
  /-- Smooth function f(p⃗) in 3-momentum space -/
  f : (Fin 3 → ℝ) → ℂ
  /-- Maximum momentum scale (compact support in momentum space). -/
  momentum_cutoff : MomentumNorm
  momentum_cutoff_positive : momentum_cutoff > 0
  /-- Uniform bound scale for wave-packet amplitude. -/
  amplitude_bound_scale : Dimless
  amplitude_bound_nonneg : amplitude_bound_scale ≥ 0
  /-- Amplitude bound (Schwartz-like decay). -/
  amplitude_bound : ∀ p : Fin 3 → ℝ, ‖f p‖ ≤ amplitude_bound_scale
  /-- Compact momentum support: outside the declared cutoff, the wave packet
      vanishes. -/
  support_within_cutoff : ∀ p : Fin 3 → ℝ,
    f p ≠ 0 → ‖p‖ ≤ momentum_cutoff.value
  /-- Normalization bound (ensures L² integrability) -/
  norm_bound : ℝ
  norm_positive : norm_bound > 0

/-- Position-space smearing: smooth function g(x) with compact support -/
structure PositionSpaceSmearing where
  /-- Smooth test function g(x⃗) in 3-space -/
  g : (Fin 3 → ℝ) → ℂ
  /-- Support radius in physical length units (compact spatial support). -/
  support_radius : LengthScale
  support_positive : support_radius > 0
  /-- Uniform bound scale for the smearing profile amplitude. -/
  amplitude_bound_scale : Dimless
  amplitude_bound_nonneg : amplitude_bound_scale ≥ 0
  /-- Amplitude bound. -/
  amplitude_bound : ∀ x : Fin 3 → ℝ, ‖g x‖ ≤ amplitude_bound_scale
  /-- Compact spatial support for equal-time smearing. -/
  support_within_radius : ∀ x : Fin 3 → ℝ,
    g x ≠ 0 → ‖x‖ ≤ support_radius.value

/- ============= HAAG-RUELLE THEORY DATA ============= -/

/-- Complete Haag-Ruelle scattering theory data.

    Given a relativistic QFT with mass gap, the Haag-Ruelle construction
    produces asymptotic particle states and the S-matrix non-perturbatively.

    The Hilbert space `H` is the interacting QFT Hilbert space
    (with norm `‖·‖` and scalar multiplication `•` from typeclasses).

    This structure bundles:
    - Smeared field operations and time evolution
    - Haag-Ruelle creation/annihilation operators
    - Asymptotic limits (existence as strong operator limits)
    - Canonical commutation relations for asymptotic operators
    - Fock space structure and Møller operators
    - S-matrix with unitarity and cluster decomposition
    - Asymptotic completeness -/
structure HaagRuelleData (H : Type*) [NormedAddCommGroup H] [Module ℂ H] where
  /-- Mass of the stable particle -/
  mass : InvariantMass
  /-- Mass gap: particle mass is positive -/
  mass_positive : mass > 0
  /-- Inner product on the interacting Hilbert space -/
  inner_H : H → H → ℂ

  /- === Smeared field operations === -/

  /-- Smeared field operator φ(f,t) = ∫ d³x f(x⃗) φ(x⃗,t)

      This is the field operator smeared in space at fixed time t.
      For wave packet f peaked at momentum p⃗, φ(f,t) approximately
      creates/annihilates a particle with momentum p⃗ at time t. -/
  smearedFieldAtTime : PositionSpaceSmearing → ℝ → (H → H)
  /-- Time evolution operator U(t) = e^{-iHt} -/
  time_evolved : (H → H) → ℝ → (H → H)
  /-- Time translation: U(s) φ(f,t) U†(s) = φ(f,t+s) -/
  time_translation : ∀ (f : PositionSpaceSmearing) (t s : ℝ),
    smearedFieldAtTime f (t + s) = time_evolved (smearedFieldAtTime f t) s

  /- === Haag-Ruelle creation/annihilation operators === -/

  /-- Haag-Ruelle approximation to creation operator a†(p⃗)

      A†(f,t) := ∫ d³x f(x⃗ - v⃗t) φ(x⃗,t) where v⃗ = p⃗/E.
      As t → ±∞, this becomes a true creation operator for
      asymptotic particles. The wave packet moves with velocity v⃗,
      so at large |t| it's far from the interaction region. -/
  haagRuelleCreation : MomentumSpaceWavePacket mass → ℝ → (H → H)
  /-- Haag-Ruelle annihilation operator (adjoint of creation) -/
  haagRuelleAnnihilation : MomentumSpaceWavePacket mass → ℝ → (H → H)
  /-- One-particle wave-packet pairing used in the asymptotic CCR. -/
  wavePacketInnerProduct :
    MomentumSpaceWavePacket mass → MomentumSpaceWavePacket mass → ℂ

  /- === Asymptotic limits (Haag-Ruelle theorem) === -/

  /-- Asymptotic in-creation operator: a_in†(f) := s-lim_{t → -∞} A†(f,t)

      THEOREM (Haag-Ruelle): Under mass gap + cluster decomposition,
      this strong operator limit exists. The convergence is:
      ‖A†(f,t)ψ - a_in†(f)ψ‖ → 0 as t → -∞ for all ψ ∈ ℋ. -/
  asymptotic_in_creation : ∀ (f : MomentumSpaceWavePacket mass),
    ∃ (a_in_dag : H → H),
      ∀ (ψ : H) (ε : ℝ), ε > 0 →
        ∃ (T : ℝ), T < 0 ∧ ∀ t : ℝ, t < T →
          ‖haagRuelleCreation f t ψ - a_in_dag ψ‖ < ε
  /-- Asymptotic out-creation operator (t → +∞) -/
  asymptotic_out_creation : ∀ (f : MomentumSpaceWavePacket mass),
    ∃ (a_out_dag : H → H),
      ∀ (ψ : H) (ε : ℝ), ε > 0 →
        ∃ (T : ℝ), T > 0 ∧ ∀ t : ℝ, t > T →
          ‖haagRuelleCreation f t ψ - a_out_dag ψ‖ < ε

  /- === Canonical commutation relations === -/

  /-- Asymptotic in-operators satisfy CCR: [a_in(f), a_in†(g)] = ⟨f|g⟩ · I

      This means asymptotic in-states form a Fock space of free particles! -/
  asymptotic_in_ccr : ∀ (f g : MomentumSpaceWavePacket mass)
    (a_in_f a_in_dag_g : H → H),
    ∀ (ψ : H),
      (a_in_f ∘ a_in_dag_g) ψ - (a_in_dag_g ∘ a_in_f) ψ =
        wavePacketInnerProduct f g • ψ
  /-- Asymptotic out-operators satisfy CCR -/
  asymptotic_out_ccr : ∀ (f g : MomentumSpaceWavePacket mass)
    (a_out_f a_out_dag_g : H → H),
    ∀ (ψ : H),
      (a_out_f ∘ a_out_dag_g) ψ - (a_out_dag_g ∘ a_out_f) ψ =
        wavePacketInnerProduct f g • ψ

  /- === Fock spaces and Møller operators === -/

  /-- Asymptotic in-Fock space: ℱ_in = ℂ|0⟩ ⊕ ⨁_{n≥1} ℋ_n

      Built from asymptotic in-creation operators.
      Isomorphic to a free particle Hilbert space. -/
  InFock : Type*
  /-- Asymptotic out-Fock space -/
  OutFock : Type*
  /-- Inner product on in-Fock space -/
  inner_on_in_fock : InFock → InFock → ℂ
  /-- Inner product on out-Fock space -/
  inner_on_out_fock : OutFock → OutFock → ℂ
  /-- Møller wave operator Ω₊ : ℱ_in → ℋ

      Maps asymptotic in-states to interacting states.
      This is an isometry (preserves inner product). -/
  moller_wave_in : InFock → H
  /-- Møller wave operator Ω₋ : ℱ_out → ℋ -/
  moller_wave_out : OutFock → H
  /-- Ω₊ is an isometry -/
  moller_wave_in_isometry : ∀ (ψ φ : InFock),
    inner_H (moller_wave_in ψ) (moller_wave_in φ) = inner_on_in_fock ψ φ

  /- === S-matrix === -/

  /-- S-matrix: ℱ_in → ℱ_out, defined by S = Ω₋† Ω₊

      S maps in-states to out-states:
      |p₁,...,pₙ,out⟩ = S |p₁,...,pₙ,in⟩

      This is the rigorous, non-perturbative definition. -/
  smatrix : InFock → OutFock
  /-- S-matrix is unitary (from isometry of Møller operators) -/
  smatrix_unitary : ∀ (ψ φ : InFock),
    inner_H (moller_wave_out (smatrix ψ)) (moller_wave_out (smatrix φ)) =
    inner_H (moller_wave_in ψ) (moller_wave_in φ)
  /-- Amplitude for two separated scattering clusters. -/
  separatedClusterAmplitude : ℕ → ℕ → LengthScale → ℂ
  /-- Amplitude of the left cluster by itself. -/
  leftClusterAmplitude : ℕ → ℂ
  /-- Amplitude of the right cluster by itself. -/
  rightClusterAmplitude : ℕ → ℂ
  /-- S-matrix cluster decomposition: factorizes for separated groups -/
  smatrix_cluster : ∀ (n k : ℕ) (_ : k < n),
    ∀ (ε : ℝ), ε > 0 →
      ∃ (R_min : LengthScale), R_min > 0 ∧
        ∀ (separation : LengthScale), separation > R_min →
          ‖separatedClusterAmplitude k (n - k) separation -
            leftClusterAmplitude k * rightClusterAmplitude (n - k)‖ < ε

  /- === Completeness and cluster property === -/

  /-- Cluster property: correlation functions factorize at large separations.
      This follows from Wightman cluster decomposition axiom. -/
  cluster_property : ∀ (n m : ℕ) (ε : ℝ), ε > 0 →
    ∃ (R : LengthScale), R > 0 ∧
      ∀ (separation : LengthScale), separation > R →
        ‖separatedClusterAmplitude n m separation -
          leftClusterAmplitude n * rightClusterAmplitude m‖ < ε
  /-- Asymptotic completeness: every state is scattering or bound.

      ℋ = Range(Ω₊) ⊕ ℋ_bound
      Either ψ can be approximated by scattering states,
      or ψ is orthogonal to all scattering states (bound state). -/
  completeness : ∀ (ψ : H) (ε : ℝ), ε > 0 →
    (∃ (φ_in : InFock),
      ‖inner_H ψ ψ‖ - ‖inner_H ψ (moller_wave_in φ_in)‖ < ε) ∨
    (∀ (φ_in : InFock), inner_H ψ (moller_wave_in φ_in) = 0)

/- ============= CONNECTION TO LSZ ============= -/

/-- Haag-Ruelle theory reproduces LSZ reduction formula

    The S-matrix elements computed via Haag-Ruelle construction
    agree with those from LSZ reduction formula.

    This is the consistency check: both methods give the same S-matrix,
    but Haag-Ruelle is more rigorous (no perturbation theory assumptions). -/
def haag_ruelle_equals_lsz_via_assumption {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (hr : HaagRuelleData H)
    (n k : ℕ)
    (p_in : Fin n → OnShellMomentum hr.mass)
    (p_out : Fin k → OnShellMomentum hr.mass)
    (haagRuelleAmplitude lszAmplitude :
      (Fin n → OnShellMomentum hr.mass) →
        (Fin k → OnShellMomentum hr.mass) → ℂ)
    (h_phys :
      PhysicsLogic.MathSupportAssumption
        PhysicsLogic.AssumptionId.haagRuelleEqualsLsz
        (haagRuelleAmplitude p_in p_out = lszAmplitude p_in p_out)) :
  haagRuelleAmplitude p_in p_out = lszAmplitude p_in p_out := by
  exact h_phys.proof

end PhysicsLogic.QFT.Smatrix
