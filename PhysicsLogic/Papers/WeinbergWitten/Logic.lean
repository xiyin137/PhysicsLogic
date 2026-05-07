import PhysicsLogic.Assumptions
import PhysicsLogic.Papers.WeinbergWitten.Supports
import PhysicsLogic.Symmetries.Lorentz
import PhysicsLogic.Symmetries.Poincare
import PhysicsLogic.Symmetries.Representations
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import PhysicsLogic.QFT.Wightman
import PhysicsLogic.QFT.Smatrix
import PhysicsLogic.QFT.PathIntegral
import PhysicsLogic.Quantum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.Tactic.Linarith

/-!
# Weinberg-Witten theorem

This module formalizes the logical core of the Weinberg-Witten no-go theorem
(Weinberg & Witten, Phys. Lett. B 96 (1980) 59).

## Theorem statements

1. **Current branch**: A massless one-particle state carrying nonzero charge
   of a Lorentz-covariant conserved 4-current must have helicity `|h| ≤ 1/2`.
2. **Stress branch**: A massless one-particle state with a nonzero rotation
   eigenmode of an off-forward Lorentz-covariant conserved stress-tensor matrix
   element must have helicity `|h| ≤ 1`.

## Formalization strategy

The current branch preserves the source-faithful assumption-form theorem, and
also exposes a vector-rotation sibling theorem that derives the `|h| ≤ 1/2`
bound once a typed current-rotation bridge is supplied.

The stress branch is split into two pieces.

1. The algebraic rotation argument from the stringbook prologue is proved in
   Lean: in a frame with `\vec p' = -\vec p`, the matrix element
   `⟨p', h| T_{μν}(0) |p, h⟩` picks up the helicity phase `e^{2 i h θ}` from
   the states, while an explicit nonzero tensor rotation eigenmode only allows
   rotation weights `0, ±1, ±2`. This yields `|h| ≤ 1`.
2. The final analytic bridge is recorded as typed sequence data and, on the
   active path, as component-level `J^0`/`T^{00}` client records whose selected
   mode laws are derived in Lean. These clients still supply the local-QFT
   off-forward families; the obstruction theorems derive the final no-go
   consequences once that data is supplied.

The structures connect to the project's QFT library:
- `PureState H` and `OnShellMomentum` for one-particle states
- `FieldDistribution H 4` for operator-valued current/stress distributions
- `WightmanQFT`, `NoetherCurrentData`, and `ContinuousSymmetry` for the operator
  and path-integral interfaces
- `SourceClaimFor` with `AssumptionId` for traceable unresolved source inputs
-/

namespace PhysicsLogic.Paper.WeinbergWitten

open PhysicsLogic PhysicsLogic.Symmetries PhysicsLogic.Quantum SpaceTime
open PhysicsLogic.QFT.Smatrix PhysicsLogic.QFT.Wightman PhysicsLogic.QFT.PathIntegral
open PhysicsLogic.PaperLogic
open scoped ComplexConjugate

set_option autoImplicit false

/-! ## Reusable QFT interfaces

Massless-particle, current, stress-tensor, tensor-rotation, and forward-limit
bridge interfaces for this no-go argument now live in
`PhysicsLogic.QFT.Smatrix.WeinbergWitten`.  The paper benchmark keeps the
source metadata and theorem-carrier wrappers here, while reusable physics
objects are owned by the QFT/S-matrix library.
-/

/-! ## Current branch consequences -/

/-- The rotation actions on the incoming and outgoing states produce the
helicity phase `e^{2 i h θ}` for the off-forward current matrix element. -/
theorem current_branch_matrix_element_helicity_phase
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationFrameSetup H)
    (μ : Fin 4) (θ : ℝ) :
    setup.rotatedCurrentMatrixElement μ θ =
      rotationPhase (2 * setup.state.helicity) θ *
        setup.currentMatrixElement μ setup.statePrime.ket setup.state.ket := by
  unfold CurrentRotationFrameSetup.rotatedCurrentMatrixElement Quantum.innerProduct
  rw [setup.outgoingRotation.rotatedState_vec, setup.incomingRotation.rotatedState_vec]
  rw [SmearedFieldOperator.apply_smul, inner_smul_left, inner_smul_right]
  have hphase :
      star (rotationPhase (-setup.statePrime.helicity) θ) *
          rotationPhase setup.state.helicity θ =
        rotationPhase (2 * setup.state.helicity) θ := by
    have hstar :
        star (rotationPhase (-setup.statePrime.helicity) θ) =
          rotationPhase setup.state.helicity θ := by
      simpa [setup.sameHelicity] using
        star_rotationPhase (-setup.statePrime.helicity) θ
    calc
      star (rotationPhase (-setup.statePrime.helicity) θ) *
          rotationPhase setup.state.helicity θ =
          rotationPhase setup.state.helicity θ *
            rotationPhase setup.state.helicity θ := by
            rw [hstar]
      _ = rotationPhase (setup.state.helicity + setup.state.helicity) θ :=
            rotationPhase_add setup.state.helicity setup.state.helicity θ
      _ = rotationPhase (2 * setup.state.helicity) θ := by
            simp [two_mul]
  calc
    star (rotationPhase (-setup.statePrime.helicity) θ) *
        (rotationPhase setup.state.helicity θ *
          innerProduct setup.statePrime.ket.vec
            (((setup.currentField μ).toSmeared setup.matrixElementFromCurrent.smearing).apply
              setup.state.ket.vec))
      = (star (rotationPhase (-setup.statePrime.helicity) θ) *
          rotationPhase setup.state.helicity θ) *
          innerProduct setup.statePrime.ket.vec
            (((setup.currentField μ).toSmeared setup.matrixElementFromCurrent.smearing).apply
              setup.state.ket.vec) := by
          ac_rfl
    _ = rotationPhase (2 * setup.state.helicity) θ *
          innerProduct setup.statePrime.ket.vec
            (((setup.currentField μ).toSmeared setup.matrixElementFromCurrent.smearing).apply
              setup.state.ket.vec) := by
          rw [hphase]
    _ = rotationPhase (2 * setup.state.helicity) θ *
          setup.currentMatrixElement μ setup.statePrime.ket setup.state.ket := by
          rw [setup.matrixElementFromCurrent.matrix_element_eq μ]

/-- The state-induced helicity phase extends from individual vector-current
components to the chosen vector rotation eigenmode. -/
theorem current_branch_rotation_mode_helicity_phase
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationFrameSetup H) (θ : ℝ) :
    rotatedVectorModeValue
        setup.vectorMode.coeff
        setup.rotatedCurrentMatrixElement θ =
      rotationPhase (2 * setup.state.helicity) θ *
        vectorModeValue
          setup.vectorMode.coeff
          setup.currentMatrixElement
          setup.statePrime.ket
          setup.state.ket := by
  unfold rotatedVectorModeValue vectorModeValue
  simp_rw [current_branch_matrix_element_helicity_phase]
  calc
    ∑ μ,
        setup.vectorMode.coeff μ *
          (rotationPhase (2 * setup.state.helicity) θ *
            setup.currentMatrixElement μ setup.statePrime.ket setup.state.ket)
      =
        ∑ μ,
          rotationPhase (2 * setup.state.helicity) θ *
            (setup.vectorMode.coeff μ *
              setup.currentMatrixElement μ setup.statePrime.ket setup.state.ket) := by
          refine Finset.sum_congr rfl ?_
          intro μ _
          ac_rfl
    _ =
        rotationPhase (2 * setup.state.helicity) θ *
          ∑ μ,
            setup.vectorMode.coeff μ *
              setup.currentMatrixElement μ setup.statePrime.ket setup.state.ket := by
          rw [← Finset.mul_sum]

/-- A nonzero vector-current rotation eigenmode forces `2 h` to be one of the
allowed vector weights `-1, 0, 1`. -/
theorem current_branch_double_helicity_weight
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationBranchSetup H) :
    ∃ w : VectorRotationWeight, 2 * setup.state.helicity = w.toReal := by
  let w := setup.vectorMode.weight
  refine ⟨w, ?_⟩
  apply equal_weights_of_nonzero_rotation_component setup.vectorMode_nonzero
  intro θ
  have h_vector :
      rotatedVectorModeValue
          setup.vectorMode.coeff
          setup.rotatedCurrentMatrixElement θ =
        rotationPhase w.toReal θ *
          vectorModeValue
            setup.vectorMode.coeff
            setup.currentMatrixElement
            setup.statePrime.ket
            setup.state.ket := by
    simpa [CurrentRotationBranchSetup.rotatedCurrentMatrixElement] using
      setup.vectorMode.mode_rotation θ
  calc
    rotationPhase (2 * setup.state.helicity) θ *
        vectorModeValue
          setup.vectorMode.coeff
          setup.currentMatrixElement
          setup.statePrime.ket
          setup.state.ket
      =
        rotatedVectorModeValue
          setup.vectorMode.coeff
          setup.rotatedCurrentMatrixElement θ := by
          symm
          exact current_branch_rotation_mode_helicity_phase
            setup.toCurrentRotationFrameSetup θ
    _ = rotationPhase w.toReal θ *
        vectorModeValue
          setup.vectorMode.coeff
          setup.currentMatrixElement
          setup.statePrime.ket
          setup.state.ket :=
      h_vector

/-- Derived current-branch rotation bound: a nonzero vector-current eigenmode
forces `|h| ≤ 1/2`. -/
theorem current_branch_rotation_helicity_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationBranchSetup H) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) := by
  rcases current_branch_double_helicity_weight setup with ⟨w, hw⟩
  have h_weight_bound : |2 * setup.state.helicity| ≤ (1 : ℝ) := by
    rw [hw]
    cases w <;> norm_num [VectorRotationWeight.toReal]
  have h_abs_mul : |2 * setup.state.helicity| = 2 * |setup.state.helicity| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h_abs_mul] at h_weight_bound
  linarith

/-- Derived current-branch spin bound from a nonzero vector-current
rotation eigenmode. -/
theorem current_branch_rotation_spin_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationBranchSetup H) :
    setup.state.spin ≤ (1 / 2 : ℝ) := by
  calc
    setup.state.spin = |setup.state.helicity| := setup.state.spin_eq_abs_helicity
    _ ≤ (1 / 2 : ℝ) := current_branch_rotation_helicity_bound setup

/-- The vector-rotation branch closes the algebraic current no-go once a
paper-level current setup is bridged to a nonzero vector-current eigenmode
with the same helicity. -/
theorem current_weinberg_witten_no_go_from_rotation_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (bridge : CurrentRotationNoGoBridge setup) :
    CurrentWeinbergWittenNoGo setup := by
  refine ⟨?_⟩
  intro h_high
  have h_bound :=
    current_branch_rotation_helicity_bound bridge.rotationBranch
  rw [bridge.helicity_matches] at h_bound
  exfalso
  exact not_lt_of_ge h_bound h_high

/-- Current-branch helicity bound with the vector-rotation bridge supplied as
typed data instead of the old one-piece current no-go assumption. -/
theorem current_branch_helicity_bound_from_rotation_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (bridge : CurrentRotationNoGoBridge setup) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) := by
  by_contra h_not_bound
  have h_high : (1 / 2 : ℝ) < |setup.state.helicity| := lt_of_not_ge h_not_bound
  exact h_charge.chargeNonzero
    ((current_weinberg_witten_no_go_from_rotation_bridge setup bridge).charge_zero_of_high_helicity h_high)

/-- No-go form discharged from the explicit vector-rotation bridge rather than
the one-piece current no-go source assumption. -/
theorem no_current_charge_for_spin_gt_half_from_rotation_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin : setup.state.spin > (1 / 2 : ℝ))
    (bridge : CurrentRotationNoGoBridge setup) :
    ¬ CarriesNonzeroCurrentCharge setup := by
  intro h_charge
  have h_bound :
      |setup.state.helicity| ≤ (1 / 2 : ℝ) :=
    current_branch_helicity_bound_from_rotation_bridge setup h_charge bridge
  have h_spin_abs : setup.state.spin = |setup.state.helicity| :=
    setup.state.spin_eq_abs_helicity
  linarith

/-- Spin-1 corollary discharged from the explicit vector-rotation bridge. -/
theorem spin_one_no_current_charge_from_rotation_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin_one : setup.state.spin = 1)
    (bridge : CurrentRotationNoGoBridge setup) :
    ¬ CarriesNonzeroCurrentCharge setup :=
  no_current_charge_for_spin_gt_half_from_rotation_bridge
    setup (by linarith) bridge

/-- The current forward-limit bridge produces the current no-go carrier by
extracting a nonzero off-forward vector-current rotation mode from nonzero
charge and the energy-current forward limit. -/
theorem current_weinberg_witten_no_go_from_forward_limit_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (bridge : CurrentForwardLimitBridge setup) :
    CurrentWeinbergWittenNoGo setup := by
  rcases bridge.exists_nonzero_offForwardMode h_charge with ⟨n, h_nonzero⟩
  exact
    current_weinberg_witten_no_go_from_rotation_bridge setup
      (bridge.rotationNoGoBridgeAt n h_nonzero)

/-- Current-branch helicity bound discharged from the sequence-based
forward-limit bridge. -/
theorem current_branch_helicity_bound_from_forward_limit_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (bridge : CurrentForwardLimitBridge setup) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) := by
  rcases bridge.exists_nonzero_offForwardMode h_charge with ⟨n, h_nonzero⟩
  exact
    current_branch_helicity_bound_from_rotation_bridge
      setup h_charge (bridge.rotationNoGoBridgeAt n h_nonzero)

/-- No-go form discharged from the sequence-based current forward-limit bridge. -/
theorem no_current_charge_for_spin_gt_half_from_forward_limit_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin : setup.state.spin > (1 / 2 : ℝ))
    (bridge : CurrentForwardLimitBridge setup) :
    ¬ CarriesNonzeroCurrentCharge setup := by
  intro h_charge
  have h_bound :
      |setup.state.helicity| ≤ (1 / 2 : ℝ) :=
    current_branch_helicity_bound_from_forward_limit_bridge setup h_charge bridge
  have h_spin_abs : setup.state.spin = |setup.state.helicity| :=
    setup.state.spin_eq_abs_helicity
  linarith

/-- Spin-1 corollary discharged from the sequence-based current forward-limit
bridge. -/
theorem spin_one_no_current_charge_from_forward_limit_bridge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin_one : setup.state.spin = 1)
    (bridge : CurrentForwardLimitBridge setup) :
    ¬ CarriesNonzeroCurrentCharge setup :=
  no_current_charge_for_spin_gt_half_from_forward_limit_bridge
    setup (by linarith) bridge

/-- The current no-go carrier from an exact-mode forward-limit client.

The exact client supplies an off-forward sequence whose selected energy-current
mode is pointwise the displayed forward charge normalization; Lean derives the
sequence bridge before applying the paper obstruction. -/
theorem current_weinberg_witten_no_go_from_exact_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (client : ExactCurrentForwardLimitClient setup) :
    CurrentWeinbergWittenNoGo setup :=
  current_weinberg_witten_no_go_from_forward_limit_bridge
    setup h_charge
      (ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge client)

/-- Current-branch helicity bound from the exact-mode forward-limit client. -/
theorem current_branch_helicity_bound_from_exact_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (client : ExactCurrentForwardLimitClient setup) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) :=
  current_branch_helicity_bound_from_forward_limit_bridge
    setup h_charge
      (ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge client)

/-- No-go form discharged from the exact-mode current forward-limit client. -/
theorem no_current_charge_for_spin_gt_half_from_exact_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin : setup.state.spin > (1 / 2 : ℝ))
    (client : ExactCurrentForwardLimitClient setup) :
    ¬ CarriesNonzeroCurrentCharge setup :=
  no_current_charge_for_spin_gt_half_from_forward_limit_bridge
    setup h_spin
      (ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge client)

/-- Spin-1 corollary from the exact-mode current forward-limit client. -/
theorem spin_one_no_current_charge_from_exact_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin_one : setup.state.spin = 1)
    (client : ExactCurrentForwardLimitClient setup) :
    ¬ CarriesNonzeroCurrentCharge setup :=
  no_current_charge_for_spin_gt_half_from_exact_forward_limit_client
    setup (by linarith) client

/-- The current no-go carrier from component-level `J^0` forward-limit data. -/
theorem current_weinberg_witten_no_go_from_component_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (client : EnergyCurrentComponentForwardLimitClient setup) :
    CurrentWeinbergWittenNoGo setup := by
  rcases client.exists_nonzero_offForwardMode h_charge with ⟨n, h_nonzero⟩
  exact
    current_weinberg_witten_no_go_from_rotation_bridge setup
      ((EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge client).rotationNoGoBridgeAt
        n h_nonzero)

/-- Current-branch helicity bound from component-level `J^0` forward-limit data. -/
theorem current_branch_helicity_bound_from_component_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (client : EnergyCurrentComponentForwardLimitClient setup) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) := by
  rcases client.exists_nonzero_offForwardMode h_charge with ⟨n, h_nonzero⟩
  exact
    current_branch_helicity_bound_from_rotation_bridge setup h_charge
      ((EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge client).rotationNoGoBridgeAt
        n h_nonzero)

/-- No-go form discharged from component-level `J^0` forward-limit data. -/
theorem no_current_charge_for_spin_gt_half_from_component_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin : setup.state.spin > (1 / 2 : ℝ))
    (client : EnergyCurrentComponentForwardLimitClient setup) :
    ¬ CarriesNonzeroCurrentCharge setup := by
  intro h_charge
  have h_bound :
      |setup.state.helicity| ≤ (1 / 2 : ℝ) :=
    current_branch_helicity_bound_from_component_forward_limit_client
      setup h_charge client
  have h_spin_abs : setup.state.spin = |setup.state.helicity| :=
    setup.state.spin_eq_abs_helicity
  linarith

/-- Spin-1 corollary from component-level `J^0` forward-limit data. -/
theorem spin_one_no_current_charge_from_component_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin_one : setup.state.spin = 1)
    (client : EnergyCurrentComponentForwardLimitClient setup) :
    ¬ CarriesNonzeroCurrentCharge setup :=
  no_current_charge_for_spin_gt_half_from_component_forward_limit_client
    setup (by linarith) client

/-- Under the current-branch no-go claim, helicity is bounded by `1/2`. -/
theorem current_branch_helicity_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (h_no_go : SourceClaimFor
      AssumptionId.wwCurrentBranchHelicityBound
      (CurrentWeinbergWittenNoGo setup)) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) := by
  by_contra h_not_bound
  have h_high : (1 / 2 : ℝ) < |setup.state.helicity| := lt_of_not_ge h_not_bound
  exact h_charge.chargeNonzero (h_no_go.discharge.charge_zero_of_high_helicity h_high)

/-- Under the current-branch no-go claim, spin is bounded by `1/2`. -/
theorem current_branch_spin_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (h_no_go : SourceClaimFor
      AssumptionId.wwCurrentBranchHelicityBound
      (CurrentWeinbergWittenNoGo setup)) :
    setup.state.spin ≤ (1 / 2 : ℝ) := by
  calc
    setup.state.spin = |setup.state.helicity| := setup.state.spin_eq_abs_helicity
    _ ≤ (1 / 2 : ℝ) :=
      current_branch_helicity_bound setup h_charge h_no_go

/-- No-go form: a massless state with `spin > 1/2` cannot carry nonzero charge
of a Lorentz-covariant conserved current. -/
theorem no_current_charge_for_spin_gt_half
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin : setup.state.spin > (1 / 2 : ℝ))
    (h_no_go : SourceClaimFor
      AssumptionId.wwCurrentBranchHelicityBound
      (CurrentWeinbergWittenNoGo setup)) :
    ¬ CarriesNonzeroCurrentCharge setup := by
  intro h_charge
  linarith
    [current_branch_spin_bound setup h_charge h_no_go]

/-- Spin-1 corollary: a massless spin-1 particle cannot carry nonzero charge
of a Lorentz-covariant conserved current. -/
theorem spin_one_no_current_charge
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_spin_one : setup.state.spin = 1)
    (h_no_go : SourceClaimFor
      AssumptionId.wwCurrentBranchHelicityBound
      (CurrentWeinbergWittenNoGo setup)) :
    ¬ CarriesNonzeroCurrentCharge setup :=
  no_current_charge_for_spin_gt_half
    setup (by linarith) h_no_go

/-! ## Stress-tensor branch consequences -/

/-- The rotation actions on the incoming and outgoing states produce the
helicity phase `e^{2 i h θ}` for the off-forward stress-tensor matrix
element. -/
theorem stress_branch_matrix_element_helicity_phase
    {H : Type _} [QuantumStateSpace H]
    (setup : StressRotationFrameSetup H)
    (μ ν : Fin 4) (θ : ℝ) :
    setup.rotatedStressMatrixElement μ ν θ =
      rotationPhase (2 * setup.state.helicity) θ *
        setup.stressMatrixElement μ ν setup.statePrime.ket setup.state.ket := by
  unfold StressRotationFrameSetup.rotatedStressMatrixElement Quantum.innerProduct
  rw [setup.outgoingRotation.rotatedState_vec, setup.incomingRotation.rotatedState_vec]
  rw [SmearedFieldOperator.apply_smul, inner_smul_left, inner_smul_right]
  have hphase :
      star (rotationPhase (-setup.statePrime.helicity) θ) *
          rotationPhase setup.state.helicity θ =
        rotationPhase (2 * setup.state.helicity) θ := by
    have hstar :
        star (rotationPhase (-setup.statePrime.helicity) θ) =
          rotationPhase setup.state.helicity θ := by
      simpa [setup.sameHelicity] using
        star_rotationPhase (-setup.statePrime.helicity) θ
    calc
      star (rotationPhase (-setup.statePrime.helicity) θ) *
          rotationPhase setup.state.helicity θ =
          rotationPhase setup.state.helicity θ *
            rotationPhase setup.state.helicity θ := by
            rw [hstar]
      _ = rotationPhase (setup.state.helicity + setup.state.helicity) θ :=
            rotationPhase_add setup.state.helicity setup.state.helicity θ
      _ = rotationPhase (2 * setup.state.helicity) θ := by
            simp [two_mul]
  calc
    star (rotationPhase (-setup.statePrime.helicity) θ) *
        (rotationPhase setup.state.helicity θ *
          innerProduct setup.statePrime.ket.vec
            (((setup.stressTensor μ ν).toSmeared setup.matrixElementFromTensor.smearing).apply
              setup.state.ket.vec))
      = (star (rotationPhase (-setup.statePrime.helicity) θ) *
          rotationPhase setup.state.helicity θ) *
          innerProduct setup.statePrime.ket.vec
            (((setup.stressTensor μ ν).toSmeared setup.matrixElementFromTensor.smearing).apply
              setup.state.ket.vec) := by
          ac_rfl
    _ = rotationPhase (2 * setup.state.helicity) θ *
          innerProduct setup.statePrime.ket.vec
            (((setup.stressTensor μ ν).toSmeared setup.matrixElementFromTensor.smearing).apply
              setup.state.ket.vec) := by
          rw [hphase]
    _ = rotationPhase (2 * setup.state.helicity) θ *
          setup.stressMatrixElement μ ν setup.statePrime.ket setup.state.ket := by
          rw [setup.matrixElementFromTensor.matrix_element_eq μ ν]

/-- The state-induced helicity phase extends from individual tensor components
to the chosen tensor rotation eigenmode. -/
theorem stress_branch_rotation_mode_helicity_phase
    {H : Type _} [QuantumStateSpace H]
    (setup : StressRotationFrameSetup H) (θ : ℝ) :
    rotatedTensorModeValue
        setup.tensorMode.coeff
        setup.rotatedStressMatrixElement θ =
      rotationPhase (2 * setup.state.helicity) θ *
        tensorModeValue
          setup.tensorMode.coeff
          setup.stressMatrixElement
          setup.statePrime.ket
          setup.state.ket := by
  unfold rotatedTensorModeValue tensorModeValue
  simp_rw [stress_branch_matrix_element_helicity_phase]
  calc
    ∑ μ, ∑ ν,
        setup.tensorMode.coeff μ ν *
          (rotationPhase (2 * setup.state.helicity) θ *
            setup.stressMatrixElement μ ν setup.statePrime.ket setup.state.ket)
      =
        ∑ μ, ∑ ν,
          rotationPhase (2 * setup.state.helicity) θ *
            (setup.tensorMode.coeff μ ν *
              setup.stressMatrixElement μ ν setup.statePrime.ket setup.state.ket) := by
          refine Finset.sum_congr rfl ?_
          intro μ _
          refine Finset.sum_congr rfl ?_
          intro ν _
          ac_rfl
    _ = ∑ μ,
          rotationPhase (2 * setup.state.helicity) θ *
            ∑ ν,
              setup.tensorMode.coeff μ ν *
                setup.stressMatrixElement μ ν setup.statePrime.ket setup.state.ket := by
          refine Finset.sum_congr rfl ?_
          intro μ _
          rw [← Finset.mul_sum]
    _ =
        rotationPhase (2 * setup.state.helicity) θ *
          ∑ μ, ∑ ν,
            setup.tensorMode.coeff μ ν *
              setup.stressMatrixElement μ ν setup.statePrime.ket setup.state.ket := by
          rw [← Finset.mul_sum]

/-- A nonzero tensor rotation eigenmode forces `2 h` to be one of the allowed
tensor weights `-2, -1, 0, 1, 2`. -/
theorem stress_branch_double_helicity_weight
    {H : Type _} [QuantumStateSpace H]
    (setup : StressBranchSetup H) :
    ∃ w : TensorRotationWeight, 2 * setup.state.helicity = w.toReal := by
  let w := setup.tensorMode.weight
  refine ⟨w, ?_⟩
  apply equal_weights_of_nonzero_rotation_component setup.tensorMode_nonzero
  intro θ
  have h_tensor :
      rotatedTensorModeValue
          setup.tensorMode.coeff
          setup.rotatedStressMatrixElement θ =
        rotationPhase w.toReal θ *
          tensorModeValue
            setup.tensorMode.coeff
            setup.stressMatrixElement
            setup.statePrime.ket
            setup.state.ket := by
    simpa [StressBranchSetup.rotatedStressMatrixElement] using
      setup.tensorMode.mode_rotation θ
  calc
    rotationPhase (2 * setup.state.helicity) θ *
        tensorModeValue
          setup.tensorMode.coeff
          setup.stressMatrixElement
          setup.statePrime.ket
          setup.state.ket
      =
        rotatedTensorModeValue
          setup.tensorMode.coeff
          setup.rotatedStressMatrixElement θ := by
          symm
          exact stress_branch_rotation_mode_helicity_phase
            setup.toStressRotationFrameSetup θ
    _ = rotationPhase w.toReal θ *
        tensorModeValue
          setup.tensorMode.coeff
          setup.stressMatrixElement
          setup.statePrime.ket
          setup.state.ket :=
      h_tensor

/-- Under the stringbook rotation argument, helicity is bounded by `1`. -/
theorem stress_branch_helicity_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : StressBranchSetup H) :
    |setup.state.helicity| ≤ (1 : ℝ) := by
  rcases stress_branch_double_helicity_weight setup with ⟨w, hw⟩
  have h_weight_bound : |2 * setup.state.helicity| ≤ (2 : ℝ) := by
    rw [hw]
    cases w <;> norm_num [TensorRotationWeight.toReal]
  have h_abs_mul : |2 * setup.state.helicity| = 2 * |setup.state.helicity| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h_abs_mul] at h_weight_bound
  linarith

/-- Under the stress-tensor branch, spin is bounded by `1`. -/
theorem stress_branch_spin_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : StressBranchSetup H) :
    setup.state.spin ≤ (1 : ℝ) := by
  calc
    setup.state.spin = |setup.state.helicity| := setup.state.spin_eq_abs_helicity
    _ ≤ (1 : ℝ) := stress_branch_helicity_bound setup

/-- No-go form: no stress-branch setup with a nonzero rotation eigenmode can
exist for a massless state with `spin > 1`. -/
theorem no_stress_rotation_eigenmode_for_spin_gt_one
    {H : Type _} [QuantumStateSpace H]
    (setup : StressBranchSetup H)
    (h_spin : setup.state.spin > (1 : ℝ)) :
    False := by
  linarith [stress_branch_spin_bound setup]

/-- Spin-2 corollary: no stress-branch setup with a nonzero rotation eigenmode
exists for a massless spin-2 particle in the Weinberg-Witten frame. -/
theorem spin_two_no_stress_rotation_eigenmode
    {H : Type _} [QuantumStateSpace H]
    (setup : StressBranchSetup H)
    (h_spin_two : setup.state.spin = 2) :
    False :=
  no_stress_rotation_eigenmode_for_spin_gt_one setup (by linarith)

/-- Final Weinberg-Witten stress-branch contradiction.

If a local stress tensor has a forward limit compatible with momentum
normalization and the chosen tensor mode varies continuously along some
off-forward sequence `p'_n → p`, then a massless particle with `spin > 1`
cannot realize that data. -/
theorem no_local_stress_tensor_for_spin_gt_one
    {H : Type _} [QuantumStateSpace H]
    (bridge : StressForwardLimitBridge H)
    (h_spin : bridge.targetState.spin > (1 : ℝ)) :
    False := by
  rcases bridge.exists_nonzero_offForwardMode with ⟨n, hn⟩
  let setup := bridge.branchSetupAt n hn
  have h_setup_spin : setup.state.spin > (1 : ℝ) := by
    dsimp [setup, StressForwardLimitBridge.branchSetupAt]
    simpa [bridge.incomingState_eq n] using h_spin
  exact no_stress_rotation_eigenmode_for_spin_gt_one setup h_setup_spin

/-- Spin-2 corollary for the full stress-tensor branch including the
forward-limit bridge. -/
theorem spin_two_no_local_stress_tensor
    {H : Type _} [QuantumStateSpace H]
    (bridge : StressForwardLimitBridge H)
    (h_spin_two : bridge.targetState.spin = 2) :
    False :=
  no_local_stress_tensor_for_spin_gt_one bridge (by linarith)

/-- Final stress-branch contradiction from the energy-energy forward-limit bridge.

The analytic/local-QFT sequence and continuity data are still supplied as bridge
fields, but the nonzero forward normalization is now the concrete `T^{00}`
on-shell momentum theorem rather than an arbitrary mode hypothesis. -/
theorem no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge
    {H : Type _} [QuantumStateSpace H]
    (bridge : EnergyStressForwardLimitBridge H)
    (h_spin : bridge.targetState.spin > (1 : ℝ)) :
    False := by
  rcases bridge.exists_nonzero_offForwardMode with ⟨n, hn⟩
  let setup := bridge.branchSetupAt n hn
  have h_setup_spin : setup.state.spin > (1 : ℝ) := by
    dsimp [setup, EnergyStressForwardLimitBridge.branchSetupAt]
    simpa [bridge.incomingState_eq n] using h_spin
  exact no_stress_rotation_eigenmode_for_spin_gt_one setup h_setup_spin

/-- Spin-2 corollary for the stress branch using the energy-energy forward-limit
bridge. -/
theorem spin_two_no_local_stress_tensor_from_energy_forward_limit_bridge
    {H : Type _} [QuantumStateSpace H]
    (bridge : EnergyStressForwardLimitBridge H)
    (h_spin_two : bridge.targetState.spin = 2) :
    False :=
  no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge
    bridge (by linarith)

/-- Final stress-branch contradiction from an exact-mode energy-stress client. -/
theorem no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (client : ExactEnergyStressForwardLimitClient H)
    (h_spin : client.targetState.spin > (1 : ℝ)) :
    False :=
  no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge
    (ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge client)
    h_spin

/-- Spin-2 corollary from the exact-mode energy-stress forward-limit client. -/
theorem spin_two_no_local_stress_tensor_from_exact_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (client : ExactEnergyStressForwardLimitClient H)
    (h_spin_two : client.targetState.spin = 2) :
    False :=
  no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client
    client (by linarith)

/-- Final stress-branch contradiction from component-level `T^{00}`
forward-limit data. -/
theorem no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (client : EnergyStressComponentForwardLimitClient H)
    (h_spin : client.targetState.spin > (1 : ℝ)) :
    False := by
  let bridge :=
    EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge client
  rcases client.exists_nonzero_offForwardMode with ⟨n, h_nonzero⟩
  let setup := bridge.branchSetupAt n h_nonzero
  have h_setup_spin : setup.state.spin > (1 : ℝ) := by
    have h_state : (bridge.offForward n).state = bridge.targetState :=
      bridge.incomingState_eq n
    have h_target : bridge.targetState = client.targetState := rfl
    dsimp [setup, EnergyStressForwardLimitBridge.branchSetupAt]
    rw [h_state, h_target]
    exact h_spin
  exact no_stress_rotation_eigenmode_for_spin_gt_one setup h_setup_spin

/-- Spin-2 corollary from component-level `T^{00}` forward-limit data. -/
theorem spin_two_no_local_stress_tensor_from_component_forward_limit_client
    {H : Type _} [QuantumStateSpace H]
    (client : EnergyStressComponentForwardLimitClient H)
    (h_spin_two : client.targetState.spin = 2) :
    False :=
  no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
    client (by linarith)

/-- Main Lean-visible derivation for the Weinberg-Witten paper benchmark.

The theorem displays both branches in one composed object: the current branch
derives the `|h| ≤ 1/2` bound from nonzero charge plus a sequence-based
current forward-limit bridge, and the
stress-tensor branch derives the spin-greater-than-one contradiction from the
off-forward rotation proof plus the energy-energy forward-limit bridge. -/
theorem weinbergWittenMainDerivation
    {H : Type _} [QuantumStateSpace H]
    (currentSetup : CurrentBranchSetup H)
    (currentCharge : CarriesNonzeroCurrentCharge currentSetup)
    (currentForwardBridge : CurrentForwardLimitBridge currentSetup)
    (stressBridge : EnergyStressForwardLimitBridge H)
    (stressSpinHigh : stressBridge.targetState.spin > (1 : ℝ)) :
    |currentSetup.state.helicity| ≤ (1 / 2 : ℝ) ∧ False := by
  rcases currentForwardBridge.exists_nonzero_offForwardMode currentCharge with
    ⟨currentForwardIndex, currentForwardModeNonzero⟩
  let currentBridge :=
    currentForwardBridge.rotationNoGoBridgeAt
      currentForwardIndex currentForwardModeNonzero
  have currentRotationBound :=
    current_branch_rotation_helicity_bound currentBridge.rotationBranch
  have currentBridgeMatchesPaperState :=
    currentBridge.helicity_matches
  have currentHelicityBound :=
    current_branch_helicity_bound_from_forward_limit_bridge
      currentSetup currentCharge currentForwardBridge
  have stressBranchObstruction :=
    no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge
      stressBridge stressSpinHigh
  exact ⟨currentHelicityBound, stressBranchObstruction⟩

/-- Main derivation with the forward-limit bridges derived from exact-mode
client records.

This is the active reconstruction theorem: the remaining paper/source boundary
is now the supply of exact off-forward client data, while the continuity bridge
fields used by the obstruction theorems are constructed in Lean. -/
theorem weinbergWittenMainDerivationFromExactClients
    {H : Type _} [QuantumStateSpace H]
    (currentSetup : CurrentBranchSetup H)
    (currentCharge : CarriesNonzeroCurrentCharge currentSetup)
    (currentClient : ExactCurrentForwardLimitClient currentSetup)
    (stressClient : ExactEnergyStressForwardLimitClient H)
    (stressSpinHigh : stressClient.targetState.spin > (1 : ℝ)) :
    |currentSetup.state.helicity| ≤ (1 / 2 : ℝ) ∧ False := by
  have currentForwardBridge :=
    ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge currentClient
  let stressBridge :=
    ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge stressClient
  have stressSpinHighBridge : stressBridge.targetState.spin > (1 : ℝ) := by
    simpa [stressBridge,
      ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge]
      using stressSpinHigh
  exact
    weinbergWittenMainDerivation
      currentSetup currentCharge currentForwardBridge stressBridge stressSpinHighBridge

/-- Main derivation with exact clients derived from component-level `J^0` and
`T^{00}` forward-limit records.

This is the active reconstruction theorem.  The remaining source boundary is
now the supply of component matrix-element identities along the off-forward
families; the selected-mode equalities and bridge convergence fields are
constructed in Lean. -/
theorem weinbergWittenMainDerivationFromComponentClients
    {H : Type _} [QuantumStateSpace H]
    (currentSetup : CurrentBranchSetup H)
    (currentCharge : CarriesNonzeroCurrentCharge currentSetup)
    (currentClient : EnergyCurrentComponentForwardLimitClient currentSetup)
    (stressClient : EnergyStressComponentForwardLimitClient H)
    (stressSpinHigh : stressClient.targetState.spin > (1 : ℝ)) :
    |currentSetup.state.helicity| ≤ (1 / 2 : ℝ) ∧ False := by
  have currentBridge :=
    EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge
      currentClient
  let stressBridge :=
    EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge
      stressClient
  have stressSpinHighBridge :
      stressBridge.targetState.spin > (1 : ℝ) := by
    simpa [stressBridge,
      EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge,
      EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient]
      using stressSpinHigh
  exact
    weinbergWittenMainDerivation
      currentSetup currentCharge currentBridge stressBridge stressSpinHighBridge

universe u

/-- Compact reader-facing argument spine for the Weinberg-Witten benchmark.

The fields expose the paper-level current and stress branches without the
faithfulness-ledger bookkeeping: rotation weights give helicity bounds,
component forward-limit clients feed the current/stress obstructions, and the
active main derivation composes both branches. -/
structure WeinbergWittenPaperArgument where
  currentRotationWeight :
    {H : Type u} → [QuantumStateSpace H] →
      (setup : CurrentRotationBranchSetup H) →
        ∃ w : VectorRotationWeight, 2 * setup.state.helicity = w.toReal
  currentRotationBound :
    {H : Type u} → [QuantumStateSpace H] →
      (setup : CurrentRotationBranchSetup H) →
        |setup.state.helicity| ≤ (1 / 2 : ℝ)
  currentComponentBound :
    {H : Type u} → [QuantumStateSpace H] →
      (setup : CurrentBranchSetup H) →
      CarriesNonzeroCurrentCharge setup →
      EnergyCurrentComponentForwardLimitClient setup →
        |setup.state.helicity| ≤ (1 / 2 : ℝ)
  currentComponentNoGo :
    {H : Type u} → [QuantumStateSpace H] →
      (setup : CurrentBranchSetup H) →
      setup.state.spin > (1 / 2 : ℝ) →
      EnergyCurrentComponentForwardLimitClient setup →
        ¬ CarriesNonzeroCurrentCharge setup
  stressRotationWeight :
    {H : Type u} → [QuantumStateSpace H] →
      (setup : StressBranchSetup H) →
        ∃ w : TensorRotationWeight, 2 * setup.state.helicity = w.toReal
  stressRotationBound :
    {H : Type u} → [QuantumStateSpace H] →
      (setup : StressBranchSetup H) →
        |setup.state.helicity| ≤ (1 : ℝ)
  stressComponentNoGo :
    {H : Type u} → [QuantumStateSpace H] →
      (client : EnergyStressComponentForwardLimitClient H) →
      client.targetState.spin > (1 : ℝ) →
        False
  componentMainDerivation :
    {H : Type u} → [QuantumStateSpace H] →
      (currentSetup : CurrentBranchSetup H) →
      CarriesNonzeroCurrentCharge currentSetup →
      EnergyCurrentComponentForwardLimitClient currentSetup →
      (stressClient : EnergyStressComponentForwardLimitClient H) →
      stressClient.targetState.spin > (1 : ℝ) →
        |currentSetup.state.helicity| ≤ (1 / 2 : ℝ) ∧ False

/-- The active compact Weinberg-Witten reader spine. -/
noncomputable def weinbergWittenPaperArgument : WeinbergWittenPaperArgument where
  currentRotationWeight := fun setup =>
    current_branch_double_helicity_weight setup
  currentRotationBound := fun setup =>
    current_branch_rotation_helicity_bound setup
  currentComponentBound := fun setup currentCharge currentClient =>
    current_branch_helicity_bound_from_component_forward_limit_client
      setup currentCharge currentClient
  currentComponentNoGo := fun setup spinHigh currentClient =>
    no_current_charge_for_spin_gt_half_from_component_forward_limit_client
      setup spinHigh currentClient
  stressRotationWeight := fun setup =>
    stress_branch_double_helicity_weight setup
  stressRotationBound := fun setup =>
    stress_branch_helicity_bound setup
  stressComponentNoGo := fun client spinHigh =>
    no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
      client spinHigh
  componentMainDerivation :=
    fun currentSetup currentCharge currentClient stressClient stressSpinHigh =>
      weinbergWittenMainDerivationFromComponentClients
        currentSetup currentCharge currentClient stressClient stressSpinHigh


end PhysicsLogic.Paper.WeinbergWitten
