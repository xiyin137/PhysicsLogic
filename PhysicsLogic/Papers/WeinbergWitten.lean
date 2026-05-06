import PhysicsLogic.Assumptions
import PhysicsLogic.PaperLogic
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

/-! ## Paper metadata -/

def paperId : PaperId :=
  mkPaperId "paper.weinberg_witten.massless_particles.1980"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "WeinbergWitten1980" }
    title := "Limits on Massless Particles"
    authors := ["Steven Weinberg", "Edward Witten"]
    year := 1980
    venue := some "Physics Letters B"
    sourcePath :=
      some "references/papers/weinberg-witten-1980-massless-particles/weinberg-witten-1980-massless-particles.pdf"
    summary :=
      "No-go theorem constraining massless particles carrying Lorentz-covariant conserved currents or stress tensors." }

def currentBranchLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "current branch"
    "Normalized locator for the Lorentz-covariant conserved-current branch of the Weinberg-Witten theorem."

def stressBranchLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "stress-tensor branch"
    "Normalized locator for the Lorentz-covariant conserved-stress-tensor branch of the Weinberg-Witten theorem."

def currentBranchSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.current_branch_no_go_input"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.active
    source := some currentBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Current-branch boost/scaling input used as an explicit, traceable assumption in the source-faithful theorem; the active path now factors it through typed forward-limit and vector-rotation bridge data." }

def currentForwardLimitSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.current_forward_limit_bridge"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some currentBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Forward-limit continuity and charge-normalization bridge for promoting a nonzero current charge to a nonzero off-forward vector-current rotation mode." }

def stressRotationSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.stress_rotation_argument"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.active
    source := some stressBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Lean-proved off-forward rotation-weight argument for the stress-tensor branch." }

def stressForwardLimitSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.stress_forward_limit_bridge"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some stressBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Forward-limit continuity and momentum-normalization bridge for promoting the off-forward stress argument to the local stress-tensor no-go theorem." }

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

/-- Claim header for the current-branch spin bound no-go form. -/
def noCurrentChargeHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenNoCurrentChargeSpinGtHalf
    paper := paperId
    source := currentBranchLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
    summary :=
      "Massless particles with spin greater than 1/2 cannot carry a nonzero Lorentz-covariant conserved current charge." }

def spinOneNoCurrentChargeHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenSpinOneNoCurrentCharge
    paper := paperId
    source := currentBranchLocator
    role := ClaimRole.corollary
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
    dependencies := [noCurrentChargeHeader.id]
    summary :=
      "Massless spin-one particles cannot carry the nonzero current charge described by the current branch." }

def noLocalStressTensorHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenNoLocalStressTensorSpinGtOne
    paper := paperId
    source := stressBranchLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
    summary :=
      "Massless particles with spin greater than one cannot realize the local stress-tensor forward-limit data." }

def spinTwoNoLocalStressTensorHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenSpinTwoNoLocalStressTensor
    paper := paperId
    source := stressBranchLocator
    role := ClaimRole.corollary
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
    dependencies := [noLocalStressTensorHeader.id]
    summary :=
      "Massless spin-two particles cannot realize the local stress-tensor forward-limit data." }

def claimHeaders : List ClaimHeader :=
  [ noCurrentChargeHeader,
    spinOneNoCurrentChargeHeader,
    noLocalStressTensorHeader,
    spinTwoNoLocalStressTensorHeader ]

def theoremNames : List Lean.Name :=
  [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge,
    `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_forward_limit_bridge,
    `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_exact_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_component_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_rotation_bridge,
    `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_rotation_bridge,
    `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half,
    `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge,
    `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge,
    `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_energy_forward_limit_bridge,
    `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_exact_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_component_forward_limit_client,
    `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one,
    `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor,
    `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients,
    `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ]

/-- Faithfulness ledger for the current branch.

The active benchmark path now proves the no-charge obstruction from a
component-level `J^0` current forward-limit client.  The remaining
undischarged content is the analytic/local-QFT construction of that component
data, not the algebraic `{-1,0,1}` weight argument, the selector-to-mode
conversion, the component-client-to-bridge conversion, the nonzero
energy-current extraction, or the final contradiction. -/
def currentBranchFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client
    source := paperId
    paperLocation := "Current branch, normalized Section II locator"
    paperHypotheses :=
      [ { description := "Massless one-particle state and Lorentz-covariant current setup."
          leanParameter := `setup
          paperLocation := "Current branch setup"
          support := some currentBranchSupport.id },
        { description := "The target state has spin greater than one-half."
          leanParameter := `h_spin
          paperLocation := "Current branch high-spin target"
          support := some currentBranchSupport.id },
        { description := "Typed component-level J0 forward-limit client for the current branch."
          leanParameter := `client
          paperLocation := "Current branch forward-limit bridge"
          support := some currentForwardLimitSupport.id } ]
    paperGaps :=
      [ { description := "The vector representation weight argument is a Lean theorem using allowed current weights {-1,0,1}."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound
          paperLocation := "Current branch rotation argument"
          closedBy :=
            some
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound },
        { description := "The current forward-limit bridge records the off-forward sequence, energy-current mode continuity, and charge normalization as explicit typed data."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge
          paperLocation := "Current branch forward-limit bridge"
          closedBy := none },
        { description := "The component current forward-limit client narrows the analytic boundary to an off-forward family with a pointwise J0 matrix-element law."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient
          paperLocation := "Current branch forward-limit bridge"
          closedBy := none },
        { description := "Lean derives the selected energy-current mode law from the component-level J0 identity."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient
          paperLocation := "Current branch forward-limit bridge"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient },
        { description := "The exact current forward-limit client remains the intermediate selected-mode interface derived from component data."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient
          paperLocation := "Current branch forward-limit bridge"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient },
        { description := "Lean derives the current bridge convergence field from an exact energy-current mode law when such a client is supplied."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge
          paperLocation := "Current branch forward-limit bridge"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge },
        { description := "Lean composes the component J0 client directly into the sequence-based current bridge, avoiding an externally supplied exact-mode client in the active path."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge
          paperLocation := "Current branch forward-limit bridge"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge },
        { description := "From nonzero charge and the energy-current forward limit, Lean extracts a nonzero off-forward vector-current mode."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode
          paperLocation := "Current branch forward-limit bridge"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode },
        { description := "For component-level J0 clients, Lean performs the same nonzero off-forward extraction after constructing the current bridge."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode
          paperLocation := "Current branch forward-limit bridge"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode },
        { description := "The compact current rotation bridge remains visible as the exact interface consumed by the rotation-weight theorem."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge
          paperLocation := "Current branch rotation bridge"
          closedBy := none },
        { description := "The older source-faithful absorbed current no-go assumption remains tracked as the replacement target for the rotation-bridge path."
          capturedAs := .assumption AssumptionId.wwCurrentBranchHelicityBound
          paperLocation := "Current branch boost/scaling argument"
          closedBy := none },
        { description := "The high-spin no-current-charge contradiction is proved once the component-level current forward-limit client is supplied."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client
          paperLocation := "Current branch obstruction"
          closedBy :=
            some
              `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.smatrix_primary_observable_universal ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_forward_limit_bridge
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_exact_forward_limit_client
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_component_forward_limit_client
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_rotation_bridge
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_rotation_bridge) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_rotation_bridge
          kind := SiblingKind.corollary } ] }

/-- Faithfulness ledger for the theorem-bearing stress-tensor branch.

This records the exact boundary between the Lean-proved algebraic rotation
argument and the analytic/local-QFT hypotheses packaged by the component-level
`T^{00}` stress client. -/
def stressBranchFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
    source := paperId
    paperLocation := "Stress-tensor branch, normalized Section II locator"
    paperHypotheses :=
      [ { description := "Massless one-particle target state with spin greater than one."
          leanParameter := `h_spin
          paperLocation := "Stress-tensor branch setup"
          support := some stressRotationSupport.id },
        { description := "Local Lorentz-covariant stress-tensor data with a component-level T00 forward-limit client."
          leanParameter := `client
          paperLocation := "Stress-tensor branch forward-limit argument"
          support := some stressForwardLimitSupport.id } ]
    paperGaps :=
      [ { description := "Off-forward rotation argument is represented by the QFT/S-matrix stress-branch setup and proved algebraically in Lean."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound
          paperLocation := "Stress-tensor branch rotation argument"
          closedBy :=
            some `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound },
        { description := "Forward-limit continuity and local stress-tensor normalization are packaged as bridge data, not derived analytically here."
          capturedAs := .sourceClaim stressForwardLimitSupport.id
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy := none },
        { description := "The energy-energy bridge object is the theorem boundary for the analytic off-forward to forward step."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy := none },
        { description := "The component energy-stress forward-limit client narrows the stress analytic boundary to an off-forward family with a pointwise T00 matrix-element law."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy := none },
        { description := "Lean derives the selected energy-energy tensor mode law from the component-level T00 identity."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient },
        { description := "The exact energy-stress forward-limit client remains the intermediate selected-mode interface derived from component data."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient },
        { description := "Lean derives the energy-stress bridge convergence field from the exact T00 mode law when such a client is supplied."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge },
        { description := "Lean composes the component T00 client directly into the energy-energy stress bridge used by the active stress obstruction."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge },
        { description := "From the `T^{00}` on-shell momentum normalization, Lean extracts a nonzero off-forward tensor mode."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode },
        { description := "For component-level T00 clients, Lean performs the nonzero off-forward tensor-mode extraction after constructing the energy-stress bridge."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode },
        { description := "The high-spin stress-tensor contradiction is proved once the component-level energy-stress client is supplied."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
          paperLocation := "Stress-tensor branch obstruction"
          closedBy :=
            some
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client },
        { description := "The general stress forward-limit bridge remains visible as a reusable interface for non-energy tensor modes."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Smatrix.StressForwardLimitBridge
          paperLocation := "Stress-tensor branch forward-limit argument"
          closedBy := none } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.weinberg_witten_stress_tensor_hypothesis_optional,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.smatrix_primary_observable_universal ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_energy_forward_limit_bridge
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_exact_forward_limit_client
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
          kind := SiblingKind.gapClosure
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client) },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_component_forward_limit_client
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor
          kind := SiblingKind.corollary } ] }

/-- Reader-reconstruction status for the current benchmark file.

The stress branch is theorem-bearing, and both branches now prove their
obstructions from component-level `J^0` and `T^{00}` forward-limit clients.
The benchmark remains partial because those clients still package
analytic/local-QFT boundary data. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Paper.WeinbergWitten
    status := ReaderReconstructionStatus.partiallyReconstructible
    argumentChain :=
      [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_matrix_element_helicity_phase,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_mode_helicity_phase,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_double_helicity_weight,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.stress_branch_matrix_element_helicity_phase,
        `PhysicsLogic.Paper.WeinbergWitten.stress_branch_rotation_mode_helicity_phase,
        `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight,
        `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ]
    argumentLedger :=
      [ { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_matrix_element_helicity_phase
          kind := .derivation
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_matrix_element_helicity_phase ]
          supports := [currentBranchSupport.id] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_mode_helicity_phase
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_matrix_element_helicity_phase ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_mode_helicity_phase ]
          supports := [currentBranchSupport.id] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_double_helicity_weight
          kind := .derivation
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_mode_helicity_phase ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_double_helicity_weight ]
          supports := [currentBranchSupport.id] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_double_helicity_weight ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge ]
          supports := [currentBranchSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.vectorModeValue_energyCurrent_eq_component,
              `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_eq_component ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient ]
          supports := [currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge ]
          supports := [currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_nonzero,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.chargeNormalization_nonzero ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode ]
          supports := [currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge ]
          supports := [currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode,
              `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_nonzero,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.chargeNormalization_nonzero ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode ]
          supports := [currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.stress_branch_matrix_element_helicity_phase
          kind := .derivation
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_matrix_element_helicity_phase ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.stress_branch_rotation_mode_helicity_phase
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_matrix_element_helicity_phase ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_rotation_mode_helicity_phase ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight
          kind := .derivation
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_rotation_mode_helicity_phase ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight ]
          supports := [stressRotationSupport.id] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_rotation_mode_helicity_phase,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound ]
          supports := [stressRotationSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.tensorModeValue_energyEnergy_eq_component,
              `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_eq_component ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient ]
          supports := [stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge ]
          supports := [stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ]
          supports := [stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge ]
          supports := [stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge ] },
        { step :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode,
              `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero ]
          produces :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode ]
          supports := [stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound,
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id,
            stressRotationSupport.id, stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id,
            stressRotationSupport.id, stressForwardLimitSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ] } ]
    mainConclusionTheorem :=
      some `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients
    derivationTheorems :=
      [ `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivation ]
    contentBoundaries :=
      [ { item :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound
          kind := .derivedInLean
          supports := [currentBranchSupport.id] },
        { item := `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge
          kind := .sourceBoundary
          supports := [currentBranchSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge,
              .assumption AssumptionId.wwCurrentBranchHelicityBound ] },
        { item := `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge
          kind := .sourceBoundary
          supports := [currentForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge,
              .sourceClaim currentForwardLimitSupport.id,
              .assumption AssumptionId.wwCurrentBranchHelicityBound ] },
        { item := `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient
          kind := .sourceBoundary
          supports := [currentForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient,
              .sourceClaim currentForwardLimitSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.vectorModeValue_energyCurrent_eq_component
          kind := .derivedInLean
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_eq_component
          kind := .derivedInLean
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.vectorModeValue_energyCurrent_eq_component,
              `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_eq_component ]
          supports := [currentForwardLimitSupport.id] },
        { item := `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient
          kind := .sourceBoundary
          supports := [currentForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient,
              .sourceClaim currentForwardLimitSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient ]
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge ]
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_nonzero,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.chargeNormalization_nonzero ]
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_nonzero
          kind := .derivedInLean
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode,
              `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_nonzero,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.chargeNormalization_nonzero ]
          supports := [currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound,
              `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge ]
          supports := [currentBranchSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_rotation_bridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge ]
          supports := [currentBranchSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge,
              `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
              `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id] },
        { item := `PhysicsLogic.QFT.Smatrix.StressForwardLimitBridge
          kind := .sourceBoundary
          supports := [stressForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.StressForwardLimitBridge ] },
        { item := `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge
          kind := .sourceBoundary
          supports := [stressForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge,
              .sourceClaim stressForwardLimitSupport.id ] },
        { item := `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient
          kind := .sourceBoundary
          supports := [stressForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient,
              .sourceClaim stressForwardLimitSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.tensorModeValue_energyEnergy_eq_component
          kind := .derivedInLean
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_eq_component
          kind := .derivedInLean
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.tensorModeValue_energyEnergy_eq_component,
              `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_eq_component ]
          supports := [stressForwardLimitSupport.id] },
        { item := `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient
          kind := .sourceBoundary
          supports := [stressForwardLimitSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient,
              .sourceClaim stressForwardLimitSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient ]
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient,
              `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge ]
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero
          kind := .derivedInLean
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero ]
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode,
              `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero ]
          supports := [stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound,
              `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id] },
        { item :=
            `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound ]
          supports := [stressRotationSupport.id, stressForwardLimitSupport.id] },
        { item := `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivation
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ] },
        { item := `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client ] },
        { item := `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client ] } ]
    theoremInventory :=
      [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound,
        `PhysicsLogic.QFT.Smatrix.vectorModeValue_energyCurrent_eq_component,
        `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_eq_component,
        `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_nonzero,
        `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.chargeNormalization_nonzero,
        `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge.exists_nonzero_offForwardMode,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_rotation_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge_from_rotation_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half,
        `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge,
        `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound,
        `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight,
        `PhysicsLogic.QFT.Smatrix.tensorModeValue_energyEnergy_eq_component,
        `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_eq_component,
        `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero,
        `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_energy_forward_limit_bridge,
        `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_exact_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_component_forward_limit_client,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one,
        `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ]
    blockingGaps :=
      [ `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge,
        `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient,
        `PhysicsLogic.QFT.Smatrix.StressForwardLimitBridge ]
    blockingGapCaptures :=
      [ .theoremBoundary `PhysicsLogic.QFT.Smatrix.CurrentForwardLimitBridge,
        .theoremBoundary `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient,
        .theoremBoundary `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge,
        .theoremBoundary `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge,
        .theoremBoundary `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient,
        .theoremBoundary `PhysicsLogic.QFT.Smatrix.StressForwardLimitBridge,
        .assumption AssumptionId.wwCurrentBranchHelicityBound,
        .sourceClaim currentBranchSupport.id,
        .sourceClaim currentForwardLimitSupport.id,
        .sourceClaim stressForwardLimitSupport.id ]
    requiredLedgers :=
      [ `PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger,
        `PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger ] }

end PhysicsLogic.Paper.WeinbergWitten
