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

The current branch still packages the hard QFT step as an explicit no-go
proposition, accessed through `PhysicsAssumption`.

The stress branch is split into two pieces.

1. The algebraic rotation argument from the stringbook prologue is proved in
   Lean: in a frame with `\vec p' = -\vec p`, the matrix element
   `⟨p', h| T_{μν}(0) |p, h⟩` picks up the helicity phase `e^{2 i h θ}` from
   the states, while an explicit nonzero tensor rotation eigenmode only allows
   rotation weights `0, ±1, ±2`. This yields `|h| ≤ 1`.
2. The final analytic bridge is recorded as typed sequence data:
   a family `p'_n → p` of off-forward rotation-frame setups together with
   continuity of a chosen tensor mode and the forward-limit normalization
   `⟨p', h|T_{μν}(0)|p, h⟩ → p_μ p_ν / ((2π)^3 p^0)`. This yields the final
   contradiction for local stress tensors when `spin > 1`.

The structures connect to the project's QFT library:
- `PureState H` and `OnShellMomentum` for one-particle states
- `FieldDistribution H 4` for operator-valued current/stress distributions
- `WightmanQFT`, `NoetherCurrentData`, and `ContinuousSymmetry` for the operator
  and path-integral interfaces
- `PhysicsAssumption` with `AssumptionId` for traceable unresolved inputs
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
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
    summary :=
      "Current-branch boost/scaling input used as an explicit, traceable assumption in this formalization." }

def stressRotationSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.stress_rotation_argument"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.active
    source := some stressBranchLocator
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
    summary :=
      "Lean-proved off-forward rotation-weight argument for the stress-tensor branch." }

def stressForwardLimitSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.stress_forward_limit_bridge"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some stressBranchLocator
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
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

/-- Under the current-branch no-go claim, helicity is bounded by `1/2`. -/
theorem current_branch_helicity_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (h_no_go : PhysicsAssumption
      AssumptionId.wwCurrentBranchHelicityBound
      (CurrentWeinbergWittenNoGo setup)) :
    |setup.state.helicity| ≤ (1 / 2 : ℝ) := by
  by_contra h_not_bound
  have h_high : (1 / 2 : ℝ) < |setup.state.helicity| := lt_of_not_ge h_not_bound
  exact h_charge (h_no_go.proof h_high)

/-- Under the current-branch no-go claim, spin is bounded by `1/2`. -/
theorem current_branch_spin_bound
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentBranchSetup H)
    (h_charge : CarriesNonzeroCurrentCharge setup)
    (h_no_go : PhysicsAssumption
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
    (h_no_go : PhysicsAssumption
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
    (h_no_go : PhysicsAssumption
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
    rw [star_rotationPhase, neg_neg, rotationPhase_add, setup.sameHelicity]
    congr 1
    ring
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
          ring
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
          ring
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
    exact TensorRotationWeight.abs_toReal_le_two w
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
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
    supports := [currentBranchSupport.id]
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
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
    supports := [currentBranchSupport.id]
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
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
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
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
    supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
    dependencies := [noLocalStressTensorHeader.id]
    summary :=
      "Massless spin-two particles cannot realize the local stress-tensor forward-limit data." }

def dependencyGraph : DependencyGraph :=
  { nodes :=
      [ DependencyEndpoint.claim noCurrentChargeHeader.id,
        DependencyEndpoint.claim spinOneNoCurrentChargeHeader.id,
        DependencyEndpoint.claim noLocalStressTensorHeader.id,
        DependencyEndpoint.claim spinTwoNoLocalStressTensorHeader.id,
        DependencyEndpoint.support currentBranchSupport.id,
        DependencyEndpoint.support stressRotationSupport.id,
        DependencyEndpoint.support stressForwardLimitSupport.id ]
    edges :=
      [ { source := DependencyEndpoint.claim noCurrentChargeHeader.id
          target := DependencyEndpoint.support currentBranchSupport.id
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim spinOneNoCurrentChargeHeader.id
          target := DependencyEndpoint.claim noCurrentChargeHeader.id
          kind := DependencyKind.uses },
        { source := DependencyEndpoint.claim noLocalStressTensorHeader.id
          target := DependencyEndpoint.support stressRotationSupport.id
          kind := DependencyKind.uses },
        { source := DependencyEndpoint.claim noLocalStressTensorHeader.id
          target := DependencyEndpoint.support stressForwardLimitSupport.id
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim spinTwoNoLocalStressTensorHeader.id
          target := DependencyEndpoint.claim noLocalStressTensorHeader.id
          kind := DependencyKind.uses } ]
    notes :=
      "Weinberg-Witten theorem-carrier graph: current branch uses one explicit QFT assumption; stress branch has a Lean-proved rotation step plus a typed forward-limit bridge." }

def coverage : PaperCoverage :=
  { paper := paperId
    maturity := Maturity.logicComplete
    sections :=
      [ { locator := currentBranchLocator
          representedClaims :=
            [ noCurrentChargeHeader.id,
              spinOneNoCurrentChargeHeader.id ]
          representedSupports := [currentBranchSupport.id]
          maturity := Maturity.logicComplete },
        { locator := stressBranchLocator
          representedClaims :=
            [ noLocalStressTensorHeader.id,
              spinTwoNoLocalStressTensorHeader.id ]
          representedSupports :=
            [ stressRotationSupport.id,
              stressForwardLimitSupport.id ]
          maturity := Maturity.logicComplete } ]
    claims :=
      [ noCurrentChargeHeader.id,
        spinOneNoCurrentChargeHeader.id,
        noLocalStressTensorHeader.id,
        spinTwoNoLocalStressTensorHeader.id ]
    supports :=
      [ currentBranchSupport.id,
        stressRotationSupport.id,
        stressForwardLimitSupport.id ]
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wightman,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_smatrix ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_microcausality]
    omittedMaterial :=
      [ "Page-level source locator refinement against the cached PDF." ]
    notes :=
      "Theorem-carrier benchmark with typed manifest; reusable massless-state and stress-rotation interfaces are imported from QFT/Smatrix." }

def manifest : PaperFileManifest :=
  { paper := paper
    maturity := PaperMaturity.theoremCarrier
    declaredUniverseCount := 0
    coverage := coverage
    claims :=
      [ { header := noCurrentChargeHeader
          statementAnchor := some `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half },
        { header := spinOneNoCurrentChargeHeader
          statementAnchor := some `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge },
        { header := noLocalStressTensorHeader
          statementAnchor := some `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one },
        { header := spinTwoNoLocalStressTensorHeader
          statementAnchor := some `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor } ]
    bridges := []
    graph := dependencyGraph
    reusableTypeDebt := []
    theorems :=
      [ `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half,
        `PhysicsLogic.Paper.WeinbergWitten.spin_one_no_current_charge,
        `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one,
        `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor ]
    claims_listed_in_coverage := by
      rfl
    declaredUniverseCount_within_maturity := by
      decide
    theoremCarrier_claim_anchors_listed := by
      intro _
      rfl
    theoremCarrier_no_reusableTypeDebt := by
      intro _
      rfl }

end PhysicsLogic.Paper.WeinbergWitten
