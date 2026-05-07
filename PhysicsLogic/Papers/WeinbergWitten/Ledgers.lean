import PhysicsLogic.Papers.WeinbergWitten.Logic

namespace PhysicsLogic.Paper.WeinbergWitten

open PhysicsLogic PhysicsLogic.Symmetries PhysicsLogic.Quantum SpaceTime
open PhysicsLogic.QFT.Smatrix PhysicsLogic.QFT.Wightman PhysicsLogic.QFT.PathIntegral
open PhysicsLogic.PaperLogic
open scoped ComplexConjugate

set_option autoImplicit false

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
    benchmark := `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenPaperArgument
    status := ReaderReconstructionStatus.partiallyReconstructible
    argumentChain :=
      [ `PhysicsLogic.Paper.WeinbergWitten.WeinbergWittenPaperArgument,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenPaperArgument,
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_matrix_element_helicity_phase,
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
                `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ] },
        { step :=
            `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenPaperArgument
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_double_helicity_weight,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ]
          produces :=
            [ `PhysicsLogic.Paper.WeinbergWitten.WeinbergWittenPaperArgument,
              `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenPaperArgument ]
          supports := [currentBranchSupport.id, currentForwardLimitSupport.id,
            stressRotationSupport.id, stressForwardLimitSupport.id] } ]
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
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client ] },
        { item := `PhysicsLogic.Paper.WeinbergWitten.WeinbergWittenPaperArgument
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.current_branch_double_helicity_weight,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_rotation_helicity_bound,
              `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_double_helicity_weight,
              `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound,
              `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client,
              `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ] },
        { item := `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenPaperArgument
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Paper.WeinbergWitten.WeinbergWittenPaperArgument,
              `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ] } ]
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
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients,
        `PhysicsLogic.Paper.WeinbergWitten.WeinbergWittenPaperArgument,
        `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenPaperArgument ]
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
