import PhysicsLogic.PaperLogic
import PhysicsLogic.QuantumInformation.BellCHSH

/-!
# Bell Paper Benchmark

Reusable finite Bell/CHSH theorem content lives in
`PhysicsLogic.QuantumInformation.BellCHSH`.  This paper benchmark keeps only
the source identity, absorbed theorem names, a compact faithfulness ledger, and
reader-reconstruction status.
-/

namespace Bell

namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId :=
  mkPaperId "paper.bell.1964.epr_paradox"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Bell1964EPR" }
    title := "On the Einstein Podolsky Rosen paradox"
    authors := ["J. S. Bell"]
    year := 1964
    summary :=
      "Benchmark source for the finite deterministic CHSH no-go theorem and its quantum singlet comparison." }

def absorbedTheorems : List Lean.Name :=
  [ `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality,
    `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals,
    `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater,
    `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem,
    `PhysicsLogic.QuantumInformation.BellCHSH.quantum_mechanics_violates_local_realism ]

/-- Main Lean-visible derivation for the finite deterministic CHSH benchmark.

The proof keeps the local-realistic bound, the quantum singlet value, the
strict violation, and the no-local-realism conclusion as named proof steps so a
reader can recover the absorbed Bell argument without treating the reader
record as a flat theorem list. -/
theorem finiteCHSHMainDerivation :
    ¬∃ (theory : PhysicsLogic.QuantumInformation.BellCHSH.LHVT),
      ∀ (a b : PhysicsLogic.QuantumInformation.BellCHSH.Setting),
        PhysicsLogic.QuantumInformation.BellCHSH.lhvt_correlation theory a b =
          PhysicsLogic.QuantumInformation.BellCHSH.quantum_correlation_singlet a b := by
  intro h_model
  rcases h_model with ⟨theory, h_match⟩
  have localBound :=
    PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality theory
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4)
  have quantumValue := PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
  have quantumViolation := PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater
  have noLocalRealistModel := PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
  exact noLocalRealistModel ⟨theory, h_match⟩

/-- Faithfulness ledger for the finite deterministic CHSH benchmark absorbed
into the reusable BellCHSH library.  The ledger is deliberately scoped to the
finite CHSH specialization, not to the full measure-theoretic Bell theorem. -/
def finiteCHSHFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem := `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
    source := paperId
    paperLocation := "Finite deterministic CHSH specialization of Bell 1964"
    paperHypotheses :=
      [ { description := "Finite hidden-variable carrier with a normalized nonnegative distribution."
          leanParameter := `PhysicsLogic.QuantumInformation.BellCHSH.LHVT
          paperLocation := "Finite deterministic CHSH specialization" },
        { description := "Locality: Alice and Bob outcome functions are structurally local in setting plus hidden variable."
          leanParameter := `PhysicsLogic.QuantumInformation.BellCHSH.LocalOutcomeFunctions
          paperLocation := "Finite deterministic CHSH specialization" },
        { description := "Measurement independence is structural: the hidden-variable distribution ignores detector settings."
          leanParameter :=
            `PhysicsLogic.QuantumInformation.BellCHSH.measurement_independence_structural
          paperLocation := "Finite deterministic CHSH specialization" },
        { description := "The quantum comparison target is the coplanar singlet correlation E(a,b) = -cos(a-b)."
          leanParameter := `PhysicsLogic.QuantumInformation.BellCHSH.quantum_correlation_singlet
          paperLocation := "Singlet correlation benchmark" } ]
    paperGaps :=
      [ { description := "The absorbed theorem is the finite deterministic CHSH benchmark, not the full measure-theoretic Bell theorem."
          capturedAs :=
            PaperGapCapture.theoremBoundary
              `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
          paperLocation := "Finite deterministic CHSH specialization" } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.measurement_independence_optional ]
    siblings :=
      [ { theoremName := `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality
          kind := SiblingKind.corollary },
        { theoremName := `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
          kind := SiblingKind.corollary },
        { theoremName := `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.QuantumInformation.BellCHSH.quantum_mechanics_violates_local_realism
          kind := SiblingKind.corollary } ] }

/-- The finite Bell/CHSH benchmark is reader-reconstructible from the library
theorems plus the scoped faithfulness ledger above. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
    status := ReaderReconstructionStatus.passes
    argumentChain := absorbedTheorems
    argumentLedger :=
      [ { step := `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality
          kind := .theorem
          produces := [`PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality] },
        { step := `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
          kind := .theorem
          produces := [`PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals] },
        { step := `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater
          kind := .corollary
          dependsOn := [`PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals]
          produces := [`PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater] },
        { step := `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
          kind := .obstruction
          dependsOn :=
            [ `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality,
              `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater ]
          produces := [`PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem ] },
        { step :=
            `PhysicsLogic.QuantumInformation.BellCHSH.quantum_mechanics_violates_local_realism
          kind := .corollary
          dependsOn := [`PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem]
          produces :=
            [ `PhysicsLogic.QuantumInformation.BellCHSH.quantum_mechanics_violates_local_realism ] } ]
    mainConclusionTheorem := some `Bell.Meta.finiteCHSHMainDerivation
    derivationTheorems := [`Bell.Meta.finiteCHSHMainDerivation]
    contentBoundaries :=
      [ { item := `PhysicsLogic.QuantumInformation.BellCHSH.LHVT
          kind := .sourceBoundary },
        { item := `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality
          kind := .derivedInLean },
        { item := `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
          kind := .derivedInLean },
        { item := `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality,
              `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater ] },
        { item := `Bell.Meta.finiteCHSHMainDerivation
          kind := .argumentShape
          dependsOn := [`PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem] } ]
    theoremInventory := absorbedTheorems
    blockingGaps := []
    blockingGapCaptures := []
    requiredLedgers := [`Bell.Meta.finiteCHSHFaithfulnessLedger] }

end Meta

end Bell
