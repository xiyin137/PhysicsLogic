import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.GaugeTheory.VafaWitten

/-!
# Vafa-Witten Paper Benchmark

The reusable vector-symmetry cancellation theorem lives in
`PhysicsLogic.QFT.GaugeTheory.VafaWitten`.  This paper file records only the
paper identity, absorbed theorem surface, and reader-reconstruction gaps.
-/

namespace PhysicsLogic.Paper.VafaWitten

namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId :=
  mkPaperId "paper.vafa_witten.1984.vector_symmetry"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "VafaWitten1984Vector" }
    title := "Restrictions on symmetry breaking in vector-like gauge theories"
    authors := ["C. Vafa", "E. Witten"]
    year := 1984
    summary :=
      "Benchmark source for the vector-flavor non-breaking theorem in vector-like gauge theories." }

def absorbedTheorems : List Lean.Name :=
  [ `PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit ]

/-- The normalized cancellation proof is theorem-bearing, but the setup still
assumes reflection invariance, linearity of the massive Euclidean expectation,
and the chiral-limit bridge rather than deriving them from a concrete
vector-like gauge theory and path-integral construction. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark :=
      `PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit
    status := ReaderReconstructionStatus.partiallyReconstructible
    blockingGaps :=
      [ `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.measure_reflection_inv,
        `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.expect_linear,
        `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.massless_limit,
        `PhysicsLogic.QFT.PathIntegral ]
    requiredLedgers := [] }

end Meta

end PhysicsLogic.Paper.VafaWitten
