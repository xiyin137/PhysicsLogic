import PhysicsLogic.PaperLogic
import PhysicsLogic.QuantumInformation.AMPSFirewall

/-!
# AMPS Firewall Benchmark

Compact paper benchmark for Almheiri-Marolf-Polchinski-Sully.  The reusable
entropy objects and contradiction theorem live in
`PhysicsLogic.QuantumInformation.AMPSFirewall`; this file records only the
paper identity, absorbed theorem surface, and reader-reconstruction status.
-/

namespace AMPS
namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId :=
  mkPaperId "paper.amps.2012.firewall"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "AlmheiriMarolfPolchinskiSully2012" }
    title := "Black holes: complementarity or firewalls?"
    authors := ["A. Almheiri", "D. Marolf", "J. Polchinski", "J. Sully"]
    year := 2012
    summary :=
      "Benchmark pointer for the entropy-form AMPS inconsistency theorem." }

def absorbedTheorems : List Lean.Name :=
  [`AMPS.amps_firewall_paradox]

/-- AMPS is theorem-bearing but not yet reader-reconstructible from a reusable
black-hole Hilbert-space/Page-theorem derivation. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `AMPS.amps_firewall_paradox
    status := ReaderReconstructionStatus.fails
    blockingGaps :=
      [ `AMPS.AMPSSetup.page_theorem,
        `AMPS.AMPSSetup.product_from_purity ]
    requiredLedgers := [] }

end Meta
end AMPS
