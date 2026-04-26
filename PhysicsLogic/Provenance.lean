import PhysicsLogic.Philosophy
import PhysicsLogic.PaperLogic

/-!
# Provenance Metadata Aggregator

This module is a compatibility facade for code that already imports
`PhysicsLogic.Provenance`. It is not the canonical owner of source IDs.

New architecture code should import `PhysicsLogic.Philosophy` for paradigm,
framework, bridge, and claim IDs. New source/benchmark metadata code may import
`PhysicsLogic.PaperLogic` directly while the legacy PaperLogic-owned identifiers
remain there. This avoids adding an extra alias hop until those identifiers are
actually moved.
-/

namespace PhysicsLogic.Provenance

abbrev PaperId := PhysicsLogic.PaperLogic.PaperId
abbrev SupportId := PhysicsLogic.PaperLogic.SupportId
abbrev ConflictId := PhysicsLogic.PaperLogic.ConflictId
abbrev LeanAnchor := PhysicsLogic.PaperLogic.LeanAnchor
abbrev ClaimId := PhysicsLogic.Philosophy.ClaimId
abbrev FrameworkId := PhysicsLogic.Philosophy.FrameworkId
abbrev ParadigmId := PhysicsLogic.Philosophy.ParadigmId
abbrev BridgeId := PhysicsLogic.Philosophy.BridgeId
abbrev ArgumentId := PhysicsLogic.Philosophy.ArgumentId
abbrev PremiseId := PhysicsLogic.Philosophy.PremiseId
abbrev SourceLocator := PhysicsLogic.PaperLogic.SourceLocator
abbrev SupportHeader := PhysicsLogic.PaperLogic.SupportHeader
abbrev PaperCoverage := PhysicsLogic.PaperLogic.PaperCoverage

def mkPaperId := PhysicsLogic.PaperLogic.mkPaperId
def mkSupportId := PhysicsLogic.PaperLogic.mkSupportId
def mkConflictId := PhysicsLogic.PaperLogic.mkConflictId
def mkClaimId := PhysicsLogic.Philosophy.mkClaimId
def mkFrameworkId := PhysicsLogic.Philosophy.mkFrameworkId
def mkParadigmId := PhysicsLogic.Philosophy.mkParadigmId
def mkBridgeId := PhysicsLogic.Philosophy.mkBridgeId
def mkArgumentId := PhysicsLogic.Philosophy.mkArgumentId
def mkPremiseId := PhysicsLogic.Philosophy.mkPremiseId
def mkCanonicalParadigmId := PhysicsLogic.Philosophy.mkCanonicalParadigmId
def mkCanonicalConceptId := PhysicsLogic.Philosophy.mkCanonicalConceptId
def mkCanonicalFrameworkId := PhysicsLogic.Philosophy.mkCanonicalFrameworkId
def mkCanonicalClaimId := PhysicsLogic.Philosophy.mkCanonicalClaimId
def mkCanonicalBridgeId := PhysicsLogic.Philosophy.mkCanonicalBridgeId
def mkCanonicalArgumentId := PhysicsLogic.Philosophy.mkCanonicalArgumentId
def mkCanonicalPremiseId := PhysicsLogic.Philosophy.mkCanonicalPremiseId
def mkAdhocParadigmId := PhysicsLogic.Philosophy.mkAdhocParadigmId
def mkAdhocConceptId := PhysicsLogic.Philosophy.mkAdhocConceptId
def mkAdhocFrameworkId := PhysicsLogic.Philosophy.mkAdhocFrameworkId
def mkAdhocClaimId := PhysicsLogic.Philosophy.mkAdhocClaimId
def mkAdhocBridgeId := PhysicsLogic.Philosophy.mkAdhocBridgeId
def mkAdhocArgumentId := PhysicsLogic.Philosophy.mkAdhocArgumentId
def mkAdhocPremiseId := PhysicsLogic.Philosophy.mkAdhocPremiseId

end PhysicsLogic.Provenance
