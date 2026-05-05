import PhysicsLogic.PaperLogic
import PhysicsLogic.QuantumInformation.AMPSFirewall

/-!
# AMPS Firewall Benchmark

Compact paper benchmark for Almheiri-Marolf-Polchinski-Sully.  The reusable
entropy objects and contradiction theorem live in
`PhysicsLogic.QuantumInformation.AMPSFirewall`; this file records the
paper-specific claim graph, source locators, faithfulness ledger, and
reader-reconstruction gaps for that normalized entropy model.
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

def postulatesLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "AMPS postulates"
    "The normalized theorem uses the unitarity, effective-field-theory/no-drama, and subsystem-factorization assumptions as explicit entropy-model fields."

def pageLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "Page-time argument"
    "The Page-theorem branch asserts that an old black hole has late radiation correlated with early radiation."

def contradictionLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "firewall paradox"
    "The entropy model proves the AMPS inconsistency between Page-time correlations and the pure late/interior Hawking pair."

def postulateSupport : SupportHeader :=
  { id := mkSupportId "support.amps.entropy_postulates"
    origin := SupportOrigin.mathematicalSupport
    status := SupportStatus.active
    source := some postulatesLocator
    frameworks :=
      [ mkCanonicalFrameworkId .quantumGravityLocality,
        mkCanonicalFrameworkId .qftEntanglementEntropy,
        mkCanonicalFrameworkId .quantumStateRay ]
    paradigms :=
      [ mkCanonicalParadigmId .localityQuantumGravity,
        mkCanonicalParadigmId .observablesOperator ]
    summary :=
      "AMPS postulates represented as entropy equalities/inequalities over the four subsystems E, L, A, and B." }

def pageSupport : SupportHeader :=
  { id := mkSupportId "support.amps.page_time_typicality"
    origin := SupportOrigin.mathematicalSupport
    status := SupportStatus.active
    source := some pageLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftEntanglementEntropy,
        mkCanonicalFrameworkId .quantumGravityLocality ]
    paradigms :=
      [ mkCanonicalParadigmId .thermalTypicality,
        mkCanonicalParadigmId .localityQuantumGravity ]
    summary :=
      "Source support for the Page-time input that late Hawking radiation is correlated with early radiation after the Page transition." }

def firewallHeader : ClaimHeader :=
  { id :=
      mkCanonicalClaimId
        PhysicsLogic.Philosophy.CanonicalClaimId.ampsFirewallEntropyContradiction
    paper := paperId
    source := contradictionLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .quantumGravityLocality,
        mkCanonicalFrameworkId .qftEntanglementEntropy ]
    paradigms :=
      [ mkCanonicalParadigmId .localityQuantumGravity,
        mkCanonicalParadigmId .thermalTypicality ]
    supports := [postulateSupport.id, pageSupport.id]
    summary :=
      "For an old black hole, AMPS unitarity/Page-time correlations and no-drama Hawking-pair purity are inconsistent." }

def mutualInfoConflictHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.amps_2012.mutual_information_conflict"
        "The mutual-information conflict is a paper-specific checkpoint in the AMPS entropy argument."
        "AMPS2012MutualInfoConflict"
    paper := paperId
    source := contradictionLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math]
    frameworks :=
      [ mkCanonicalFrameworkId .qftEntanglementEntropy,
        mkCanonicalFrameworkId .quantumGravityLocality ]
    paradigms :=
      [ mkCanonicalParadigmId .localityQuantumGravity,
        mkCanonicalParadigmId .thermalTypicality ]
    supports := [postulateSupport.id, pageSupport.id]
    summary :=
      "The same old-black-hole setup forces zero and positive early/late mutual information." }

def firewallClaim :
    FormalClaim (∀ bh : BlackHole, AMPSSetup bh -> bh.is_old -> False) :=
  { header := firewallHeader
    statementAnchor := ⟨`AMPS.amps_firewall_paradox, by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def mutualInfoConflictClaim :
    FormalClaim
      (∀ (bh : BlackHole) (setup : AMPSSetup bh),
        bh.is_old -> mutual_info_EL setup = 0 ∧ mutual_info_EL setup > 0) :=
  { header := mutualInfoConflictHeader
    statementAnchor := ⟨`AMPS.mutual_info_EL_zero_and_pos, by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def absorbedTheorems : List Lean.Name :=
  [ `AMPS.amps_firewall_paradox,
    `AMPS.mutual_info_EL_zero_and_pos ]

/-- Main Lean-visible derivation for the AMPS entropy contradiction.

The theorem exposes the old-black-hole assumption, the AMPS entropy setup, the
Page-time correlation, the no-drama Hawking-pair purity input, and the resulting
mutual-information contradiction as named proof steps rather than leaving the
paper benchmark as a metadata list over the reusable theorem. -/
theorem ampsFirewallMainDerivation
    (bh : BlackHole)
    (setup : AMPSSetup bh)
    (h_old : bh.is_old) :
    False := by
  have oldBlackHoleRegime : bh.is_old := h_old
  have globalPurity := setup.unitarity
  have noDramaPairPurity := setup.eft
  have lateEarlyFactorization :=
    setup.product_from_purity globalPurity noDramaPairPurity
  have pageTimeCorrelation := setup.page_theorem oldBlackHoleRegime
  have mutualInformationConflict :=
    mutual_info_EL_zero_and_pos setup oldBlackHoleRegime
  exact amps_firewall_paradox setup oldBlackHoleRegime

/-- Faithfulness ledger for the AMPS benchmark: the normalized theorem proves
the entropy contradiction, while the ledger records the source assumptions that
still require a reusable black-hole Hilbert-space and Page-theorem
construction. -/
def firewallFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem := `AMPS.amps_firewall_paradox
    source := paperId
    paperLocation := "AMPS firewall paradox"
    paperHypotheses :=
      [ { description := "The black hole is past the Page transition."
          leanParameter := `AMPS.BlackHole.is_old
          paperLocation := "old black-hole regime"
          support := some pageSupport.id },
        { description := "Global evaporation is unitary, represented by a pure total entropy."
          leanParameter := `AMPS.AMPSSetup.unitarity
          paperLocation := "unitarity postulate"
          support := some postulateSupport.id },
        { description := "Effective field theory/no drama makes the late Hawking mode pure with its interior partner."
          leanParameter := `AMPS.AMPSSetup.eft
          paperLocation := "EFT/no-drama postulate"
          support := some postulateSupport.id },
        { description := "Pure late/interior pairing factorizes the late mode from early radiation."
          leanParameter := `AMPS.AMPSSetup.product_from_purity
          paperLocation := "subsystem factorization step"
          support := some postulateSupport.id },
        { description := "Page-time typicality makes the late Hawking mode correlated with the early radiation."
          leanParameter := `AMPS.AMPSSetup.page_theorem
          paperLocation := "Page-theorem input"
          support := some pageSupport.id } ]
    paperGaps :=
      [ { description := "The Page-theorem field is assumed rather than derived from a black-hole Hilbert-space model and typical-state theorem."
          capturedAs :=
            PaperGapCapture.assumption "AMPS.AMPSSetup.page_theorem"
          paperLocation := "Page-time branch" },
        { description := "The pure-subsystem factorization field is assumed rather than derived from a full algebraic subsystem construction."
          capturedAs :=
            PaperGapCapture.assumption "AMPS.AMPSSetup.product_from_purity"
          paperLocation := "EFT/no-drama branch" } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.qft_entanglement_entropy_finite ]
    siblings :=
      [ { theoremName := `AMPS.mutual_info_EL_zero_and_pos
          kind := SiblingKind.corollary } ] }

/-- AMPS is theorem-bearing but not yet reader-reconstructible from a reusable
black-hole Hilbert-space/Page-theorem derivation. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `AMPS.amps_firewall_paradox
    status := ReaderReconstructionStatus.partiallyReconstructible
    argumentChain :=
      [ `AMPS.AMPSSetup.unitarity,
        `AMPS.AMPSSetup.eft,
        `AMPS.AMPSSetup.product_from_purity,
        `AMPS.AMPSSetup.page_theorem,
        `AMPS.mutual_info_EL_zero_and_pos,
        `AMPS.amps_firewall_paradox ]
    argumentLedger :=
      [ { step := `AMPS.AMPSSetup.unitarity
          kind := .hypothesis
          produces := [`AMPS.AMPSSetup.unitarity]
          supports := [postulateSupport.id] },
        { step := `AMPS.AMPSSetup.eft
          kind := .hypothesis
          produces := [`AMPS.AMPSSetup.eft]
          supports := [postulateSupport.id] },
        { step := `AMPS.AMPSSetup.product_from_purity
          kind := .hypothesis
          dependsOn := [`AMPS.AMPSSetup.unitarity]
          produces := [`AMPS.AMPSSetup.product_from_purity]
          supports := [postulateSupport.id] },
        { step := `AMPS.AMPSSetup.page_theorem
          kind := .hypothesis
          dependsOn := [`AMPS.AMPSSetup.unitarity]
          produces := [`AMPS.AMPSSetup.page_theorem]
          supports := [pageSupport.id] },
        { step := `AMPS.mutual_info_EL_zero_and_pos
          kind := .derivation
          dependsOn :=
            [ `AMPS.AMPSSetup.product_from_purity,
              `AMPS.AMPSSetup.page_theorem ]
          produces := [`AMPS.mutual_info_EL_zero_and_pos]
          supports := [postulateSupport.id, pageSupport.id] },
        { step := `AMPS.amps_firewall_paradox
          kind := .obstruction
          dependsOn :=
            [ `AMPS.AMPSSetup.unitarity,
              `AMPS.AMPSSetup.eft,
              `AMPS.mutual_info_EL_zero_and_pos ]
          produces := [`AMPS.amps_firewall_paradox]
          supports := [postulateSupport.id, pageSupport.id]
          closes := [.theoremBoundary `AMPS.amps_firewall_paradox] } ]
    mainConclusionTheorem := some `AMPS.Meta.ampsFirewallMainDerivation
    derivationTheorems := [`AMPS.Meta.ampsFirewallMainDerivation]
    contentBoundaries :=
      [ { item := `AMPS.AMPSSetup.unitarity
          kind := .physicsAssumption
          supports := [postulateSupport.id]
          captures := [.theoremBoundary `AMPS.AMPSSetup.unitarity] },
        { item := `AMPS.AMPSSetup.eft
          kind := .physicsAssumption
          supports := [postulateSupport.id]
          captures := [.theoremBoundary `AMPS.AMPSSetup.eft] },
        { item := `AMPS.AMPSSetup.product_from_purity
          kind := .suppliedParameter
          dependsOn := [`AMPS.AMPSSetup.unitarity]
          supports := [postulateSupport.id]
          captures := [.theoremBoundary `AMPS.AMPSSetup.product_from_purity] },
        { item := `AMPS.AMPSSetup.page_theorem
          kind := .externalMathematics
          dependsOn := [`AMPS.AMPSSetup.unitarity]
          supports := [pageSupport.id]
          captures := [.theoremBoundary `AMPS.AMPSSetup.page_theorem] },
        { item := `AMPS.amps_firewall_paradox
          kind := .derivedInLean
          dependsOn :=
            [ `AMPS.AMPSSetup.unitarity,
              `AMPS.AMPSSetup.eft,
              `AMPS.AMPSSetup.product_from_purity,
              `AMPS.AMPSSetup.page_theorem ]
          supports := [postulateSupport.id, pageSupport.id] },
        { item := `AMPS.Meta.ampsFirewallMainDerivation
          kind := .argumentShape
          dependsOn := [`AMPS.amps_firewall_paradox] } ]
    theoremInventory := absorbedTheorems
    blockingGaps :=
      [ `AMPS.AMPSSetup.page_theorem,
        `AMPS.AMPSSetup.product_from_purity,
        `AMPS.AMPSSetup.eft,
        `AMPS.AMPSSetup.unitarity ]
    blockingGapCaptures :=
      [ .theoremBoundary `AMPS.AMPSSetup.page_theorem,
        .theoremBoundary `AMPS.AMPSSetup.product_from_purity,
        .theoremBoundary `AMPS.AMPSSetup.eft,
        .theoremBoundary `AMPS.AMPSSetup.unitarity ]
    requiredLedgers := [`AMPS.Meta.firewallFaithfulnessLedger] }

end Meta
end AMPS
