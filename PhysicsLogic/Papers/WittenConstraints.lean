import PhysicsLogic.Assumptions
import PhysicsLogic.Examples.SU2T3VacuumSector
import PhysicsLogic.Examples.SUSYHarmonicOscillator
import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.Supersymmetry
import PhysicsLogic.SpaceTime.Tori

/-!
# Witten, "Constraints on Supersymmetry Breaking" (1982)

This benchmark is intentionally thin: it records Witten 1982 provenance, names
the remaining regulator and continuum gaps, and points to theorem-bearing
library/example declarations.  It no longer owns a paper-local regulated-system
schema or a large source-theory input record.  Concrete derivations belong in
the reusable SUSY and gauge-theory lanes; this file advertises those theorem
carriers and keeps the still-open SU(N) and continuum steps visible.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic
open PhysicsLogic.Examples.SU2T3VacuumSector
open PhysicsLogic.Examples.SUSYHarmonicOscillator

def paperId : PaperId :=
  mkPaperId "paper.witten.constraints_susy_breaking.1982"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Witten1982Constraints" }
    title := "Constraints on Supersymmetry Breaking"
    authors := ["Edward Witten"]
    year := 1982
    venue := some "Nuclear Physics B"
    sourcePath :=
      some "references/papers/witten-1982-constraints-supersymmetry-breaking/witten-1982-constraints-supersymmetry-breaking.pdf"
    notePath :=
      some "references/papers/witten-1982-constraints-supersymmetry-breaking/README.md"
    summary :=
      "Introduces and uses the supersymmetric index to constrain supersymmetry breaking." }

def sourceScanNote : SourceLocator :=
  sourceSection paperId SourceRelation.formalizerInterpretation
    "source-locator refinement"
    "The cached 1982 source is an image-based PDF scan; locators must be refined by manual review."

def indexDefinitionLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "Witten index construction"
    "Normalized locator for the supersymmetric trace defining the index."

def compactificationLocator : SourceLocator :=
  sourceSection paperId SourceRelation.formalizerInterpretation
    "compact spatial regulator and boundary conditions"
    "The T^3/finite-volume regulator and supersymmetry-preserving boundary data must be made explicit."

def obstructionLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "index obstruction to supersymmetry breaking"
    "A nonzero index is represented as an obstruction to spontaneous supersymmetry breaking under the stated framework supports."

def indexDefinitionSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.index_definition"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some indexDefinitionLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics]
    summary := "The Witten index is represented by a supersymmetric trace with fermion parity."
    notes := "" }

def betaIndependenceSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.beta_independence"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some indexDefinitionLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics]
    summary := "The index is insensitive to the trace parameter under the spectral and pairing assumptions."
    notes := "The finite oscillator cutoff proves this exactly; the full SU(N) trace still needs analytic control." }

def positiveEnergyPairingSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.positive_energy_pairing"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some indexDefinitionLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics]
    summary := "Positive-energy bosonic and fermionic states are paired by the supercharges." }

def boundaryConditionSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.supersymmetry_preserving_boundary_conditions"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.gauge_flat_torus_bundles]
    summary := "The compact spatial regulator uses boundary/spin/twist data preserving the relevant supersymmetry." }

def finiteVolumeRegulatorSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.finite_volume_regulator"
    origin := SupportOrigin.modelingChoice
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.gauge_flat_torus_bundles ]
    summary := "The four-dimensional theory is tested through a compact spatial finite-volume regulator." }

def regulatorToSYMSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.regulator_to_sym_bridge"
    origin := SupportOrigin.bridge
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.effective_description,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.thermodynamic_limit,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.gauge_redundancy ]
    summary := "The regulated supersymmetric quantum mechanics is treated as encoding the relevant index data of 4d N=1 SYM."
    notes := "This bridge remains a named gap until the compactified SYM construction is theorem-bearing." }

def nonzeroIndexSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.nonzero_index_input"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym]
    summary := "The relevant sector has a nonzero supersymmetric index in the paper's argument." }

def obstructionSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.index_obstructs_susy_breaking"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.thermodynamic_limit,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.effective_description,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.gauge_redundancy ]
    summary := "A nonzero index obstructs spontaneous supersymmetry breaking under the stated vacuum and regulator assumptions." }

/-- The actual spatial three-torus used by the compactification benchmark. -/
structure T3RegulatorGeometry where
  manifold : Type
  identifiesWithUnitTorus : manifold = PhysicsLogic.SpaceTime.T3
  support : SupportId

def t3RegulatorGeometry : T3RegulatorGeometry :=
  { manifold := PhysicsLogic.SpaceTime.T3
    identifiesWithUnitTorus := rfl
    support := finiteVolumeRegulatorSupport.id }

/-- Candidate `N = 1`, four-dimensional supercharges before imposing the
spatial `T^3` spin structure. -/
inductive FourDimensionalN1Supercharge where
  | q (alpha : Fin 2)
  | qBar (dotAlpha : Fin 2)
  deriving DecidableEq, Fintype, Repr

abbrev WittenPreservedSupercharge : Type := FourDimensionalN1Supercharge

/-- Periodic boundary conditions on every spatial `T^3` cycle preserve all four
constant `N = 1` supercharges. -/
def t3PreservedSupercharges : List WittenPreservedSupercharge :=
  [ FourDimensionalN1Supercharge.q 0,
    FourDimensionalN1Supercharge.q 1,
    FourDimensionalN1Supercharge.qBar 0,
    FourDimensionalN1Supercharge.qBar 1 ]

theorem t3PreservedSupercharges_complete
    (supercharge : WittenPreservedSupercharge) :
    supercharge ∈ t3PreservedSupercharges := by
  cases supercharge with
  | q alpha =>
      fin_cases alpha <;> simp [t3PreservedSupercharges]
  | qBar dotAlpha =>
      fin_cases dotAlpha <;> simp [t3PreservedSupercharges]

def indexDefinitionHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982IndexDefinition
    paper := paperId
    source := indexDefinitionLocator
    role := ClaimRole.definition
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework]
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics]
    supports := [indexDefinitionSupport.id]
    summary := "The paper defines a supersymmetric index through the regulated trace." }

def betaIndependenceHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982IndexBetaIndependence
    paper := paperId
    source := indexDefinitionLocator
    role := ClaimRole.lemma
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework]
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics]
    supports := [betaIndependenceSupport.id, positiveEnergyPairingSupport.id]
    dependencies := [indexDefinitionHeader.id]
    summary := "The index is independent of β once the paired-spectrum cancellation and analytic hypotheses are available." }

def regulatorBridgeHeader : BridgeHeader :=
  { id := mkCanonicalBridgeId .witten1982RegulatorToSym
    sourceFrameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics]
    targetFrameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym]
    source := some compactificationLocator
    supports :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        regulatorToSYMSupport.id ]
    validityConditions :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id ]
    caveats :=
      [ "The regulated compactified system is not definitionally identical to the physical 4d theory.",
        "The bridge must record spin, twist, flux, and global-form assumptions." ]
    summary := "Bridge from the compactified supersymmetric quantum-mechanics index to the 4d N=1 SYM claim." }

def obstructionHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982NonzeroIndexObstructsSUSYBreaking
    paper := paperId
    source := obstructionLocator
    role := ClaimRole.mainTheorem
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework, level_paradigm]
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics ]
    supports :=
      [ nonzeroIndexSupport.id,
        obstructionSupport.id,
        regulatorToSYMSupport.id,
        mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY,
        mkSupportId AssumptionId.wittenT3SpectrumDiscrete,
        mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.thermodynamic_limit,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.effective_description,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.gauge_redundancy ]
    dependencies := [indexDefinitionHeader.id, betaIndependenceHeader.id]
    summary := "A nonzero Witten index obstructs spontaneous supersymmetry breaking, conditional on the explicit regulator and vacuum supports." }

def dependencyGraph : DependencyGraph :=
  { nodes :=
      [ DependencyEndpoint.claim indexDefinitionHeader.id,
        DependencyEndpoint.claim betaIndependenceHeader.id,
        DependencyEndpoint.claim obstructionHeader.id,
        DependencyEndpoint.support indexDefinitionSupport.id,
        DependencyEndpoint.support betaIndependenceSupport.id,
        DependencyEndpoint.support positiveEnergyPairingSupport.id,
        DependencyEndpoint.support finiteVolumeRegulatorSupport.id,
        DependencyEndpoint.support boundaryConditionSupport.id,
        DependencyEndpoint.support regulatorToSYMSupport.id,
        DependencyEndpoint.support nonzeroIndexSupport.id,
        DependencyEndpoint.support obstructionSupport.id,
        DependencyEndpoint.support
          (mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY),
        DependencyEndpoint.support
          (mkSupportId AssumptionId.wittenT3SpectrumDiscrete),
        DependencyEndpoint.support
          (mkSupportId
            AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent),
        DependencyEndpoint.bridge regulatorBridgeHeader.id ]
    edges :=
      [ { source := DependencyEndpoint.claim betaIndependenceHeader.id
          target := DependencyEndpoint.claim indexDefinitionHeader.id
          kind := DependencyKind.uses },
        { source := DependencyEndpoint.claim betaIndependenceHeader.id
          target := DependencyEndpoint.support positiveEnergyPairingSupport.id
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim obstructionHeader.id
          target := DependencyEndpoint.claim betaIndependenceHeader.id
          kind := DependencyKind.uses },
        { source := DependencyEndpoint.claim obstructionHeader.id
          target := DependencyEndpoint.bridge regulatorBridgeHeader.id
          kind := DependencyKind.bridgesThrough },
        { source := DependencyEndpoint.claim obstructionHeader.id
          target := DependencyEndpoint.support
            (mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY)
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim obstructionHeader.id
          target := DependencyEndpoint.support
            (mkSupportId AssumptionId.wittenT3SpectrumDiscrete)
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim obstructionHeader.id
          target := DependencyEndpoint.support
            (mkSupportId
              AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent)
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.bridge regulatorBridgeHeader.id
          target := DependencyEndpoint.support regulatorToSYMSupport.id
          kind := DependencyKind.assumes } ]
    notes := "" }

def coverage : PaperCoverage :=
  { paper := paperId
    maturity := Maturity.representationTest
    sections :=
      [ { locator := sourceScanNote
          omittedMaterial :=
            [ "Page-level citation map for the image-based 1982 PDF scan." ]
          maturity := Maturity.representationTest },
        { locator := indexDefinitionLocator
          representedClaims := [indexDefinitionHeader.id, betaIndependenceHeader.id]
          representedSupports :=
            [ indexDefinitionSupport.id,
              betaIndependenceSupport.id,
              positiveEnergyPairingSupport.id ]
          maturity := Maturity.representationTest },
        { locator := compactificationLocator
          representedSupports :=
            [ boundaryConditionSupport.id,
              finiteVolumeRegulatorSupport.id,
              regulatorToSYMSupport.id ]
          maturity := Maturity.representationTest },
        { locator := obstructionLocator
          representedClaims := [obstructionHeader.id]
          representedSupports :=
            [ nonzeroIndexSupport.id,
              obstructionSupport.id,
              mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY,
              mkSupportId AssumptionId.wittenT3SpectrumDiscrete,
              mkSupportId
                AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent ]
          maturity := Maturity.representationTest } ]
    claims := [indexDefinitionHeader.id, betaIndependenceHeader.id, obstructionHeader.id]
    supports :=
      [ indexDefinitionSupport.id,
        betaIndependenceSupport.id,
        positiveEnergyPairingSupport.id,
        boundaryConditionSupport.id,
        finiteVolumeRegulatorSupport.id,
        regulatorToSYMSupport.id,
        nonzeroIndexSupport.id,
        obstructionSupport.id,
        mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY,
        mkSupportId AssumptionId.wittenT3SpectrumDiscrete,
        mkSupportId
          AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent ]
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.gauge_flat_torus_bundles ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.thermodynamic_limit,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.effective_description,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.gauge_redundancy ]
    bridges := [regulatorBridgeHeader.id]
    omittedMaterial :=
      [ "Manual page/section source review of the 1982 PDF.",
        "Full T^3 twisted-boundary and flat-bundle sector classification.",
        "Gauge-group global-form and flux-sector distinctions.",
        "Finite-volume to physical-theory limit assumptions.",
        "Companion comparison with Witten 2000 TeX source." ]
    notes := "Benchmark paper test for hidden assumptions in physics-logic representation." }

def notesAudit : List ClosedNotesAuditRecord :=
  [ ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport
      `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two
      NoteSemanticClass.sourceStatus,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport
      `PhysicsLogic.Papers.WittenConstraints.readerReconstruction
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.obstructionSupport
      `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
      NoteSemanticClass.frameworkCommitment,
    ClosedNotesAuditRecord.commentary
      `PhysicsLogic.Papers.WittenConstraints.coverage ]

def manifest : PaperFileManifest :=
  { paper := paper
    maturity := PaperMaturity.partiallyProved
    declaredUniverseCount := 0
    coverage := coverage
    claims :=
      [ { header := indexDefinitionHeader
          statementAnchor :=
            some `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one },
        { header := betaIndependenceHeader
          statementAnchor :=
            some `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one },
        { header := obstructionHeader
          statementAnchor :=
            some `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking } ]
    bridges := [regulatorBridgeHeader]
    graph := dependencyGraph
    reusableTypeDebt := []
    theorems :=
      [ `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one,
        `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one,
        `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffZeroEnergy_unique,
        `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one,
        `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState,
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two,
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant,
        `PhysicsLogic.Papers.WittenConstraints.t3PreservedSupercharges_complete ]
    claims_listed_in_coverage := by
      rfl
    declaredUniverseCount_within_maturity := by
      decide
    theoremCarrier_claim_anchors_listed := by
      intro h
      cases h
    theoremCarrier_no_reusableTypeDebt := by
      intro h
      cases h }

def finiteOscillatorFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one
    source := paperId
    paperLocation := "Witten-index construction and positive-energy pairing argument"
    paperHypotheses :=
      [ { description := "Finite oscillator cutoff with one unpaired bosonic zero mode and paired positive-energy levels."
          leanParameter := `cutoff
          paperLocation := "Witten-index trace construction"
          support := some positiveEnergyPairingSupport.id },
        { description := "Positive trace parameter in the Boltzmann weights."
          leanParameter := `beta
          paperLocation := "Witten-index trace construction"
          support := some indexDefinitionSupport.id } ]
    paperGaps :=
      [ { description := "The finite oscillator cutoff is a canonical substrate test, not Witten's full SU(N) compactified gauge theory."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockTraceLimitToIndexOne
          paperLocation := "Finite Witten-index substrate"
          closedBy :=
            some
              `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockTraceLimitToIndexOne },
        { description := "The untruncated Hilbert-space trace and SU(N) gauge-sector trace still require analytic and gauge-theoretic derivations."
          capturedAs := .assumption AssumptionId.wittenT3SpectrumDiscrete
          paperLocation := "Witten-index trace construction"
          closedBy := none } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState
          kind := SiblingKind.strengthening } ] }

def su2T3VacuumSectorFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two
    source := paperId
    paperLocation := "Semiclassical flat-sector count on the spatial three-torus"
    paperHypotheses :=
      [ { description := "The SU(2) quantized vacuum-sector carrier is represented by two finite sectors."
          leanParameter := `su2QuantizedVacuumSectorT3
          paperLocation := "SU(2) T^3 vacuum-sector boundary"
          support := some nonzeroIndexSupport.id } ]
    paperGaps :=
      [ { description := "The SU(N) quantized vacuum-sector count is not yet derived; the repo only has the SU(2) finite carrier boundary."
          capturedAs := .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
          paperLocation := "Semiclassical flat-sector count"
          closedBy := none },
        { description := "The two SU(2) quantum sectors both project to the trivial classical flat connection, so this is not a raw classical-moduli cardinality theorem."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant
          paperLocation := "Classical-versus-quantized sector boundary"
          closedBy :=
            some
              `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.gauge_symmetry_physical_action ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant
          kind := SiblingKind.gapClosure } ] }

def indexObstructionFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
    source := paperId
    paperLocation := "Index obstruction to supersymmetry breaking"
    paperHypotheses :=
      [ { description := "A Witten-index framework tied to the regulated system and target four-dimensional SYM theory."
          leanParameter := `framework
          paperLocation := "Regulator-to-SYM bridge"
          support := some regulatorToSYMSupport.id },
        { description := "Nonzero regulated index input for the sector under consideration."
          leanParameter := `h_nonzero
          paperLocation := "Index obstruction argument"
          support := some nonzeroIndexSupport.id },
        { description := "T3 regulator preserves the supercharge used by the index argument."
          leanParameter := `regulatorPreservesSUSY
          paperLocation := "Compactification and regulator bridge"
          support :=
            some (mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY) },
        { description := "Regulated spectrum and trace have the analytic control needed for a beta-independent Witten index."
          leanParameter := `spectrumDiscrete
          paperLocation := "Witten-index trace construction"
          support := some (mkSupportId AssumptionId.wittenT3SpectrumDiscrete) },
        { description := "Continuum/vacuum bridge from the regulated integer beta-independent index to a supersymmetric vacuum of the target four-dimensional theory."
          leanParameter := `continuumLimit
          paperLocation := "Index obstruction argument"
          support :=
            some
              (mkSupportId
                AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent) } ]
    paperGaps :=
      [ { description := "The T3 regulator preserves the relevant supercharge used to pair nonzero modes."
          capturedAs :=
            .assumption AssumptionId.wittenT3RegulatorPreservesSUSY
          paperLocation := "Compactification and regulator bridge"
          closedBy := none },
        { description := "The regulated theory has discrete/trace-class analytic control for the Witten trace and beta-independence."
          capturedAs := .assumption AssumptionId.wittenT3SpectrumDiscrete
          paperLocation := "Witten-index trace construction"
          closedBy := none },
        { description := "The regulated integer beta-independent index controls the target continuum vacuum statement."
          capturedAs :=
            .assumption
              AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
          paperLocation := "Index obstruction argument"
          closedBy := none } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.gauge_symmetry_physical_action ]
    siblings := [] }

def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Papers.WittenConstraints
    status := ReaderReconstructionStatus.fails
    blockingGaps :=
      [ `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector ]
    requiredLedgers :=
      [ `PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger ] }

end PhysicsLogic.Papers.WittenConstraints
