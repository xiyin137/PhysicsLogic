import PhysicsLogic.Assumptions
import PhysicsLogic.PaperLogic

/-!
# Witten 1982 Support Records

Reader-facing source locators and support headers for Witten's
"Constraints on Supersymmetry Breaking" benchmark.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic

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
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    summary := "The Witten index is represented by a supersymmetric trace with fermion parity."
    notes := "" }

def betaIndependenceSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.beta_independence"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some indexDefinitionLocator
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    summary := "The index is insensitive to the trace parameter under the spectral and pairing assumptions."
    notes := "The finite oscillator cutoff proves this exactly; the full SU(N) trace still needs analytic control." }

def t3SpectrumDiscreteSupport : SupportHeader :=
  { id := mkSupportId AssumptionId.wittenT3SpectrumDiscrete
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some indexDefinitionLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    paradigms :=
      [ mkCanonicalParadigmId .observablesOperator,
        mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .thermodynamicLimit ]
    summary := "The compactified T^3 trace has the discrete/trace-class analytic control needed for the Witten-index calculation." }

def positiveEnergyPairingSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.positive_energy_pairing"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some indexDefinitionLocator
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    summary := "Positive-energy bosonic and fermionic states are paired by the supercharges." }

def boundaryConditionSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.supersymmetry_preserving_boundary_conditions"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks := [mkCanonicalFrameworkId .gaugeFlatTorusBundles]
    summary := "The compact spatial regulator uses boundary/spin/twist data preserving the relevant supersymmetry." }

def finiteVolumeRegulatorSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.finite_volume_regulator"
    origin := SupportOrigin.modelingChoice
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .gaugeFlatTorusBundles ]
    summary := "The four-dimensional theory is tested through a compact spatial finite-volume regulator." }

def t3FlatHolonomyModuliSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.t3_flat_holonomy_moduli"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks := [mkCanonicalFrameworkId .gaugeFlatTorusBundles]
    paradigms := [mkCanonicalParadigmId .gaugeRedundancy]
    summary := "Classical flat connections on T^3 are represented by commuting holonomy triples modulo simultaneous conjugation." }

def t3FlatSectorQuantizationSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.t3_flat_sector_quantization"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .gaugeFlatTorusBundles,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .gaugeRedundancy ]
    summary := "Boundary asserting that the compactified flat-holonomy moduli problem yields the quantized vacuum-sector carrier used by the index count." }

def regulatorToSYMSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.regulator_to_sym_bridge"
    origin := SupportOrigin.bridge
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .gaugeRedundancy ]
    summary := "The regulated supersymmetric quantum mechanics is treated as encoding the relevant index data of 4d N=1 SYM."
    notes := "This bridge remains a named gap until the compactified SYM construction is theorem-bearing." }

def t3RegulatorPreservationSupport : SupportHeader :=
  { id := mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some compactificationLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .gaugeRedundancy ]
    summary := "The T^3 finite-volume regulator preserves the supercharge and state-space identifications needed by the Witten-index argument." }

def continuumVacuumBridgeSupport : SupportHeader :=
  { id := mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    paradigms :=
      [ mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .observablesOperator ]
    summary := "The integer beta-independent regulated index is transported to the target four-dimensional vacuum statement." }

def nonzeroIndexSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.nonzero_index_input"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks := [mkCanonicalFrameworkId .qftFourDN1SYM]
    summary := "The relevant sector has a nonzero supersymmetric index in the paper's argument." }

def sunVacuumSectorCountSupport : SupportHeader :=
  { id := mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .gaugeFlatTorusBundles ]
    paradigms := [mkCanonicalParadigmId .gaugeRedundancy]
    summary := "The SU(N) quantized vacuum sectors on T^3 are identified with the N gauge-rank labels." }

def obstructionSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.index_obstructs_susy_breaking"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    paradigms :=
      [ mkCanonicalParadigmId .observablesOperator,
        mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .gaugeRedundancy ]
    summary := "A nonzero index obstructs spontaneous supersymmetry breaking under the stated vacuum and regulator assumptions." }

end PhysicsLogic.Papers.WittenConstraints
