import PhysicsLogic.PaperLogic

/-!
# Kolmogorov 1941 Support Records

Reader-facing source locators, support headers, and claim headers for
Kolmogorov's K41 turbulence benchmark.
-/

set_option autoImplicit false

namespace PhysicsLogic.Turbulence

namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId := mkPaperId "paper.kolmogorov.1941.local_structure"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Kolmogorov1941LocalStructure" }
    title :=
      "The local structure of turbulence in incompressible viscous fluid for very large Reynolds numbers"
    authors := ["A. N. Kolmogorov"]
    year := 1941
    summary :=
      "Benchmark source for K41 inertial-range scaling, dimensional exponent constraints, and the two-thirds structure-function law." }

def dimensionalLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "dimensional similarity argument"
    "The Lean substrate proves the exponent constraints forced by assigning length-time dimensions to dissipation, separation, and wavenumber monomials."

def inertialRangeLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "inertial-range structure functions"
    "The source K41 scaling law is represented as typed inertial-range and structure-function data; the full statistical construction remains a reconstruction gap."

def dimensionalSupport : SupportHeader :=
  { id := mkSupportId "support.kolmogorov_1941.dimensional_similarity"
    origin := SupportOrigin.mathematicalSupport
    status := SupportStatus.active
    source := some dimensionalLocator
    frameworks :=
      [ mkAdhocFrameworkId
          "framework.fluid.turbulence.k41"
          "K41 turbulence is not yet a canonical framework id, but this paper benchmark needs a traceable fluid-mechanics framework tag."
          "Kolmogorov1941LocalStructure" ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .emergenceEffective ]
    summary :=
      "Dimensional analysis fixes the K41 powers once the candidate monomial and target dimensions are supplied." }

def inertialRangeSupport : SupportHeader :=
  { id := mkSupportId "support.kolmogorov_1941.inertial_range_statistics"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some inertialRangeLocator
    frameworks :=
      [ mkAdhocFrameworkId
          "framework.fluid.turbulence.k41"
          "K41 turbulence is not yet a canonical framework id, but this paper benchmark needs a traceable fluid-mechanics framework tag."
          "Kolmogorov1941LocalStructure" ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .thermodynamicLimit ]
    summary :=
      "The incompressible high-Reynolds-number limit, ensemble statistics, inertial-range separation, and universality assumptions are exposed as typed setup fields rather than derived here." }

def secondOrderDimensionalHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.second_order_dimensional_exponents"
        "The K41 second-order dimensional exponent result is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := dimensionalLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := dimensionalSupport.paradigms
    supports := [dimensionalSupport.id]
    summary :=
      "A second-order structure-function monomial in dissipation and separation has powers 2/3 and 2/3." }

def thirdOrderDimensionalHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.third_order_dimensional_exponents"
        "The K41 third-order dimensional exponent result is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := dimensionalLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := dimensionalSupport.paradigms
    supports := [dimensionalSupport.id]
    summary :=
      "A third-order longitudinal structure-function monomial in dissipation and separation has linear powers." }

def spectrumDimensionalHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.energy_spectrum_dimensional_exponents"
        "The K41 energy-spectrum dimensional exponent result is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := dimensionalLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := dimensionalSupport.paradigms
    supports := [dimensionalSupport.id]
    summary :=
      "A one-dimensional energy-spectrum monomial in dissipation and wavenumber has powers 2/3 and -5/3." }

def twoThirdsHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.second_order_two_thirds_law"
        "The K41 second-order two-thirds law is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := inertialRangeLocator
    role := ClaimRole.mainTheorem
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := inertialRangeSupport.paradigms
    supports := [dimensionalSupport.id, inertialRangeSupport.id]
    dependencies := [secondOrderDimensionalHeader.id]
    summary :=
      "Given an inertial-range similarity law with dimension-matched powers, the second-order structure function obeys 2/3 scaling." }

def fourFifthsHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.third_order_four_fifths_law"
        "The K41 third-order four-fifths law is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := inertialRangeLocator
    role := ClaimRole.mainTheorem
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := inertialRangeSupport.paradigms
    supports := [dimensionalSupport.id, inertialRangeSupport.id]
    dependencies := [thirdOrderDimensionalHeader.id]
    summary :=
      "Given the typed Karman-Howarth inertial-range balance, Lean solves the radial normalization coefficient as -4/5 and rewrites the third-order law." }

def claimHeaders : List ClaimHeader :=
  [ secondOrderDimensionalHeader,
    thirdOrderDimensionalHeader,
    spectrumDimensionalHeader,
    twoThirdsHeader,
    fourFifthsHeader ]

end Meta

end PhysicsLogic.Turbulence
