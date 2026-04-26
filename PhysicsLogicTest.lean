import PhysicsLogic.Assumptions
import PhysicsLogic.Examples
import PhysicsLogic.Papers.Coleman2D
import PhysicsLogic.Papers.cTheorem
import PhysicsLogic.Papers.WeinbergWitten
import PhysicsLogic.Papers.WittenConstraints

/-!
# PhysicsLogic Smoke Tests

Local Lean checks for audit-sensitive invariants. This is not CI; it is a
lightweight build target for validating that key hardening changes remain
available to downstream files.
-/

namespace PhysicsLogicTest

open PhysicsLogic
open PhysicsLogic.Quantum
open PhysicsLogic.QFT.Wightman
open PhysicsLogic.QFT.Supersymmetry
open PhysicsLogic.GeneralRelativity
open PhysicsLogic.Examples.WightmanZero
open PhysicsLogic.Examples.SUSYQuantumMechanics
open PhysicsLogic.PaperLogic

def bianchiEntry : AssumptionEntry :=
  ⟨AssumptionId.bianchiImpliesConservation, "test entry"⟩

def conformalNullEntry : AssumptionEntry :=
  ⟨AssumptionId.conformalPreservesNull, "test entry"⟩

def qiKleinEntry : AssumptionEntry :=
  ⟨AssumptionId.qiKleinInequality, "test entry"⟩

def lorentzCancelEntry : AssumptionEntry :=
  ⟨AssumptionId.lorentzGroupInvMulCancel, "test entry"⟩

def noCloningEntry : AssumptionEntry :=
  ⟨AssumptionId.qiNoCloning, "test entry"⟩

example : bianchiEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example : conformalNullEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example : qiKleinEntry.classification.kind = AssumptionKind.importedMathematics := by
  native_decide

example :
    lorentzCancelEntry.classification.replacementTarget =
      some `PhysicsLogic.Symmetries.lorentzGroup := by
  native_decide

example :
    noCloningEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.no_universal_cloner_from_cross_terms := by
  native_decide

def mathSupportToken : MathSupportAssumption "test.math_support" ((1 : Nat) = 1) :=
  ⟨rfl⟩

def physicsAxiomToken : PhysicsAxiomatization "test.physics_axiom" ((2 : Nat) = 2) :=
  ⟨rfl⟩

def sourceClaimToken : SourceClaim :=
  { id := PhysicsLogic.PaperLogic.mkSupportId "test.source_claim"
    statement := (3 : Nat) = 3
    evidence := rfl
    notes := "Smoke-test source claim; not semantic content." }

example : (1 : Nat) = 1 :=
  MathSupportAssumption.discharge mathSupportToken

example : (2 : Nat) = 2 :=
  PhysicsAxiomatization.discharge physicsAxiomToken

example : (3 : Nat) = 3 :=
  SourceClaim.discharge sourceClaimToken

example :
    (sourceClaimToken.toSupportHeader "test source claim").id =
      PhysicsLogic.PaperLogic.mkSupportId "test.source_claim" :=
  rfl

example : SourceClaimAlignment sourceClaimToken sourceClaimToken :=
  ⟨rfl, Iff.rfl⟩

example :
    (PhysicsLogic.Philosophy.mkParadigmId
      "test.legacy_paradigm").IsLegacyString :=
  PhysicsLogic.Philosophy.mkParadigmId_isLegacyString "test.legacy_paradigm"

example :
    (PhysicsLogic.Philosophy.mkCanonicalParadigmId
      PhysicsLogic.Philosophy.CanonicalParadigmId.gaugeRedundancy).IsAudited :=
  PhysicsLogic.Philosophy.mkCanonicalParadigmId_isAudited
    PhysicsLogic.Philosophy.CanonicalParadigmId.gaugeRedundancy

example :
    (PhysicsLogic.Philosophy.mkAdhocFrameworkId
      "framework.test.adhoc"
      "local smoke-test framework outside the canonical taxonomy"
      "PhysicsLogicTest").IsAudited := by
  exact PhysicsLogic.Philosophy.mkAdhocFrameworkId_isAudited
    "framework.test.adhoc"
    "local smoke-test framework outside the canonical taxonomy"
    "PhysicsLogicTest"
    (by decide)
    (by decide)

example :
    (PhysicsLogic.PaperLogic.mkAdhocFrameworkId
      "framework.test.paperlogic_adhoc"
      "PaperLogic compatibility wrapper preserves audited taxonomy provenance"
      "PhysicsLogicTest").IsAudited := by
  exact PhysicsLogic.Philosophy.mkAdhocFrameworkId_isAudited
    "framework.test.paperlogic_adhoc"
    "PaperLogic compatibility wrapper preserves audited taxonomy provenance"
    "PhysicsLogicTest"
    (by decide)
    (by decide)

example :
    (PhysicsLogic.Philosophy.mkClaimId
      "claim.test.legacy").IsLegacyString :=
  PhysicsLogic.Philosophy.mkClaimId_isLegacyString "claim.test.legacy"

example :
    (PhysicsLogic.Philosophy.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT
    ).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT
    ).IsAudited :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId_isAudited
    PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT

example :
    (PhysicsLogic.PaperLogic.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.dualityIsStructuredEquivalence
    ).IsAudited :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId_isAudited
    PhysicsLogic.Philosophy.CanonicalClaimId.dualityIsStructuredEquivalence

example :
    (PhysicsLogic.Philosophy.mkCanonicalBridgeId
      PhysicsLogic.Philosophy.CanonicalBridgeId.witten1982RegulatorToSym
    ).IsAudited :=
  PhysicsLogic.Philosophy.mkCanonicalBridgeId_isAudited
    PhysicsLogic.Philosophy.CanonicalBridgeId.witten1982RegulatorToSym

example :
    (PhysicsLogic.Philosophy.mkCanonicalArgumentId
      PhysicsLogic.Philosophy.CanonicalArgumentId.stackBellChsh).IsAudited :=
  PhysicsLogic.Philosophy.mkCanonicalArgumentId_isAudited
    PhysicsLogic.Philosophy.CanonicalArgumentId.stackBellChsh

example :
    (PhysicsLogic.Philosophy.mkCanonicalPremiseId
      PhysicsLogic.Philosophy.CanonicalPremiseId.bellMeasurementIndependence
    ).IsAudited :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId_isAudited
    PhysicsLogic.Philosophy.CanonicalPremiseId.bellMeasurementIndependence

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.maturity =
      PaperMaturity.argumentMap :=
  rfl

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.maturity =
      PaperMaturity.theoremCarrier :=
  rfl

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.HasTheorem
      `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Paper.WeinbergWitten.manifest]

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.HasReusableTypeDebt
      `PhysicsLogic.Paper.WeinbergWitten.MasslessOneParticleState := by
  simp [PaperFileManifest.HasReusableTypeDebt,
    PhysicsLogic.Paper.WeinbergWitten.manifest]

example : PhysicsAssumption "test.math_support" ((1 : Nat) = 1) :=
  MathSupportAssumption.toPhysicsAssumption mathSupportToken

example : PhysicsAssumption "test.physics_axiom" ((2 : Nat) = 2) :=
  PhysicsAxiomatization.toPhysicsAssumption physicsAxiomToken

example : (zeroSchwartzFunction 4).profile = 0 :=
  rfl

example (f : SchwartzFunction 4) :
    ((zeroFieldDistribution Qubit 4).toSmeared f).domain = Set.univ :=
  rfl

example (phi : FieldDistribution Qubit 4)
    (points : Fin 2 → (Fin 4 → ℝ)) :
    (zeroWightmanFunctionTheory Qubit 4).pointwiseBoundaryValue
        phi 2 points = 0 :=
  zero_pointwiseBoundaryValue_eq Qubit 4 phi 2 points

example (phi : FieldDistribution Qubit 4)
    (tests : Fin 2 → SchwartzFunction 4) :
    (zeroWightmanFunctionTheory Qubit 4).wightmanFunctional
        phi 2 tests = 0 :=
  zero_wightmanFunctional_eq Qubit 4 phi 2 tests

example :
    twoModeSUSYAlgebra.numberOfSupercharges =
      twoModeSUSYAlgebra.supercharges.length :=
  twoModeSUSYAlgebra.numberOfSupercharges_eq_length

example : twoModeSUSYAlgebra.supercharges.length = 1 :=
  rfl

example : ∃ state, twoModeFockGrading.bosonicSector state :=
  twoModeFockGrading.bosonicSector_substantive

example : ∃ state, twoModeFockGrading.fermionicSector state :=
  twoModeFockGrading.fermionicSector_substantive

example (state : twoModeFockGrading.State) :
    twoModeFockGrading.bosonicSector state ↔
      twoModeFockGrading.parityOperator state = state :=
  twoModeFockGrading.bosonicSector_iff_fixed state

example : WittenIndexDefined trivialWittenIndexData :=
  trivialWittenIndex_defined

example : WittenIndexBetaIndependent trivialWittenIndexData :=
  trivialWittenIndex_betaIndependent

example : WittenIndexNonzero trivialWittenIndexData :=
  trivialWittenIndex_nonzero

example : pairedOddSupercharge.action
    (PhysicsLogic.Examples.SUSYQuantumMechanics.unpairedBosonicZeroMode) = 0 :=
  unpairedBosonicZeroMode_superchargeAnnihilated

example :
    ∀ state,
      pairedSpectrumSUSYAlgebra.anticommutator
          pairedOddSupercharge pairedOddSupercharge state =
        pairedSpectrumSUSYAlgebra.hamiltonian state :=
  pairedSpectrumHamiltonian_computed

example :
    WittenIndexDefined pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_defined

example :
    WittenIndexBetaIndependent pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_betaIndependent

example :
    WittenIndexNonzero pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_nonzero

example :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  pairedSpectrumSUSYQM_validates_nonzero_supercharge

example :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  pairedSpectrumSUSYQM_validates_computed_index

example :
    SUSYQMValidationCapability.infiniteDimensionalOscillator ∈
      pairedSpectrumSUSYQMExampleAudit.missingCapabilities :=
  pairedSpectrumSUSYQM_missing_infinite_oscillator

example :
    SUSYQMValidationCapability.z2Grading ∈
      twoModeSUSYQMExampleAudit.validatedCapabilities :=
  twoModeSUSYQM_validates_grading

example :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
      twoModeSUSYQMExampleAudit.missingCapabilities :=
  twoModeSUSYQM_missing_nonzero_supercharge

example :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
      twoModeSUSYQMExampleAudit.missingCapabilities :=
  twoModeSUSYQM_missing_computed_index

example : trivialSUSYQuantumMechanics.algebra.numberOfSupercharges = 1 :=
  rfl

example :
    trivialVacuumCriterion.HasVacuum := by
  refine ⟨0, rfl⟩

example {consts : GRConstants} {M : MassScale} {hM : M > 0}
    (st : SchwarzschildTheory consts M hM) :
    (PhysicsLogic.Examples.SchwarzschildBlackHole.SchwarzschildTheory.toBlackHole st).mass = M :=
  PhysicsLogic.Examples.SchwarzschildBlackHole.SchwarzschildTheory.toBlackHole_mass st

#check PhysicsLogic.Papers.Coleman2D.coleman_no_goldstone_2d
#check PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem

end PhysicsLogicTest
