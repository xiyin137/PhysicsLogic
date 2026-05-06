import PhysicsLogic.Assumptions
import PhysicsLogic.Examples
import PhysicsLogic.FluidMechanics
import PhysicsLogic.GeneralRelativity.Cosmology
import PhysicsLogic.GeneralRelativity.EnergyConditions
import PhysicsLogic.GeneralRelativity.GravitationalWaves
import PhysicsLogic.GeneralRelativity.Kerr
import PhysicsLogic.GeneralRelativity.ReissnerNordstrom
import PhysicsLogic.GeneralRelativity.Schwarzschild
import PhysicsLogic.GeneralRelativity.Singularities
import PhysicsLogic.GeneralRelativity.Supergravity
import PhysicsLogic.Philosophy.Relations
import PhysicsLogic.PaperLogic.Frontier
import PhysicsLogic.ParticlePhysics.StandardModel
import PhysicsLogic.ClassicalMechanics.Hamiltonian
import PhysicsLogic.QFT.AQFT
import PhysicsLogic.QFT.EFT
import PhysicsLogic.QFT.FrameworkTaxonomy
import PhysicsLogic.QFT.Frameworks
import PhysicsLogic.QFT.GaugeTheory.QCD
import PhysicsLogic.QFT.GaugeTheory.VectorLike
import PhysicsLogic.QFT.PathIntegral.Symmetries
import PhysicsLogic.QFT.Renormalization
import PhysicsLogic.QFT.CFT.TwoDimensional.CurrentAlgebras
import PhysicsLogic.QFT.Euclidean.MatrixQuantumMechanics
import PhysicsLogic.QFT.RG.WilsonianEffectiveAction
import PhysicsLogic.QuantumInformation
import PhysicsLogic.Papers.AMPS
import PhysicsLogic.Papers.Bell
import PhysicsLogic.Papers.Coleman2D
import PhysicsLogic.Papers.Kolmogorov
import PhysicsLogic.Papers.VafaWitten
import PhysicsLogic.Papers.cTheorem
import PhysicsLogic.Papers.WeinbergWitten
import PhysicsLogic.Papers.WittenConstraints
import PhysicsLogic.StringTheory.Backgrounds
import PhysicsLogic.StringTheory.Prologue
import PhysicsLogic.StringTheory.BosonicQuantization
import PhysicsLogic.StringTheory.HeteroticStringTheory
import PhysicsLogic.StringTheory.MatrixTheory
import PhysicsLogic.StringTheory.SuperstringQuantization
import PhysicsLogic.StringTheory.Conventions
import PhysicsLogic.StringTheory.Anomalies
import PhysicsLogic.StringTheory.EffectiveString

/-!
# PhysicsLogic Smoke Tests

Local Lean checks for audit-sensitive invariants. This is not CI; it is a
lightweight build target for validating that key hardening changes remain
available to downstream files.
-/

namespace PhysicsLogicTest

open PhysicsLogic
open PhysicsLogic.Quantum
open PhysicsLogic.QuantumInformation
open PhysicsLogic.QFT.Wightman
open PhysicsLogic.QFT.Supersymmetry
open PhysicsLogic.QFT.AQFT
open PhysicsLogic.Examples.ComplexScalarAQFT
open PhysicsLogic.GeneralRelativity
open PhysicsLogic.Examples.Free2DBosonCFT
open PhysicsLogic.Examples.IntegratedOneModeWightman
open PhysicsLogic.Examples.ClassicalHarmonicOscillator
open PhysicsLogic.Examples.MaxwellU1
open PhysicsLogic.Examples.MasslessAffineScalar
open PhysicsLogic.Examples.MasslessPlaneWaveScalar
open PhysicsLogic.Examples.CouetteFlow
open PhysicsLogic.Examples.PoiseuilleFlow
open PhysicsLogic.Examples.PlanarStagnationFlow
open PhysicsLogic.Examples.PlanarPotentialFlow
open PhysicsLogic.Examples.RankineHugoniotShock
open PhysicsLogic.Examples.SU2T3VacuumSector
open PhysicsLogic.Examples.WightmanZero
open PhysicsLogic.Examples.SUSYHarmonicOscillator
open PhysicsLogic.Examples.SUSYQuantumMechanics
open PhysicsLogic.PaperLogic
open PhysicsLogic.ParticlePhysics.StandardModel
open PhysicsLogic.ClassicalFieldTheory
open PhysicsLogic.QFT
open PhysicsLogic.QFT.EFT
open PhysicsLogic.QFT.CFT.TwoDimensional
open PhysicsLogic.QFT.Euclidean
open PhysicsLogic.QFT.PathIntegral
open PhysicsLogic.StringTheory
open PhysicsLogic.Examples

universe u v w x

def bianchiEntry : AssumptionEntry :=
  ⟨AssumptionId.bianchiImpliesConservation, "test entry"⟩

def perfectFluidEntry : AssumptionEntry :=
  ⟨AssumptionId.perfectFluidEnergyConditions, "test entry"⟩

def schwarzschildMetricEntry : AssumptionEntry :=
  ⟨AssumptionId.schwarzschildMetricWellFormed, "test entry"⟩

def rnMetricEntry : AssumptionEntry :=
  ⟨AssumptionId.reissnerNordstromMetricWellFormed, "test entry"⟩

def flrwMetricEntry : AssumptionEntry :=
  ⟨AssumptionId.flrwMetricWellFormed, "test entry"⟩

def conformalNullEntry : AssumptionEntry :=
  ⟨AssumptionId.conformalPreservesNull, "test entry"⟩

def qiKleinEntry : AssumptionEntry :=
  ⟨AssumptionId.qiKleinInequality, "test entry"⟩

def lorentzCancelEntry : AssumptionEntry :=
  ⟨AssumptionId.lorentzGroupInvMulCancel, "test entry"⟩

def wittenSUNVacuumSectorEntry : AssumptionEntry :=
  ⟨AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN, "test entry"⟩

def wittenT3RegulatorEntry : AssumptionEntry :=
  ⟨AssumptionId.wittenT3RegulatorPreservesSUSY, "test entry"⟩

def wittenT3SpectrumEntry : AssumptionEntry :=
  ⟨AssumptionId.wittenT3SpectrumDiscrete, "test entry"⟩

def wittenContinuumLimitEntry : AssumptionEntry :=
  ⟨AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent, "test entry"⟩

def noCloningEntry : AssumptionEntry :=
  ⟨AssumptionId.qiNoCloning, "test entry"⟩

def noDeletingEntry : AssumptionEntry :=
  ⟨AssumptionId.qiNoDeleting, "test entry"⟩

def noBroadcastingEntry : AssumptionEntry :=
  ⟨AssumptionId.qiNoBroadcasting, "test entry"⟩

example : bianchiEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example : conformalNullEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example : qiKleinEntry.classification.kind = AssumptionKind.importedMathematics := by
  native_decide

example :
    lorentzCancelEntry.classification.replacementTarget =
      some `PhysicsLogic.Symmetries.lorentz_inv_mul_cancel := by
  native_decide

example :
    noCloningEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.no_universal_cloner_from_cross_terms := by
  native_decide

example : noDeletingEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example : perfectFluidEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example :
    perfectFluidEntry.classification.replacementTarget =
      some `PhysicsLogic.GeneralRelativity.minkowskiRestPerfectFluid_satisfies_weakEnergyCondition := by
  native_decide

example : schwarzschildMetricEntry.classification.kind =
    AssumptionKind.mathematicalDebt := by
  native_decide

example :
    schwarzschildMetricEntry.classification.replacementTarget =
      some `PhysicsLogic.GeneralRelativity.SchwarzschildMetricChartData := by
  native_decide

example : rnMetricEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example :
    rnMetricEntry.classification.replacementTarget =
      some `PhysicsLogic.GeneralRelativity.ReissnerNordstromMetricChartData := by
  native_decide

example : flrwMetricEntry.classification.kind = AssumptionKind.mathematicalDebt := by
  native_decide

example :
    flrwMetricEntry.classification.replacementTarget =
      some `PhysicsLogic.GeneralRelativity.FLRWMetricChartData := by
  native_decide

example :
    noDeletingEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.no_universal_deleter_from_overlap := by
  native_decide

example : noBroadcastingEntry.classification.kind = AssumptionKind.importedMathematics := by
  native_decide

example : wittenSUNVacuumSectorEntry.classification.kind =
    AssumptionKind.importedPhysicsTheorem := by
  native_decide

example : wittenT3RegulatorEntry.classification.priority =
    ProofPriority.mustProve := by
  native_decide

example : wittenT3SpectrumEntry.classification.priority =
    ProofPriority.mustProve := by
  native_decide

example : wittenContinuumLimitEntry.classification.priority =
    ProofPriority.mustProve := by
  native_decide

example :
    noBroadcastingEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.NoBroadcastingTheoremData := by
  native_decide

example :
    PhysicsLogic.QuantumInformation.pauliX
      PhysicsLogic.Quantum.standardBasis.ket0 =
        PhysicsLogic.Quantum.standardBasis.ket1 :=
  PhysicsLogic.QuantumInformation.pauliX_ket0

example (ψ : PhysicsLogic.Quantum.Qubit) :
    PhysicsLogic.QuantumInformation.pauliX
      (PhysicsLogic.QuantumInformation.pauliX ψ) = ψ :=
  PhysicsLogic.QuantumInformation.pauliX_involutive ψ

example (ψ : PhysicsLogic.Quantum.Qubit) :
    PhysicsLogic.QuantumInformation.pauliZ
      (PhysicsLogic.QuantumInformation.pauliZ ψ) = ψ :=
  PhysicsLogic.QuantumInformation.pauliZ_involutive ψ

example (ψ : PhysicsLogic.Quantum.Qubit) :
    PhysicsLogic.QuantumInformation.pauliX
      (PhysicsLogic.QuantumInformation.pauliZ ψ) =
        -PhysicsLogic.QuantumInformation.pauliZ
          (PhysicsLogic.QuantumInformation.pauliX ψ) :=
  PhysicsLogic.QuantumInformation.pauliX_pauliZ_anticommute ψ

example :
    partialTraceSecondMatrix bellPhiPlusKernel =
      maximallyMixedQubitKernel :=
  partialTraceSecond_bellPhiPlus_eq_maximallyMixed

example :
    qubitMatrixTrace (partialTraceSecondMatrix bellPhiPlusKernel) = 1 :=
  partialTraceSecond_bellPhiPlus_trace_one

example :
    diagonalQubitVonNeumannEntropy
      (partialTraceSecondMatrix bellPhiPlusKernel) = Real.log 2 :=
  bellPhiPlus_partialTraceSecond_entropy_eq_log_two

example :
    qubitKernelPureFidelity
      (computationalProjectorKernel 0) (computationalProjectorKernel 1) = 0 :=
  computationalProjectorKernel_zero_one_fidelity

example :
    diagonalQubitKernelTraceDistance
      (computationalProjectorKernel 0) (computationalProjectorKernel 1) = 1 :=
  computationalProjectorKernel_zero_one_traceDistance

example (i j : Fin 2) :
    partialTraceSecondMatrix (productProjectorKernel i j) =
      computationalProjectorKernel i :=
  partialTraceSecond_productProjectorKernel_eq_left i j

example (i j : Fin 2) :
    partialTraceFirstMatrix (productProjectorKernel i j) =
      computationalProjectorKernel j :=
  partialTraceFirst_productProjectorKernel_eq_right i j

example :
    qubitKernelPauliXConjugation (computationalProjectorKernel 0) =
      computationalProjectorKernel 1 :=
  qubitKernelPauliXConjugation_projector_zero

example (ρ : QubitMatrixKernel) :
    qubitKernelPauliXConjugation (qubitKernelPauliXConjugation ρ) = ρ :=
  qubitKernelPauliXConjugation_involutive ρ

example :
    qubitKernelDephase balancedCoherentQubitKernel =
      maximallyMixedQubitKernel :=
  qubitKernelDephase_balancedCoherent_eq_maximallyMixed

example (ρ : QubitMatrixKernel) :
    qubitMatrixTrace (qubitKernelDephase ρ) = qubitMatrixTrace ρ :=
  qubitKernelDephase_trace_preserving ρ

example (ρ : QubitMatrixKernel) :
    qubitKernelDephase (qubitKernelDephase ρ) = qubitKernelDephase ρ :=
  qubitKernelDephase_idempotent ρ

def sourceClaimToken : SourceClaim :=
  { id := PhysicsLogic.PaperLogic.mkSupportId "test.source_claim"
    statement := (2 : Nat) = 2
    evidence := rfl
    notes := "Smoke-test source claim; not semantic content." }

example : (2 : Nat) = 2 :=
  SourceClaim.discharge sourceClaimToken

example : SourceClaimAlignment sourceClaimToken sourceClaimToken :=
  ⟨rfl, Iff.rfl⟩

def sourceClaimForSmokeClaim : SourceClaim :=
  { id := mkSupportId "test.source_claim_for"
    statement := (4 : Nat) = 4
    evidence := rfl
    notes := "Smoke-test aligned source claim; not semantic content." }

def sourceClaimForSmokeToken :
    SourceClaimFor "test.source_claim_for" ((4 : Nat) = 4) :=
  SourceClaimFor.exact
    "test.source_claim_for"
    sourceClaimForSmokeClaim
    rfl
    rfl

example : (4 : Nat) = 4 :=
  sourceClaimForSmokeToken.discharge

example :
    sourceClaimForSmokeToken.claim.id =
      mkSupportId "test.source_claim_for" :=
  sourceClaimForSmokeToken.support_eq

example (Target : Type*) :
    PhysicsLogic.StringTheory.WeylInvariantBackground
      (PhysicsLogic.StringTheory.zeroSigmaModelBetaData Target) :=
  PhysicsLogic.StringTheory.zeroSigmaModelBetaData_weylInvariant Target

example {Target : Type*} {β : PhysicsLogic.StringTheory.SigmaModelBetaData Target}
    {eom : PhysicsLogic.StringTheory.SpacetimeEffectiveEOMData Target}
    (identification : PhysicsLogic.StringTheory.BetaEOMIdentification β eom) :
    PhysicsLogic.StringTheory.WeylInvariantBackground β →
      (∀ x y : Target, eom.einsteinLike x y = 0) ∧
      (∀ x y : Target, eom.bFieldLike x y = 0) ∧
      (∀ x : Target, eom.dilatonLike x = 0) :=
  PhysicsLogic.StringTheory.betaEOMIdentification_weyl_implies_spacetimeEOM
    identification

example (n : ℕ) :
    PhysicsLogic.StringTheory.WeylInvariantBackground
        (PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem n).beta →
      (∀ x y : (Fin n → ℝ),
        (PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem n).effectiveEom.einsteinLike x y = 0) ∧
      (∀ x y : (Fin n → ℝ),
        (PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem n).effectiveEom.bFieldLike x y = 0) ∧
      (∀ x : (Fin n → ℝ),
        (PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem n).effectiveEom.dilatonLike x = 0) :=
  PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem_weyl_implies_spacetimeEOM n

example {k0 k1 : ℝ}
    (h_lightlike : PhysicsLogic.StringTheory.COneLightlikeMomentum k0 k1) :
    k0 * k0 = k1 * k1 :=
  PhysicsLogic.StringTheory.cOneLightlikeMomentum_massless_relation h_lightlike

example (N : ℕ) {c : ProbabilityWeight} (h_c : 0 ≤ c) :
    PhysicsLogic.StringTheory.LargeNFluxStringSuppression N
      (PhysicsLogic.StringTheory.largeNRealFluxAmplitude N c) :=
  PhysicsLogic.StringTheory.largeNRealFluxAmplitude_suppressed N h_c

example (C : PhysicsLogic.StringTheory.BRSTComplex) (psi : C.State)
    (h_exact : PhysicsLogic.StringTheory.BRSTExact C psi) :
    PhysicsLogic.StringTheory.BRSTClosed C psi :=
  PhysicsLogic.StringTheory.brst_exact_is_closed C psi h_exact

example (level : PhysicsLogic.StringTheory.ClosedBosonicLevel) :
    PhysicsLogic.StringTheory.closedBosonicLevelMismatch level = 0 ↔
      PhysicsLogic.StringTheory.closedBosonicLevelMatched level :=
  PhysicsLogic.StringTheory.closedBosonicLevelMismatch_zero_iff_levelMatched level

example {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : PhysicsLogic.StringTheory.ClosedBosonicLevel)
    (h_match : PhysicsLogic.StringTheory.closedBosonicLevelMatched level) :
    PhysicsLogic.StringTheory.closedBosonicMassSq alphaPrime level = 0 ↔
      level.leftLevel = 1 ∧ level.rightLevel = 1 :=
  PhysicsLogic.StringTheory.closedBosonicMassSq_zero_iff_massless_level
    h_alpha level h_match

example {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : PhysicsLogic.StringTheory.ClosedBosonicLevel)
    {k : ℕ} (h_k : 0 < k) :
    PhysicsLogic.StringTheory.closedBosonicMassSq alphaPrime level <
      PhysicsLogic.StringTheory.closedBosonicMassSq alphaPrime
        (PhysicsLogic.StringTheory.closedBosonicRaiseLevel level k) :=
  PhysicsLogic.StringTheory.closedBosonicMassSq_raiseLevel_gt
    h_alpha level h_k

example (tension : TensionScale) (ω : ℝ) (hω : ω ≠ 0) :
    PhysicsLogic.StringTheory.ReggeTrajectory tension
      (PhysicsLogic.StringTheory.foldedClosedStringEnergy tension ω)
      (PhysicsLogic.StringTheory.foldedClosedStringSpin tension ω) :=
  PhysicsLogic.StringTheory.foldedClosedString_reggeTrajectory tension ω hω

example (D : ℕ) :
    PhysicsLogic.StringTheory.bosonicTotalC D = 0 ↔ D = 26 :=
  PhysicsLogic.StringTheory.bosonicTotalCentralCharge_zero_iff_dimension_eq_26 D

def commentaryNoteAudit : NotesAuditRecord :=
  NotesAuditRecord.commentary `PhysicsLogicTest.commentaryNoteAudit

example :
  ¬ commentaryNoteAudit.classification.RequiresTypedReplacement ∨
      commentaryNoteAudit.typedReplacement ≠ none := by
  simp [commentaryNoteAudit, NotesAuditRecord.commentary]

def typedNoteAudit : NotesAuditRecord :=
  NotesAuditRecord.withTypedReplacement
    `PhysicsLogicTest.typedNoteAudit
    `PhysicsLogicTest.sourceClaimToken
    NoteSemanticClass.hiddenAssumption

example :
    ¬ typedNoteAudit.classification.RequiresTypedReplacement ∨
      typedNoteAudit.typedReplacement ≠ none := by
  simp [typedNoteAudit, NotesAuditRecord.withTypedReplacement]

example : typedNoteAudit.typedReplacement ≠ none := by
  simp [typedNoteAudit, NotesAuditRecord.withTypedReplacement]

example {Experiment : Type u} {Outcome : Type v}
    (theory : PhysicsLogic.Philosophy.OperationalTheory Experiment Outcome) :
    PhysicsLogic.Philosophy.IsPhysicallyEquivalent theory theory :=
  PhysicsLogic.Philosophy.physicallyEquivalent_refl theory

example {GaugeGroup : Type u} {Config : Type v} [Group GaugeGroup]
    (action : PhysicsLogic.Philosophy.GaugeAction GaugeGroup Config)
    (cfg : Config) (g : GaugeGroup) :
    (Quotient.mk (PhysicsLogic.Philosophy.gaugeSetoid action)
        (action.act g cfg) :
      PhysicsLogic.Philosophy.PhysicalState action) =
      Quotient.mk (PhysicsLogic.Philosophy.gaugeSetoid action) cfg :=
  PhysicsLogic.Philosophy.physicalState_gaugeInvariant action cfg g

example {Theory : Type u}
    (flow : PhysicsLogic.Philosophy.RGFlow.{u, v} Theory) :
    flow.cFunction flow.irScale ≤ flow.cFunction flow.uvScale :=
  PhysicsLogic.Philosophy.rgFlow_c_ir_le_uv flow

example {Cutoff : Type u} {Observable : Type v}
    (limit : PhysicsLogic.Philosophy.ContinuumLimit Cutoff Observable)
    {ε : ℝ} (hε : ε > 0) (obs : Observable) :
    ∃ cutoff₀, ∀ cutoff,
      limit.cutoffSmall cutoff cutoff₀ ->
        |limit.latticePrediction cutoff obs -
          limit.continuumPrediction obs| < ε :=
  PhysicsLogic.Philosophy.continuum_error_eventually_small limit hε obs

example :
    (PhysicsLogic.Philosophy.mkParadigmId
      "test.legacy_paradigm").provenance.status =
        PhysicsLogic.Philosophy.TaxonomyIdStatus.legacyString :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalParadigmId
      PhysicsLogic.Philosophy.CanonicalParadigmId.gaugeRedundancy).canonical =
        some PhysicsLogic.Philosophy.CanonicalParadigmId.gaugeRedundancy :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkAdhocFrameworkId
      "framework.test.adhoc"
      "local smoke-test framework outside the canonical taxonomy"
      "PhysicsLogicTest").provenance.status =
        PhysicsLogic.Philosophy.TaxonomyIdStatus.adhocAudited :=
  rfl

example :
    (PhysicsLogic.PaperLogic.mkAdhocFrameworkId
      "framework.test.paperlogic_adhoc"
      "PaperLogic compatibility wrapper preserves audited taxonomy provenance"
      "PhysicsLogicTest").provenance.sourceTag = "PhysicsLogicTest" :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkClaimId
      "claim.test.legacy").provenance.status =
        PhysicsLogic.Philosophy.TaxonomyIdStatus.legacyString :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT
    ).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.bellChshInequalityFiniteLHVT
    ).provenance.status =
      PhysicsLogic.Philosophy.TaxonomyIdStatus.canonical :=
  rfl

example :
    (PhysicsLogic.PaperLogic.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.dualityIsStructuredEquivalence
    ).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.dualityIsStructuredEquivalence :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalBridgeId
      PhysicsLogic.Philosophy.CanonicalBridgeId.witten1982RegulatorToSym
    ).canonical =
      some PhysicsLogic.Philosophy.CanonicalBridgeId.witten1982RegulatorToSym :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalArgumentId
      PhysicsLogic.Philosophy.CanonicalArgumentId.stackBellChsh).canonical =
        some PhysicsLogic.Philosophy.CanonicalArgumentId.stackBellChsh :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalPremiseId
      PhysicsLogic.Philosophy.CanonicalPremiseId.bellMeasurementIndependence
    ).canonical =
      some PhysicsLogic.Philosophy.CanonicalPremiseId.bellMeasurementIndependence :=
  rfl

example (record : MisconceptionRecord) :
    record.formalAnchor.name ≠ Lean.Name.anonymous :=
  record.formalAnchor.nonanonymous

example :
    Bell.Meta.absorbedTheorems =
      [ `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality,
        `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals,
        `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater,
        `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem,
        `PhysicsLogic.QuantumInformation.BellCHSH.quantum_mechanics_violates_local_realism ] :=
  rfl

example :
    ¬∃ (theory : PhysicsLogic.QuantumInformation.BellCHSH.LHVT),
      ∀ (a b : PhysicsLogic.QuantumInformation.BellCHSH.Setting),
        PhysicsLogic.QuantumInformation.BellCHSH.lhvt_correlation theory a b =
          PhysicsLogic.QuantumInformation.BellCHSH.quantum_correlation_singlet a b :=
  PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem

example :
    `PhysicsLogic.PaperLogic.Catalog.Misconceptions.measurement_independence_optional ∈
      Bell.Meta.finiteCHSHFaithfulnessLedger.associatedMisconceptions := by
  simp [Bell.Meta.finiteCHSHFaithfulnessLedger]

example :
    ∃ sibling ∈ Bell.Meta.finiteCHSHFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality := by
  simp [Bell.Meta.finiteCHSHFaithfulnessLedger]

example :
    Bell.Meta.readerReconstruction.status =
      ReaderReconstructionStatus.passes :=
  rfl

example :
    `Bell.Meta.finiteCHSHFaithfulnessLedger ∈
      Bell.Meta.readerReconstruction.requiredLedgers := by
  simp [Bell.Meta.readerReconstruction]

example :
    Bell.Meta.readerReconstruction.argumentChain =
      Bell.Meta.absorbedTheorems :=
  rfl

example :
    Bell.Meta.readerReconstruction.mainConclusionTheorem =
      some `Bell.Meta.finiteCHSHMainDerivation :=
  rfl

example :
    `Bell.Meta.finiteCHSHMainDerivation ∈
      Bell.Meta.readerReconstruction.derivationTheorems := by
  simp [Bell.Meta.readerReconstruction]

example :
    { item := `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
      kind := PaperContentBoundaryKind.derivedInLean
      dependsOn :=
        [ `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality,
          `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater ] } ∈
      Bell.Meta.readerReconstruction.contentBoundaries := by
  simp [Bell.Meta.readerReconstruction]

example :
    PhysicsLogic.Papers.Coleman2D.Meta.absorbedTheorems =
      [ `PhysicsLogic.QFT.Euclidean.Coleman2D.coleman_no_goldstone_2d,
        `PhysicsLogic.Papers.Coleman2D.coleman_no_continuous_ssb_in_2d ] :=
  rfl

example :
    ((PhysicsLogic.Papers.Coleman2D.Meta.noGoldstoneHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.colemanNoContinuousSSB2D :=
  rfl

example :
    ∃ gap ∈ PhysicsLogic.Papers.Coleman2D.Meta.noContinuousSSBFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.Coleman2D.ColemanSourceHypotheses.ward_identity_goldstone := by
  simp [PhysicsLogic.Papers.Coleman2D.Meta.noContinuousSSBFaithfulnessLedger]

example :
    PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction.status =
      ReaderReconstructionStatus.partiallyReconstructible :=
  rfl

example :
    `PhysicsLogic.Papers.Coleman2D.ColemanSourceHypotheses.ward_identity_goldstone ∈
      PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction.blockingGaps := by
  simp [PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction]

example :
    `PhysicsLogic.Papers.Coleman2D.Meta.noContinuousSSBFaithfulnessLedger ∈
      PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction.requiredLedgers := by
  simp [PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction]

example :
    PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction.mainConclusionTheorem =
      some
        `PhysicsLogic.Papers.Coleman2D.colemanNoContinuousSSBMainDerivation :=
  rfl

example :
    `PhysicsLogic.Papers.Coleman2D.colemanNoContinuousSSBMainDerivation ∈
      PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.Coleman2D.ColemanSourceHypotheses.ward_identity_goldstone ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary := by
  simp [PhysicsLogic.Papers.Coleman2D.Meta.readerReconstruction]

example :
    `PhysicsLogic.Papers.Zamolodchikov1986.zamolodchikov_c_theorem ∈
      PhysicsLogic.Papers.Zamolodchikov1986.Meta.theoremNames := by
  simp [PhysicsLogic.Papers.Zamolodchikov1986.Meta.theoremNames]

example :
    ((PhysicsLogic.Papers.Zamolodchikov1986.Meta.monotonicityHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.zamolodchikovCFunctionMonotone :=
  rfl

example :
    `PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem ∈
      PhysicsLogic.Papers.Zamolodchikov1986.Meta.theoremNames := by
  simp [PhysicsLogic.Papers.Zamolodchikov1986.Meta.theoremNames]

example :
    ((PhysicsLogic.Papers.Zamolodchikov1986.Meta.irreversibilityHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.zamolodchikovRGIrreversibility :=
  rfl

example :
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.readerReconstruction.mainConclusionTheorem =
      some
        `PhysicsLogic.Papers.Zamolodchikov1986.zamolodchikov1986MainDerivation :=
  rfl

example :
    `PhysicsLogic.Papers.Zamolodchikov1986.zamolodchikov1986MainDerivation ∈
      PhysicsLogic.Papers.Zamolodchikov1986.Meta.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Papers.Zamolodchikov1986.Meta.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.Zamolodchikov1986.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.Zamolodchikov1986.CTheoremSetup.unitarity_positivity ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary := by
  simp [PhysicsLogic.Papers.Zamolodchikov1986.Meta.readerReconstruction]

example :
    PhysicsLogic.Turbulence.Meta.readerReconstruction.mainConclusionTheorem =
      some `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance :=
  rfl

example :
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance ∈
      PhysicsLogic.Turbulence.Meta.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ boundary ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ boundary ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law ∧
        boundary.kind = PaperContentBoundaryKind.physicsAssumption := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ boundary ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law ∧
        boundary.kind = PaperContentBoundaryKind.physicsAssumption := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ boundary ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ boundary ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ step ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.argumentLedger,
      step.step =
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance ∧
        step.kind = PaperArgumentStepKind.derivation ∧
        `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity ∈
          step.dependsOn ∧
        `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity ∈
          step.dependsOn ∧
        `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance ∈
          step.dependsOn := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ step ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.argumentLedger,
      step.step =
        `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance ∧
        step.kind = PaperArgumentStepKind.theorem ∧
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary ∈
          step.dependsOn ∧
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance ∈
          step.dependsOn := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ∈
      PhysicsLogic.Turbulence.Meta.theoremNames := by
  simp [PhysicsLogic.Turbulence.Meta.theoremNames]

example :
    ∃ step ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.argumentLedger,
      step.step =
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ∧
        step.kind = PaperArgumentStepKind.theorem ∧
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary ∈
          step.dependsOn ∧
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance ∈
          step.dependsOn := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example :
    ∃ boundary ∈ PhysicsLogic.Turbulence.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ∈
          boundary.dependsOn := by
  simp [PhysicsLogic.Turbulence.Meta.readerReconstruction]

example (boundary :
    PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary) :
    5 * boundary.coefficient = -4 :=
  PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance
    boundary

example (boundary :
    PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary) :
    boundary.coefficient = -(4 : ℝ) / 5 :=
  PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths
    boundary

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (kh :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance s) :
    kh.toFluidFluxBoundary.coefficient = kh.coefficient :=
  rfl

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (kh :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance s) :
    5 * kh.coefficient * kh.radialDissipationScale =
      -4 * kh.radialDissipationScale +
        kh.anisotropyInhomogeneityResidual + kh.viscousResidual +
        kh.forcingResidual + kh.integrationConstant :=
  PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance
    s kh

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (kh :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance s) :
    kh.coefficient = -(4 : ℝ) / 5 :=
  PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance
    s kh

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (kh :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit s) :
    5 * kh.coefficient * kh.radialDissipationScale =
      -4 * kh.radialDissipationScale :=
  PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit
    s kh

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (kh :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit s) :
    kh.coefficient = -(4 : ℝ) / 5 :=
  PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit
    s kh

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (radial :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance s) :
    5 * radial.coefficient = -4 :=
  PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance
    s radial

example (s : PhysicsLogic.Turbulence.TurbulenceSetup)
    (radial :
      PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance s) :
    radial.coefficient = -(4 : ℝ) / 5 :=
  PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance
    s radial

example :
    PhysicsLogic.Paper.VafaWitten.Meta.readerReconstruction.mainConclusionTheorem =
      some `PhysicsLogic.Paper.VafaWitten.vafaWittenMainDerivation :=
  rfl

example :
    `PhysicsLogic.Paper.VafaWitten.vafaWittenMainDerivation ∈
      PhysicsLogic.Paper.VafaWitten.Meta.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Paper.VafaWitten.Meta.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.VafaWitten.Meta.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.positiveEuclideanWeight ∧
        boundary.kind = PaperContentBoundaryKind.physicsAssumption := by
  simp [PhysicsLogic.Paper.VafaWitten.Meta.readerReconstruction]

example :
    _root_.AMPS.Meta.absorbedTheorems =
      [ `AMPS.amps_firewall_paradox,
        `AMPS.mutual_info_EL_zero_and_pos ] :=
  rfl

example :
    _root_.AMPS.Meta.readerReconstruction.status =
      ReaderReconstructionStatus.partiallyReconstructible :=
  rfl

example :
    `AMPS.AMPSSetup.page_theorem ∈
      _root_.AMPS.Meta.readerReconstruction.blockingGaps := by
  simp [_root_.AMPS.Meta.readerReconstruction]

example :
    `AMPS.AMPSSetup.product_from_purity ∈
      _root_.AMPS.Meta.readerReconstruction.blockingGaps := by
  simp [_root_.AMPS.Meta.readerReconstruction]

example :
    `AMPS.Meta.firewallFaithfulnessLedger ∈
      _root_.AMPS.Meta.readerReconstruction.requiredLedgers := by
  simp [_root_.AMPS.Meta.readerReconstruction]

example :
    `AMPS.amps_firewall_paradox ∈
      _root_.AMPS.Meta.readerReconstruction.theoremInventory := by
  simp [_root_.AMPS.Meta.readerReconstruction, _root_.AMPS.Meta.absorbedTheorems]

example :
    _root_.AMPS.Meta.readerReconstruction.mainConclusionTheorem =
      some `AMPS.Meta.ampsFirewallMainDerivation :=
  rfl

example :
    `AMPS.Meta.ampsFirewallMainDerivation ∈
      _root_.AMPS.Meta.readerReconstruction.derivationTheorems := by
  simp [_root_.AMPS.Meta.readerReconstruction]

example :
    ∃ boundary ∈ _root_.AMPS.Meta.readerReconstruction.contentBoundaries,
      boundary.item = `AMPS.AMPSSetup.page_theorem ∧
        boundary.kind = PaperContentBoundaryKind.physicsAssumption := by
  simp [_root_.AMPS.Meta.readerReconstruction]

example {bh : _root_.AMPS.BlackHole}
    (setup : _root_.AMPS.AMPSSetup bh) (h_old : bh.is_old) :
    False :=
  _root_.AMPS.amps_firewall_paradox setup h_old

example {bh : _root_.AMPS.BlackHole}
    (setup : _root_.AMPS.AMPSSetup bh) (h_old : bh.is_old) :
    _root_.AMPS.mutual_info_EL setup = 0 ∧
      _root_.AMPS.mutual_info_EL setup > 0 :=
  _root_.AMPS.mutual_info_EL_zero_and_pos setup h_old

def frontierSmokeSupport : SupportId :=
  mkSupportId "test.frontier.numerical_bound"

def frontierUnitBound : NumericalBound :=
  { quantityName := "unit interval smoke bound"
    quantity := 1
    lower := 0
    upper := 2
    lower_le_quantity := by norm_num
    quantity_le_upper := by norm_num
    methodSupport := frontierSmokeSupport }

example : frontierUnitBound.lower ≤ frontierUnitBound.upper :=
  frontierUnitBound.lower_le_quantity.trans frontierUnitBound.quantity_le_upper

example {P : Prop} {conjecture : Conjecture P}
    (promotion : ConjecturePromotion conjecture) :
    ConjectureProofMethod :=
  promotion.proofMethod

example {P : Prop} {conjecture : Conjecture P}
    (promotion : ConjecturePromotion conjecture) :
    promotion.promotedClaim.header.id = conjecture.header.id :=
  promotion.sameClaimId

example :
    su3SquaredU1Anomaly oneGenerationMultiplets = 0 :=
  minimal_su3SquaredU1Anomaly_cancel

example :
    su2SquaredU1Anomaly oneGenerationMultiplets = 0 :=
  minimal_su2SquaredU1Anomaly_cancel

example :
    gravitationalU1Anomaly oneGenerationMultiplets = 0 :=
  minimal_gravitationalU1Anomaly_cancel

example :
    u1CubedAnomaly oneGenerationMultiplets = 0 :=
  minimal_u1CubedAnomaly_cancel

example : minimalFermionContent.generations = 3 :=
  rfl

example :
    StandardModelBareTermKind.counterterm ∈ allStandardModelBareTermKinds :=
  by simp [allStandardModelBareTermKinds]

example (d : ℕ) (f g : SchwartzMap (Fin d → ℝ) ℂ) :
    rankOneTwoPointDistribution d (fun i : Fin 2 => if i = 0 then f else g) =
      profileIntegralCLM d f * profileIntegralCLM d g :=
  rankOneTwoPointDistribution_apply_pair d f g

example {H : Type u} [QuantumStateSpace H] {d : ℕ}
    (witness : NonzeroIntegratedTest d) :
    (integratedWightmanFunctionTheory H d).smearedTwoPointWightman
      (integratedScalarFieldDistribution H d) witness.test witness.test ≠ 0 :=
  integrated_smearedTwoPoint_nonzero_of_test H witness

example {H : Type u} [QuantumStateSpace H] {d : ℕ}
    (witness : NonzeroIntegratedTest d) :
    (modelOfWitness H witness).theory.smearedTwoPointWightman
      (modelOfWitness H witness).field
      (modelOfWitness H witness).witness.test
      (modelOfWitness H witness).witness.test ≠ 0 :=
  (modelOfWitness H witness).twoPoint_nonzero

example :
    IntegratedOneModeValidatedCapability.nonzeroDistributionalTwoPoint ∈
      integratedOneModeAudit.validated :=
  integratedOneModeAudit.validatesNonzeroTwoPoint

example :
    IntegratedOneModeMissingCanonicalCapability.kleinGordonEquation ∈
      integratedOneModeAudit.missingCanonical :=
  integratedOneModeAudit.recordsMissingKleinGordon

example {Theory : Type u}
    (qft : UVCompleteLocalQFT.{u, v, w, x} Theory) :
    QFTFramework.IsNonPerturbativelyDefined
      (qft.toQFTFramework (mkCanonicalFrameworkId .qftWightman)) :=
  QFTFramework.nonperturbative_of_status
    (qft.toQFTFramework (mkCanonicalFrameworkId .qftWightman))
    UVCompletionStatus.NonperturbativelyDefined.rigorousUVComplete

example (framework : QFTFramework.{u, v, w, x}) :
    framework.toTheoryView.id = framework.id :=
  rfl

example {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration)
    {op : eft.OperatorBasis}
    (h : eft.includedAtTruncation op eft.truncationOrder) :
    Nonempty (eft.operator op).SymmetryCertificate :=
  eft.included_operator_symmetryCertificate h

example {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) :
    QFTFramework.IsPerturbative
      (eft.toQFTFramework (mkCanonicalFrameworkId .qftRenormalized)) :=
  QFTFramework.perturbative_of_status
    (eft.toQFTFramework (mkCanonicalFrameworkId .qftRenormalized))
    UVCompletionStatus.PerturbativeByDefinition.derivativeExpansion

example {FieldConfiguration : Type u}
    (eft : PerturbativeDerivativeEFT.{u, v, w, x} FieldConfiguration) :
    eft.toTheoryView.id = mkCanonicalFrameworkId .qftRenormalized :=
  rfl

example (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    framework.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT :=
  framework.mode_ne_perturbativeDerivativeEFT_of_nonperturbativeStatus hstatus

example (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    ¬ UVCompletionStatus.PerturbativeByDefinition framework.uvStatus :=
  framework.not_perturbativeByDefinition_of_nonperturbativeStatus hstatus

example (framework : QFTFramework.{u, v, w, x})
    (hstatus :
      UVCompletionStatus.NonperturbativelyDefined framework.uvStatus) :
    ¬ framework.IsPerturbative :=
  framework.not_IsPerturbative_of_nonperturbativeStatus hstatus

example {MicroscopicTheory : Type u} {EffectiveField : Type v}
    {Scale : Type w}
    (action :
      PhysicsLogic.QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT :=
  action.not_derivative_eft

example {MicroscopicTheory : Type u} {EffectiveField : Type v}
    {Scale : Type w}
    (action :
      PhysicsLogic.QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.scaleOrder.le action.uvScale action.irScale :=
  action.uv_le_ir_in_scaleOrder

example {MicroscopicTheory : Type u} {EffectiveField : Type v}
    {Scale : Type w}
    (action :
      PhysicsLogic.QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale)
    (scale : Scale) :
    0 ≤ (action.coarseGrainingCertificate scale).errorBound :=
  action.coarseGraining_controlled scale

example {MicroscopicTheory : Type u} {EffectiveField : Type v}
    {Scale : Type w}
    (action :
      PhysicsLogic.QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    QFTFramework.IsNonPerturbativelyDefined
      (action.toQFTFramework (mkCanonicalFrameworkId .qftWilsonianRG)) :=
  QFTFramework.nonperturbative_of_status
    (action.toQFTFramework (mkCanonicalFrameworkId .qftWilsonianRG))
    UVCompletionStatus.NonperturbativelyDefined.wilsonianDescendant

example {MicroscopicTheory : Type u} {EffectiveField : Type v}
    {Scale : Type w}
    (action :
      PhysicsLogic.QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory
        MicroscopicTheory EffectiveField Scale) :
    action.toTheoryView.id = mkCanonicalFrameworkId .qftWilsonianRG :=
  rfl

example (sector : PhysicsLogic.QFT.GaugeTheory.QCD.QCDSector.{u, v, w, x}) :
    sector.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT :=
  sector.not_perturbativeDerivativeEFT

example (sector : PhysicsLogic.QFT.GaugeTheory.QCD.QCDSector.{u, v, w, x}) :
    QFTFramework.IsNonPerturbativelyDefined
      (sector.toQFTFramework (mkCanonicalFrameworkId .gaugeYangMills)) :=
  QFTFramework.nonperturbative_of_status
    (sector.toQFTFramework (mkCanonicalFrameworkId .gaugeYangMills))
    UVCompletionStatus.NonperturbativelyDefined.asymptoticallyFreeSector

example (sector : PhysicsLogic.QFT.GaugeTheory.QCD.QCDSector.{u, v, w, x}) :
    sector.toTheoryView.id = mkCanonicalFrameworkId .gaugeYangMills :=
  rfl

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d)
    (Φ : lagrangian.fieldConfiguration) (x : SpaceTime) :
    lagrangian.density Φ x =
      lagrangian.gaugeKineticTerm Φ x +
      lagrangian.fermionKineticTerm Φ x +
      lagrangian.higgsKineticTerm Φ x +
      lagrangian.yukawaTerm Φ x +
      lagrangian.higgsPotentialTerm Φ x +
      lagrangian.gaugeFixingTerm Φ x +
      lagrangian.ghostTerm Φ x +
      lagrangian.countertermContribution Φ x :=
  lagrangian.counterterms_are_terms Φ x

example (role : PhysicsLogic.QFT.Renormalization.LagrangianTermRole) :
    role = PhysicsLogic.QFT.Renormalization.LagrangianTermRole.kinetic ∨
    role = PhysicsLogic.QFT.Renormalization.LagrangianTermRole.interaction ∨
    role = PhysicsLogic.QFT.Renormalization.LagrangianTermRole.source ∨
    role = PhysicsLogic.QFT.Renormalization.LagrangianTermRole.gaugeFixing ∨
    role = PhysicsLogic.QFT.Renormalization.LagrangianTermRole.ghost ∨
    role = PhysicsLogic.QFT.Renormalization.LagrangianTermRole.regulator :=
  PhysicsLogic.QFT.Renormalization.LagrangianTermRole.exhaustive_without_intrinsic_counterterm role

example (role : PhysicsLogic.QFT.PathIntegral.BareActionTermRole) :
    role = PhysicsLogic.QFT.PathIntegral.BareActionTermRole.kinetic ∨
    role = PhysicsLogic.QFT.PathIntegral.BareActionTermRole.interaction ∨
    role = PhysicsLogic.QFT.PathIntegral.BareActionTermRole.source ∨
    role = PhysicsLogic.QFT.PathIntegral.BareActionTermRole.gaugeFixing ∨
    role = PhysicsLogic.QFT.PathIntegral.BareActionTermRole.ghost ∨
    role = PhysicsLogic.QFT.PathIntegral.BareActionTermRole.regulator :=
  PhysicsLogic.QFT.PathIntegral.BareActionTermRole.exhaustive_without_intrinsic_counterterm role

example {FieldConfiguration Regulator : Type*}
    (lagrangian :
      PhysicsLogic.QFT.Renormalization.BareLagrangianPresentation
        FieldConfiguration Regulator)
    (term :
      PhysicsLogic.QFT.Renormalization.LagrangianTerm
        FieldConfiguration lagrangian.ActionValue Regulator)
    (hterm : term ∈ lagrangian.countertermTerms) :
    term ∈ lagrangian.terms :=
  lagrangian.countertermTermsAreTerms term hterm

example {F : Type*}
    (presentation : PhysicsLogic.QFT.PathIntegral.BareActionPresentation F)
    {term : PhysicsLogic.QFT.PathIntegral.BareActionTermData F}
    (hterm : term ∈ presentation.countertermTerms) :
    term ∈ presentation.terms :=
  presentation.countertermTermsAreTerms term hterm

noncomputable example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {m n : ℕ} (M : Supermatrix G m n)
    (hD : BlockDInverse ops M) :
    EvenSubalgebra G :=
  Berezinian ops M hD

example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    {F₁ F₂ : Type*}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂) :
    EvenSubalgebra G :=
  fermionicBerezinianEval f

example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    {F₁ F₂ F₃ : Type*}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂)
    (g : FermionicFieldRedefinition G ops projection F₂ F₃) :
    fermionicBerezinianWeight (composeFermionic f g) =
      fermionicBerezinianWeight f * fermionicBerezinianWeight g :=
  fermionic_berezinian_composition f g

example :
    (AssumptionEntry.classification
      ⟨AssumptionId.pathIntegralBerezinianMultiplicativity, "test entry"⟩).kind =
      AssumptionKind.importedMathematics :=
  rfl

noncomputable example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    {F : Type*} (S : GradedActionFunctional G F) :
    ComplexActionFunctional F :=
  S.toComplex projection

example :
    twoPointBosonicAction.eval 0 ≠ twoPointBosonicAction.eval 1 :=
  twoPointBosonicAction_nonconstant

example {G : GrassmannAlgebra}
    (h_nontrivial : EvenSubalgebra.zero G ≠ EvenSubalgebra.one G) :
    (GradedActionFunctional.twoPointEvenWitness G).eval 0 ≠
      (GradedActionFunctional.twoPointEvenWitness G).eval 1 :=
  GradedActionFunctional.twoPointEvenWitness_nonconstant h_nontrivial

example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (audit : FermionicActionBoundaryAudit G ops projection F) (φ : F) :
    ∃ value : EvenSubalgebra G, audit.action.eval φ = value :=
  audit.action_values_even φ

example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (audit : FermionicActionBoundaryAudit G ops projection F) (φ : F) :
    audit.projectedAction.eval φ = projection.toComplex (audit.action.eval φ) :=
  audit.projected_eval_eq φ

example {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    {F : Type*} (data : GradedPathIntegralData G ops projection F)
    (O : data.observables) (φ : F) :
    EvenSubalgebra G :=
  data.evenIntegrand O φ

example :
    (AssumptionEntry.classification
      ⟨AssumptionId.aqftGnsExistence, "test entry"⟩).kind =
      AssumptionKind.importedMathematics :=
  rfl

example :
    (AssumptionEntry.classification
      ⟨AssumptionId.wightmanReehSchlieder, "test entry"⟩).kind =
      AssumptionKind.importedPhysicsTheorem :=
  rfl

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (brstData : StandardModelBRSTStructure lagrangian) :
    brstData.brst (brstData.brst brstData.gaugeFixingFermion) =
      brstData.zeroFunctional :=
  brstData.brst_squared_zero_on_gaugeFixingFermion

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    {pathIntegral : StandardModelRegularizedPathIntegral lagrangian}
    (definition : StandardModelPhysicalCouplingDefinition pathIntegral)
    (regulator : pathIntegral.Regulator) :
    definition.couplingResidual regulator
      (definition.bareCouplingAtRegulator regulator)
      definition.physicalCoupling = 0 :=
  definition.couplingResidual_vanishes regulator

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.derivativeExpansionEFT.definitionMode =
      QFTDefinitionMode.perturbativeDerivativeEFT :=
  rfl

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.qcdSector.definitionMode ≠
      QFTDefinitionMode.perturbativeDerivativeEFT :=
  classification.qcdSector_not_derivativeEFT

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (framework : StandardModelCompositeFramework lagrangian) :
    framework.electroweakSubsector.toQFTFramework.uvStatus ≠
      framework.qcdSubsector.toQFTFramework.uvStatus :=
  framework.has_distinct_uv_statuses

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.compositeFramework.qcdSubsector.toQFTFramework.uvStatus =
      UVCompletionStatus.asymptoticallyFreeUVCompleteSector :=
  rfl

example (data : HeteroticWorldsheetData) :
    SourceClaim :=
  data.localChiralSupersymmetry

example (D : ℕ) :
    rnsTotalC D = 0 ↔ D = 10 :=
  rns_totalC_zero_iff_dimension_ten D

example :
    openSectorLevelValue WorldsheetFermionSector.neveuSchwarz (1 / 2) = 0 :=
  neveuSchwarz_half_level_is_massless

example (variant : TypeIIVariant) :
    typeIIGSOIsChiral (typeIIGSOChoice variant) ↔ variant = TypeIIVariant.iib :=
  typeIIGSOChoice_chiral_iff_iib variant

example {alphaPrime : ℝ} (h_alpha : 0 < alphaPrime)
    (level : ClosedRNSLevel) (h_match : closedRNSLevelMatched level) :
    closedRNSMassSq alphaPrime level = 0 ↔
      level.leftOscillator = 0 ∧ level.rightOscillator = 0 :=
  closedRNSMassSq_zero_iff_level_zero h_alpha level h_match

example (C : SuperBRSTComplex) (psi : C.State)
    (h_exact : SuperBRSTExact C psi) :
    SuperBRSTClosed C psi :=
  superBRST_exact_is_closed C psi h_exact

example (gs alphaPrime : ℝ) :
    heteroticYangMillsCoupling gs alphaPrime =
      2 * heteroticKappa gs / Real.sqrt alphaPrime :=
  heteroticYangMills_eq_two_kappa_over_sqrt gs alphaPrime

example {alphaPrime go : ℝ} (h_alpha : 0 < alphaPrime) (h_go : go ≠ 0) :
    0 < bosonicDbraneTensionFromOpen alphaPrime go :=
  bosonicDbraneTensionFromOpen_positive h_alpha h_go

example (planckMass11 : ℝ) :
    mTheoryFivebraneTension planckMass11 =
      mTheoryMembraneTension planckMass11 ^ (2 : ℕ) / (2 * Real.pi) :=
  mTheoryFivebraneTension_eq_membrane_sq_div_two_pi planckMass11

example :
    typeIIBTotalAnomalyCoefficients = Anomaly12Coefficients.zero :=
  typeIIBTotalAnomalyCoefficients_eq_zero

example (trR6 trR4trR2 trR2Cubed : ℂ) :
    Anomaly12Coefficients.eval typeIIBTotalAnomalyCoefficients
      trR6 trR4trR2 trR2Cubed = 0 :=
  typeIIBAnomalyPolynomial_eval_eq_zero trR6 trR4trR2 trR2Cubed

example (mwPolynomial x8 trR2 trAdjF2 : ℂ) :
    typeIHeteroticTotalAfterTraceIdentities 496 mwPolynomial x8 trR2 trAdjF2 =
      typeIHeteroticFactorizedPolynomial x8 trR2 trAdjF2 :=
  typeIHeteroticTotal_dim496_factorizes mwPolynomial x8 trR2 trAdjF2

example {rankN transverseDim : ℕ}
    (positions : Fin transverseDim → Fin rankN → ℝ) :
    bfssBosonicCommutatorPotential (diagonalD0Configuration positions) = 0 :=
  diagonalD0Configuration_bfssPotential_zero positions

example :
    matrixEntryNormSq (matrixCommutator twoD0SigmaZ twoD0SigmaX) = 8 :=
  twoD0SigmaZ_sigmaX_commutator_normSq

example :
    bfssBosonicCommutatorPotential twoD0NoncommutingConfiguration = 16 :=
  twoD0NoncommutingConfiguration_bfssPotential_eq_sixteen

example (lambda : ℝ) :
    HasDerivAt cOneInvertedHarmonicPotential (-lambda) lambda :=
  cOneInvertedHarmonicPotential_hasDerivAt lambda

example (mu lambda : ℝ) :
    cOneFermiDensity mu lambda = cOneGroundDensity mu lambda :=
  by
    unfold cOneFermiDensity cOneGroundDensity cOneFermiPPlus cOneFermiPMinus
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring

example (mu omega1 omega2 : ℝ) :
    collectiveBornOneToTwoAmplitude mu omega1 omega2 =
      collectiveBornOneToTwoAmplitude mu omega2 omega1 :=
  by
    unfold collectiveBornOneToTwoAmplitude
    ring

example (cutoffL bareEnergy : ℝ) :
    longStringRenormalizedEnergy cutoffL bareEnergy +
      (cutoffL - 1) / Real.pi = bareEnergy :=
  by
    unfold longStringRenormalizedEnergy
    ring

example {d : Nat} (net : AlgebraNet d) (O : Set (SpaceTimePointD d)) :
    CStarAlgebra (net.Algebra O) :=
  inferInstance

example {d : Nat} (net : AlgebraNet d)
    {O₁ O₂ : Set (SpaceTimePointD d)} (h : O₁ ⊆ O₂)
    (A B : net.Algebra O₁) :
    net.inclusion h (A * B) =
      net.inclusion h A * net.inclusion h B := by
  simp

example {d : Nat} (net : AlgebraNet d)
    {O : Set (SpaceTimePointD d)} (A : net.Algebra O) :
    net.norm (net.mul (net.adjoint A) A) = (net.norm A) ^ 2 :=
  net.norm_cstar A

example {d : Nat} [NeZero d] (net : AlgebraNet d)
    (O : Set (SpaceTimePointD d)) (g : PhysicsLogic.QFT.AQFT.PoincareTransformGen d)
    (cov : PoincareCovarianceData net O g) (A B : net.Algebra O) :
    cov.alpha (A * B) = cov.alpha A * cov.alpha B := by
  simp

example {d : Nat} (net : AlgebraNet d)
    {O : Set (SpaceTimePointD d)} (ρ : DHREndomorphism net O)
    (A : net.Algebra O) :
    ρ.endo (star A) = star (ρ.endo A) := by
  simpa using map_star ρ.endo A

set_option maxRecDepth 40000

example :
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.toWittenIndexData_betaIndependent ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.t3PreservedSupercharges_complete ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

set_option maxRecDepth 20000

example :
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3 ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

noncomputable example {G : Type u} [Group G] {gaugeRank : ℕ}
    (representative : Fin gaugeRank ->
      PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple G)
    (support : SupportId) (sector : Fin gaugeRank) :
    (PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli
      (G := G) representative support).classicalFlatConnection sector =
      PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv G
        (representative sector) :=
  PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection
    representative support sector

noncomputable example {G : Type u} [Group G] {gaugeRank : ℕ}
    (representative : Fin gaugeRank ->
      PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple G)
    (support : SupportId) (h_rank : 0 < gaugeRank)
    (sector : Fin gaugeRank) :
    (PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives
      representative support h_rank).classicalProjection_eq_tripleRepresentative sector =
      PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection
        representative support sector := by
  rfl

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorEquivGaugeLabels ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankLabeling ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankPositive ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionMatchesRankedStep ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSelectedIndexNonzeroFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionNonzeroWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedNonzeroWitnessFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryToPreservation ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToControl ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumFromNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankAnnihilated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateWitnessFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumIsVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexVacuumFromNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorTheoryMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example (framework : WittenIndexFramework) :
    framework.boundarySuperchargeToIndexSupercharge
        (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.indexData.system.algebra.selectedSupercharge :=
  (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    framework).selectedBoundarySuperchargeMapsToIndexSupercharge

example (framework : WittenIndexFramework) :
    framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
        framework.regulator.compactification.boundaryCondition.condition
        (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge :=
  (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    framework).selectedPreservedSuperchargeFixed

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
        framework.regulator.compactification.boundaryCondition.condition
        (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge :=
  boundary.selectedPreservedSuperchargeFixed

example (framework : WittenIndexFramework) :
    framework.regulator.theory = framework.theory :=
  (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    framework).regulatorTheoryMatches

example (framework : WittenIndexFramework) :
    framework.indexData.system =
      framework.regulator.effectiveQuantumMechanics :=
  (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    framework).indexSystemMatchesEffectiveQuantumMechanics

example (framework : WittenIndexFramework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.regulator.theory.algebraStateSpace :=
  (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    framework).effectiveStateSpaceMatches

example (framework : WittenIndexFramework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.theory.algebraStateSpace :=
  WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory framework

example (framework : WittenIndexFramework) :
    framework.indexData.system.stateSpace =
      framework.theory.algebraStateSpace :=
  (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    framework).indexSystemStateSpaceMatchesTargetTheory

example :
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSectorCount.card_pos ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUSYBoundaryConditionData.selectedPreservedSupercharge_fixed ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_regulatorToSYM ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySupportDependencies ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryAssumptionSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id =
      mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY :=
  rfl

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    T3RegulatorPreservesSupersymmetry framework :=
  boundary.toPreservation

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    boundary.assumptionSupport =
      mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY :=
  boundary.assumptionSupport_eq_assumption

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.regulator.regulatorBridge.bridgeSupport =
      PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id :=
  boundary.regulatorBridgeSupport_eq_regulatorToSYM

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.regulator.regulatorBridge.supportDependencies =
      [ PhysicsLogic.Papers.WittenConstraints.finiteVolumeRegulatorSupport.id,
        PhysicsLogic.Papers.WittenConstraints.boundaryConditionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id ] :=
  boundary.regulatorBridgeSupportDependencies_eq_paperSupports

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.regulator.theory = framework.theory :=
  boundary.regulatorTheoryMatches

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.indexData.system =
      framework.regulator.effectiveQuantumMechanics :=
  boundary.indexSystemMatchesEffectiveQuantumMechanics

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.regulator.theory.algebraStateSpace :=
  boundary.effectiveStateSpaceMatches

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.indexData.system.stateSpace =
      framework.theory.algebraStateSpace :=
  boundary.indexSystemStateSpaceMatchesTargetTheory

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        framework) :
    framework.boundarySuperchargeToIndexSupercharge
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.indexData.system.algebra.selectedSupercharge :=
  boundary.selectedBoundarySuperchargeMapsToIndexSupercharge

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id =
      mkSupportId AssumptionId.wittenT3SpectrumDiscrete :=
  rfl

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data) :
    RegulatedWittenIndexAnalyticControl data.framework :=
  boundary.toAnalyticControl

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data) :
    boundary.toAnalyticControl = data.analyticControl :=
  boundary.analyticControl_eq_data

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data) :
    data.framework.indexData.definitionSupport =
      PhysicsLogic.Papers.WittenConstraints.indexDefinitionSupport.id :=
  boundary.definitionSupport_eq_indexDefinition

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data) :
    data.framework.indexData.betaIndependenceSupport =
      PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport.id :=
  boundary.betaSupport_eq_betaIndependence

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data) :
    data.framework.indexData.positiveEnergyPairingSupport =
      PhysicsLogic.Papers.WittenConstraints.positiveEnergyPairingSupport.id :=
  boundary.pairingSupport_eq_positiveEnergyPairing

example (data : IndexObstructionData) :
    data.framework.indexData.definitionSupport =
      data.framework.support.definitionSupport :=
  data.analyticDefinitionSupportMatches

example (data : IndexObstructionData) :
    data.framework.indexData.betaIndependenceSupport =
      data.framework.support.deformationSupport :=
  data.analyticBetaIndependenceSupportMatches

example (data : IndexObstructionData) :
    data.framework.indexData.positiveEnergyPairingSupport =
      data.framework.support.pairingSupport :=
  data.analyticPositiveEnergyPairingSupportMatches

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data) :
    data.analyticControlSupport =
      mkSupportId AssumptionId.wittenT3SpectrumDiscrete :=
  boundary.analyticControlSupport_eq_assumption

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id =
      mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent :=
  rfl

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        data) :
    RegulatedToTargetVacuumTransfer data.framework :=
  boundary.toTargetVacuumTransfer

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) =
      data.framework.theory.vacuumCriterion.vacuumState
        (boundary.toTargetVacuumTransfer.targetVacuumLabel witness) :=
  boundary.targetVacuumStateMatchesRegulated witness

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumStateWitness
      (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  boundary.targetVacuumStateWitnessFromRegulated witness

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.isVacuum
      (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  boundary.targetVacuumIsVacuumFromRegulated witness

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        data) :
    data.continuumBridge.targetVacuumTransfer.supportDependencies =
      [PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id] :=
  boundary.transferSupportDependencies_eq_obstructionContinuum

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        data) :
    data.continuumBridgeSupport =
      mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent :=
  boundary.continuumBridgeSupport_eq_assumption

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary
        data) :
    data.supportDependencies =
      [ PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id,
        PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id ] :=
  boundary.supportDependencies_eq_paperSupports

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorTheoryMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.boundaryActionOnSupercharge
        PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.condition
        (PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.preservedSuperchargeLabel
          PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.selectedPreservedSupercharge) =
      PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.preservedSuperchargeLabel
        PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.selectedPreservedSupercharge :=
  PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.selectedPreservedSupercharge_fixed

example (supercharge :
    PhysicsLogic.Papers.WittenConstraints.WittenPreservedSupercharge) :
    PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.boundaryActionOnSupercharge
        PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.condition
        supercharge =
      supercharge :=
  PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed
    supercharge

example :
    PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep.boundaryCondition =
      PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition :=
  rfl

example (cycle : Fin 3) :
    (PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.condition).spinStructure.spinHolonomy
        cycle = 0 :=
  PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep.spinHolonomyPeriodic
    cycle

example (cycle : Fin 3) :
    (PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition.condition).gaugeTwist.gaugeHolonomy
        cycle = 0 :=
  PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep.gaugeHolonomyTrivial
    cycle

example (supercharge :
    PhysicsLogic.Papers.WittenConstraints.WittenPreservedSupercharge) :
    supercharge ∈
      PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep.preservedSupercharges.labels :=
  PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep.preservedSuperchargesComplete
    supercharge

example :
    `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation.nonzeroWitnessAt ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example {framework : WittenIndexFramework}
    (control : RegulatedWittenIndexAnalyticControl framework)
    (witness : NonzeroWittenIndexWitness framework.indexData)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 :=
  control.nonzero_at_positive witness beta h_beta

example {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework) :
    RegulatedWittenIndexAnalyticControl framework :=
  data.toAnalyticControl

example (framework : WittenIndexFramework) :
    WittenIndexAnalyticSupportBoundary framework :=
  framework.analyticSupportBoundary

example {framework : WittenIndexFramework}
    (h_beta : WittenIndexBetaIndependent framework.indexData) :
    RegulatedWittenIndexAnalyticData framework :=
  framework.regulatedAnalyticData h_beta

example {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework) :
    data.supportBoundary = framework.analyticSupportBoundary :=
  data.supportBoundary_eq_framework

example (data : IndexObstructionData) :
    RegulatedWittenIndexAnalyticData data.framework :=
  data.analyticData

example (data : IndexObstructionData) :
    WittenIndexAnalyticSupportBoundary data.framework :=
  data.analyticSupportBoundary

example (data : IndexObstructionData) :
    data.analyticSupportBoundary =
      data.framework.analyticSupportBoundary :=
  data.analyticSupportBoundary_eq_framework

example (data : IndexObstructionData) :
    RegulatedWittenIndexAnalyticControl data.framework :=
  data.analyticControl

example (data : IndexObstructionData) :
    data.framework.indexData.traceSupport =
      data.framework.support.spectralSupport :=
  data.analyticTraceSupportMatches

example {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.traceValue
        (framework.indexData.traceExpressionAt beta) =
      framework.indexData.indexValue beta :=
  data.traceFormula beta h_beta

example {data : IndexObstructionData}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        data)
    (beta : data.framework.indexData.Beta)
    (h_beta : 0 < data.framework.indexData.betaValue beta) :
    data.framework.indexData.traceValue
        (data.framework.indexData.traceExpressionAt beta) =
      data.framework.indexData.indexValue beta :=
  boundary.traceFormula beta h_beta

example {framework : WittenIndexFramework}
    (control : RegulatedWittenIndexAnalyticControl framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.traceValue
        (framework.indexData.traceExpressionAt beta) =
      framework.indexData.indexValue beta :=
  control.traceFormula beta h_beta

example {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta)
    (h_trace :
      framework.indexData.traceValue
          (framework.indexData.traceExpressionAt beta) ≠ 0) :
    NonzeroWittenIndexWitness framework.indexData :=
  data.nonzeroWitnessFromTraceValue beta h_beta h_trace

example {framework : WittenIndexFramework}
    (control : RegulatedWittenIndexAnalyticControl framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta)
    (h_trace :
      framework.indexData.traceValue
          (framework.indexData.traceExpressionAt beta) ≠ 0) :
    NonzeroWittenIndexWitness framework.indexData :=
  control.nonzeroWitnessFromTraceValue beta h_beta h_trace

example {framework : WittenIndexFramework}
    (boundary : WittenIndexAnalyticSupportBoundary framework) :
    framework.indexData.definitionSupport = framework.support.definitionSupport :=
  boundary.definitionSupportMatches

example {framework : WittenIndexFramework}
    (boundary : WittenIndexAnalyticSupportBoundary framework) :
    framework.indexData.traceSupport = framework.support.spectralSupport :=
  boundary.traceSupportMatches

example {framework : WittenIndexFramework}
    (boundary : WittenIndexAnalyticSupportBoundary framework) :
    framework.indexData.betaIndependenceSupport = framework.support.deformationSupport :=
  boundary.betaIndependenceSupportMatches

example {framework : WittenIndexFramework}
    (boundary : WittenIndexAnalyticSupportBoundary framework) :
    framework.indexData.positiveEnergyPairingSupport = framework.support.pairingSupport :=
  boundary.positiveEnergyPairingSupportMatches

example {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework)
    (witness : NonzeroWittenIndexWitness framework.indexData)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 :=
  data.nonzero_at_positive witness beta h_beta

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumLabelFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateWitnessFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumIsVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      witness.state :=
  witness.isRegulatedVacuum

example {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      witness.state :=
  witness.zeroEnergy

example (data : IndexObstructionData)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    RegulatedSupersymmetricVacuumWitness data.framework :=
  data.regulatedVacuumFromNonzeroIndex witness

example (data : IndexObstructionData)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      (data.regulatedVacuumFromNonzeroIndex witness).state :=
  data.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum witness

example (data : IndexObstructionData)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      (data.regulatedVacuumFromNonzeroIndex witness).state :=
  data.regulatedVacuumFromNonzeroIndex_zeroEnergy witness

example (data : IndexObstructionData)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      (data.regulatedVacuumFromNonzeroIndex witness).state :=
  data.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges witness

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example (data : IndexObstructionData)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    HasSupersymmetricVacuum data.framework.theory :=
  IndexObstructionData.vacuumFromNonzeroIndex data witness

example (data : IndexObstructionData)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    ¬ SupersymmetrySpontaneouslyBroken data.framework.theory :=
  (IndexObstructionData.obstructsSUSYBreaking data).obstruction witness

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example {G : Type*} [Group G] {n gaugeRank : ℕ}
    (classicalBase : PhysicsLogic.QFT.GaugeTheory.FlatModuli G n)
    (support : SupportId) (h_rank : 0 < gaugeRank) :
    PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel
      (PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt
        (G := G) (n := n) classicalBase gaugeRank support)
      gaugeRank :=
  PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt
    classicalBase support h_rank

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel
        reduction.t3Reduction.quantizedSector reduction.gaugeRank :=
  PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness
    reduction.sectorCountCertificate

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      reduction.sectorCountCertificate.sectorModel.support =
        reduction.sectorCountCertificate.support :=
  PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support
    reduction.sectorCountCertificate

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      reduction.sectorCountCertificate.sectorModel.toCount =
        reduction.t3Reduction.indexComputation.sectorCount :=
  PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount
    reduction.sectorCountCertificate

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      reduction.t3Reduction.indexComputation.sectorCount.support =
        reduction.sectorCountCertificate.support :=
  PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support
    reduction.sectorCountCertificate

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling
        reduction.t3Reduction.quantizedSector reduction.gaugeRank :=
  PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
    reduction.sectorCountCertificate

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      reduction.t3Reduction.quantizedSector.Sector ≃ Fin reduction.gaugeRank :=
  PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness
    reduction.sectorCountCertificate

example :
    PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
  rfl

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework :=
  boundary.toIndexReduction

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    boundary.sectorCountCertificate.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
  boundary.certificateSupport_eq_assumption

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
  boundary.sectorModelSupport_eq_assumption

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel = boundary.sectorModel :=
  boundary.certificateModel_eq_boundaryModel

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
  boundary.certificateModelSupport_eq_assumption

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
      boundary.sectorCountCertificate =
      boundary.sectorModel.labeling :=
  boundary.certificateLabeling_eq_model

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel.toCount =
      boundary.t3Reduction.indexComputation.sectorCount :=
  boundary.certificateModelCount_eq_indexComputationCount

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorModel.toCount =
      boundary.t3Reduction.indexComputation.sectorCount :=
  boundary.sectorModelCount_eq_indexComputationCount

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3Reduction.indexComputation.sectorCount.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
  boundary.indexComputationSectorCountSupport_eq_assumption

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.sectorCountCertificate.sectorModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank :=
  boundary.certificateModel_card_eq_gaugeRank

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        boundary.sectorCountCertificate.sectorModel.classicalBase :=
  boundary.certificateModel_classicalProjection_eq_base

example {framework : WittenIndexFramework}
    (boundary : PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        boundary.sectorModel.classicalBase :=
  boundary.sectorModel_classicalProjection_eq_base

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      reduction.t3Reduction.indexComputation.sectorCount.count =
        reduction.gaugeRank :=
  reduction.sectorCount_eq_gaugeRank

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    : reduction.t3Reduction.rank = reduction.gaugeRank :=
  reduction.sectorRank_eq_gaugeRank

example {framework : WittenIndexFramework}
    (reduction :
      PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 :=
  reduction.index_ne_zero_at beta h_beta

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    0 < step.sectorReduction.gaugeRank :=
  step.sectorReduction.gaugeRank_positive

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.sectorReduction.t3Reduction = step.rankedStep.sectorReduction :=
  step.sectorReduction_matches_rankedStep

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta =
      (step.sectorReduction.gaugeRank : Int) :=
  PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank
    step

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta ≠ 0 :=
  step.rankedStep.sectorReduction.index_ne_zero_at
    step.rankedStep.beta step.rankedStep.betaPositive

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta ≠ 0 :=
  step.selectedIndex_ne_zero

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData :=
  step.nonzeroIndex

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData :=
  step.nonzeroIndexFromGaugeRank

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep)
    (beta : step.rankedStep.data.framework.indexData.Beta)
    (h_beta : 0 < step.rankedStep.data.framework.indexData.betaValue beta) :
    step.rankedStep.data.framework.indexData.indexValue beta ≠ 0 :=
  step.indexNonzeroAtPositive beta h_beta

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep)
    (beta : step.rankedStep.data.framework.indexData.Beta)
    (h_beta : 0 < step.rankedStep.data.framework.indexData.betaValue beta) :
    step.rankedStep.data.framework.indexData.indexValue beta ≠ 0 :=
  step.indexNonzeroAtPositiveFromGaugeRank beta h_beta

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    RegulatedSupersymmetricVacuumWitness step.rankedStep.data.framework :=
  step.regulatedVacuumFromGaugeRank

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    RegulatedSupersymmetricVacuumWitness step.data.framework :=
  step.regulatedVacuumFromNonzero witness

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      (step.regulatedVacuumFromNonzero witness).state :=
  step.regulatedVacuumFromNonzero_isRegulatedVacuum witness

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      step.regulatedVacuum.state :=
  step.regulatedVacuum_isRegulatedVacuum

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      (step.regulatedVacuumFromNonzero witness).state :=
  step.regulatedVacuumFromNonzero_zeroEnergy witness

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n) :
    HasSupersymmetricVacuum step.data.framework.theory :=
  step.targetVacuumFromRegulated

example {framework : WittenIndexFramework}
    (transfer :
      PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.theory.vacuumCriterion.VacuumLabel :=
  transfer.targetVacuumLabel witness

example {framework : WittenIndexFramework}
    (transfer :
      PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    (transfer.effectiveStateSpaceMatchesTargetTheory ▸ witness.state) =
      framework.theory.vacuumCriterion.vacuumState
        (transfer.targetVacuumLabel witness) :=
  transfer.targetVacuumStateMatchesRegulated witness

example {framework : WittenIndexFramework}
    (transfer :
      PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.theory.vacuumCriterion.VacuumStateWitness
      (transfer.effectiveStateSpaceMatchesTargetTheory ▸ witness.state) :=
  transfer.targetVacuumStateWitness witness

example {framework : WittenIndexFramework}
    (transfer :
      PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.theory.vacuumCriterion.isVacuum
      (transfer.effectiveStateSpaceMatchesTargetTheory ▸ witness.state) :=
  transfer.targetVacuumIsVacuum witness

example {framework : WittenIndexFramework}
    (transfer :
      PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework) :
    transfer.effectiveStateSpaceMatchesTargetTheory =
      WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory framework :=
  rfl

example {framework : WittenIndexFramework}
    (transfer :
      PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    HasSupersymmetricVacuum framework.theory :=
  transfer.targetVacuumFromRegulated witness

example {framework : WittenIndexFramework}
    (bridge : PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge framework) :
    PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer framework :=
  bridge.targetVacuumTransfer

example (data : IndexObstructionData) :
    PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer data.framework :=
  data.targetVacuumTransfer

example (data : IndexObstructionData) :
    data.targetVacuumTransfer =
      data.continuumBridge.targetVacuumTransfer :=
  IndexObstructionData.targetVacuumTransfer_eq_continuumBridge data

example (data : IndexObstructionData) :
    data.targetVacuumTransfer.supportDependencies =
      [ data.targetVacuumTransfer.regulatedVacuumSupport,
        data.targetVacuumTransfer.continuumTransferSupport ] :=
  IndexObstructionData.targetVacuumTransferSupportDependencies_eq data

example (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumLabel :=
  data.targetVacuumLabelFromRegulated witness

example (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) =
      data.framework.theory.vacuumCriterion.vacuumState
        (data.targetVacuumLabelFromRegulated witness) :=
  data.targetVacuumStateMatchesRegulated witness

example (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumStateWitness
      (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  data.targetVacuumStateWitnessFromRegulated witness

example (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.isVacuum
      (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  data.targetVacuumIsVacuumFromRegulated witness

example (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    HasSupersymmetricVacuum data.framework.theory :=
  data.targetVacuumFromRegulated witness

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n)
    (witness : RegulatedSupersymmetricVacuumWitness step.data.framework) :
    step.targetVacuumFromRegulatedWitness witness =
      step.data.targetVacuumFromRegulated witness :=
  step.targetVacuumFromRegulatedWitness_eq_data witness

example {n : ℕ}
    (step : PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep n) :
    step.targetVacuumFromRegulated =
      step.data.targetVacuumFromRegulated step.regulatedVacuum :=
  step.targetVacuumFromRegulated_eq_data

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      step.regulatedVacuumFromGaugeRank.state :=
  step.regulatedVacuumFromGaugeRank_isRegulatedVacuum

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      step.regulatedVacuumFromGaugeRank.state :=
  step.regulatedVacuumFromGaugeRank_zeroEnergy

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      step.regulatedVacuumFromGaugeRank.state :=
  step.regulatedVacuumFromGaugeRank_annihilatedBySupercharges

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  step.targetVacuumFromRegulatedGaugeRank

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.targetVacuumFromRegulatedGaugeRank =
      step.rankedStep.data.targetVacuumFromRegulated
        step.regulatedVacuumFromGaugeRank :=
  step.targetVacuumFromRegulatedGaugeRank_eq_data

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.supersymmetricVacuumFromGaugeRank =
      step.targetVacuumFromRegulatedGaugeRank :=
  step.supersymmetricVacuumFromGaugeRank_eq_targetVacuum

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    step.supersymmetricVacuumFromGaugeRank =
      step.rankedStep.data.targetVacuumFromRegulated
        step.regulatedVacuumFromGaugeRank :=
  step.supersymmetricVacuumFromGaugeRank_eq_data

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum
    step

example :
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
    step

example (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep) :
    ¬ SupersymmetrySpontaneouslyBroken step.rankedStep.data.framework.theory :=
  step.notSpontaneouslyBrokenFromGaugeRank

example :
    Filter.Tendsto (fun cutoff : ℕ => cutoffSupertrace oscillatorBetaOne cutoff)
      Filter.atTop (nhds (1 : ℝ)) :=
  cutoffSupertrace_tendsto_one oscillatorBetaOne

example (cutoff : ℕ) :
    ∃! state : CutoffOscillatorState cutoff, cutoffStateEnergy state = 0 :=
  cutoffZeroEnergy_unique cutoff

example (cutoff : ℕ) :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state) :=
  cutoffBlockSpectrum_nonzeroIndex_zeroEnergyState cutoff

example (cutoff : ℕ) :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state) :=
  cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState ⟨1, by norm_num⟩ cutoff

example :
    ∃ inst : Fintype su2QuantizedVacuumSectorT3.Sector,
      @Fintype.card su2QuantizedVacuumSectorT3.Sector inst = 2 :=
  su2QuantizedVacuumSectorT3_card_eq_two

noncomputable example :
    PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling
      su2QuantizedVacuumSectorT3 2 :=
  su2QuantizedVacuumSectorT3_gaugeRankLabeling

noncomputable example :
    PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep.sectorGaugeRankLabeling =
      su2QuantizedVacuumSectorT3_gaugeRankLabeling :=
  rfl

noncomputable example :
    letI : Fintype su2QuantizedVacuumSectorT3.Sector :=
      su2QuantizedVacuumSectorT3_gaugeRankLabeling.sectorFintype
    Fintype.card su2QuantizedVacuumSectorT3.Sector = 2 :=
  su2QuantizedVacuumSectorT3_gaugeRankLabeling.card_eq_gaugeRank

example :
    letI : Fintype su2QuantizedVacuumSectorT3.Sector :=
      su2QuantizedVacuumSectorT3_count.sectorFintype
    Fintype.card su2QuantizedVacuumSectorT3.Sector =
      su2QuantizedVacuumSectorT3_count.count :=
  su2QuantizedVacuumSectorT3_count.card_eq_count

example :
    Nonempty su2QuantizedVacuumSectorT3.Sector :=
  su2QuantizedVacuumSectorT3_count.sector_nonempty

example (sector : su2QuantizedVacuumSectorT3.Sector) :
    su2QuantizedVacuumSectorT3.classicalFlatConnection sector =
      trivialSU2FlatConnectionT3 :=
  su2QuantizedVacuumSectorT3_classical_projection_constant sector

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockTraceLimitToIndexOne := by
  simp [PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one := by
  simp [PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  simp [PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling := by
  simp [PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at := by
  simp [PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption := by
  simp [PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model := by
  simp [PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel := by
  simp [PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking ∈
      PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.associatedMisconceptions := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.assumption AssumptionId.wittenT3RegulatorPreservesSUSY := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.assumption AssumptionId.wittenT3SpectrumDiscrete := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.assumption
          AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption := by
  simp [PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.status =
      ReaderReconstructionStatus.fails :=
  rfl

example :
    `PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.requiredLedgers := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.requiredLedgers := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGaps := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGaps := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGaps := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentChain =
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger =
      PhysicsLogic.Papers.WittenConstraints.argumentLedger :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.mainConclusionTheorem =
      some
        `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation :=
  rfl

example :
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ∈
      PhysicsLogic.Papers.WittenConstraints.argumentChainRecords := by
  simp [PhysicsLogic.Papers.WittenConstraints.argumentChainRecords]

example :
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    { item :=
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt
      kind := PaperContentBoundaryKind.suppliedParameter
      supports :=
        [ PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
          PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ]
      captures :=
        [ PaperGapCapture.assumption
            AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ] } ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
        boundary.item =
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple ∈ boundary.dependsOn ∧
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple ∈ boundary.dependsOn ∧
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple ∈
          boundary.dependsOn ∧
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli ∈ boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id ∈
          boundary.supports ∧
        PaperGapCapture.sourceClaim
            PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id ∈
          boundary.captures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean ∧
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean ∧
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid ∈
          boundary.dependsOn ∧
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean ∧
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3 ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean ∧
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean ∧
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection ∈
          boundary.dependsOn ∧
        PaperGapCapture.sourceClaim
            PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id ∈
          boundary.captures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        PaperGapCapture.assumption
            AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ∈
          boundary.captures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank ∈
          boundary.dependsOn ∧
        PaperGapCapture.sourceClaim
            PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ∈
          boundary.captures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary ∧
        boundary.kind = PaperContentBoundaryKind.physicsAssumption ∧
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
        `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary ∈
          boundary.dependsOn ∧
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep ∈
          boundary.dependsOn ∧
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example {framework : WittenIndexFramework}
    (boundary :
      PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
        framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.supportDependencies =
      [ PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ] :=
  boundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports

example
    (step : PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep)
    (sectorBoundary :
      PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
        step.rankedStep.data.framework)
    (regulatorBoundary :
      PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
        step.rankedStep.data.framework)
    (analyticBoundary :
      PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
        step.rankedStep.data)
    (continuumBoundary :
      PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
        step.rankedStep.data)
    (supportBoundary :
      PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary
        step.rankedStep.data) :
    ¬ SupersymmetrySpontaneouslyBroken
      step.rankedStep.data.framework.theory :=
  PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
    step sectorBoundary regulatorBoundary analyticBoundary continuumBoundary
    supportBoundary

example :
    PaperGapCapture.assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.sourceClaim
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.sourceClaim
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.theoremBoundary
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.theoremBoundary
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.assumption AssumptionId.wittenT3RegulatorPreservesSUSY ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.sourceClaim
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.assumption AssumptionId.wittenT3SpectrumDiscrete ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.sourceClaim
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.assumption
        AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PaperGapCapture.sourceClaim
        PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

def wittenFiniteCutoffTraceLedgerTestStep : PaperArgumentStep :=
  { step := `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    kind := PaperArgumentStepKind.setup
    produces :=
      [ `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum_eq_cutoff,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation,
        `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.indexDefinitionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.positiveEnergyPairingSupport.id ] }

example :
    wittenFiniteCutoffTraceLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenFiniteCutoffTraceLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenSU2GaugeRankLabelingLedgerTestStep : PaperArgumentStep :=
  { step := `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling
    kind := PaperArgumentStepKind.setup
    produces :=
      [ `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel,
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_support,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction ]
    supports := [PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id] }

example :
    wittenSU2GaugeRankLabelingLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenSU2GaugeRankLabelingLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenT3CommutingTripleLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
    kind := PaperArgumentStepKind.theorem
    dependsOn :=
      [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple ]
    produces :=
      [ `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ] }

example :
    wittenT3CommutingTripleLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenT3CommutingTripleLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenT3TripleQuotientLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple ]
    produces :=
      [ `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple.ofCommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff ] }

example :
    wittenT3TripleQuotientLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenT3TripleQuotientLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenT3RepresentativeModelLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling ]
    produces :=
      [ `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_support,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.toCount,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.rank_positive,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.count_support_eq_model,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ] }

example :
    wittenT3RepresentativeModelLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenT3RepresentativeModelLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

example :
    ∃ boundary ∈
        PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    ∃ boundary ∈
        PhysicsLogic.Papers.WittenConstraints.readerReconstruction.contentBoundaries,
      boundary.item =
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative ∧
        boundary.kind = PaperContentBoundaryKind.argumentShape ∧
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id ∈
          boundary.supports := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

def wittenSUNSectorCountSourceBoundaryLedgerTestStep : PaperArgumentStep :=
  { step := `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
    kind := PaperArgumentStepKind.hypothesis
    dependsOn :=
      [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
        `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt ]
    produces :=
      [ `PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport,
        `PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport,
        `PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
        `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalHolonomyCarrier_eq_commutingTuple,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalModuliCarrier_eq_flatModuli,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_classicalProjection_eq_base,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundary,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationModelMatches,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationSupportDependencies,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelMatchesBoundary,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction_rankSupport,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelAssumptionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundaryModel,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusHolonomyCarrier,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusModuliCarrier,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelMatchesBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCountMatchesComputation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCountMatchesComputation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryIndexComputationSectorCountSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateLabelingMatchesModel,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCardEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCardEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryClassicalProjectionBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateClassicalProjectionBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ] }

example :
    wittenSUNSectorCountSourceBoundaryLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenSUNSectorCountSourceBoundaryLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenSUNSectorCountLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
        `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundary,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank ]
    produces :=
      [ `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankLabeling,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModel,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCountMatchesComputation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexComputationSectorCountSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCardEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionClassicalProjectionBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorEquivGaugeLabels,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCountMatchesComputation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCountMatchesComputation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryIndexComputationSectorCountSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundaryModel,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCardEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCardEqGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryClassicalProjectionBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateClassicalProjectionBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ] }

example :
    wittenSUNSectorCountLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenSUNSectorCountLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenSUNSelectedIndexNonzeroLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero
    kind := PaperArgumentStepKind.theorem
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSelectedIndexNonzeroFromGaugeRank ]
    supports := [PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id] }

example :
    wittenSUNSelectedIndexNonzeroLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenSUNSelectedIndexNonzeroLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenSUNNonzeroWitnessLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank
    kind := PaperArgumentStepKind.theorem
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedNonzeroWitnessFromGaugeRank ]
    supports := [PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id] }

example :
    wittenSUNNonzeroWitnessLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenSUNNonzeroWitnessLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenFiniteGroundStateBridgeLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present,
        `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty,
        `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState,
        `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorPresent,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorNonempty,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteGroundStateBridge,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteTraceGroundStateBridge ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.positiveEnergyPairingSupport.id,
        PhysicsLogic.Papers.WittenConstraints.indexDefinitionSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState ] }

example :
    wittenFiniteGroundStateBridgeLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenFiniteGroundStateBridgeLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenT3AnalyticControlSourceBoundaryLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
    kind := PaperArgumentStepKind.hypothesis
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData ]
    produces :=
      [ `PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticData,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToAnalyticData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToControl,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticDataMatchesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticControlMatchesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesFramework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.indexDefinitionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id,
        PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport.id,
        PhysicsLogic.Papers.WittenConstraints.positiveEnergyPairingSupport.id ] }

example :
    wittenT3AnalyticControlSourceBoundaryLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenT3AnalyticControlSourceBoundaryLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenObstructionAnalyticDataLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceFormula,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundary,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundaryMatchesFramework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceFormula ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.indexDefinitionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport.id,
        PhysicsLogic.Papers.WittenConstraints.positiveEnergyPairingSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches ] }

example :
    wittenObstructionAnalyticDataLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenObstructionAnalyticDataLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenAnalyticControlLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.definitionSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.spectralSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.deformationSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.pairingSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlFromAnalyticData,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticSupportBoundaryFromFramework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataFromBetaIndependence,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataSupportBoundaryMatchesFramework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticControl,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.indexDefinitionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport.id,
        PhysicsLogic.Papers.WittenConstraints.positiveEnergyPairingSupport.id,
        PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id ] }

example :
    wittenAnalyticControlLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenAnalyticControlLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenT3RegulatorPreservationSourceBoundaryLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
    kind := PaperArgumentStepKind.hypothesis
    dependsOn :=
      [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.t3RegulatorPreservesSupersymmetry,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge,
        `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies,
        `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq ]
    produces :=
      [ `PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_toPreservation,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.bridgeSupport_eq_regulatorToSYM,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_boundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_regulatorToSYM,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.finiteVolumeSupport_eq_regulator,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.boundaryConditionSupport_eq_t3Boundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_supportDependencies_eq_paperSupports,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_assumptionSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportToPreservation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportDependencies,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryToPreservation,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBridgeSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorBridgeSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFiniteVolumeSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBoundaryConditionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySupportDependencies,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryAssumptionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorTheoryMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.finiteVolumeRegulatorSupport.id,
        PhysicsLogic.Papers.WittenConstraints.boundaryConditionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id ] }

example :
    wittenT3RegulatorPreservationSourceBoundaryLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenT3RegulatorPreservationSourceBoundaryLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenIndexSystemEffectiveLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ] }

example :
    wittenIndexSystemEffectiveLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenIndexSystemEffectiveLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenEffectiveStateSpaceLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ] }

example :
    wittenEffectiveStateSpaceLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenEffectiveStateSpaceLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenIndexObstructionSupportSourceBoundaryLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary
    kind := PaperArgumentStepKind.hypothesis
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.nonzeroIndexSupport_eq_source,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.obstructionSupport_eq_source,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.regulatorPreservesSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.analyticControlSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.continuumBridgeSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryNonzeroIndexSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryObstructionSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryRegulatorSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryAnalyticSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryContinuumSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundarySupportDependencies ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id,
        PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id ] }

example :
    wittenIndexObstructionSupportSourceBoundaryLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenIndexObstructionSupportSourceBoundaryLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenRegulatedVacuumFromGaugeRankLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumFromNonzero,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRank ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id ] }

example :
    wittenRegulatedVacuumFromGaugeRankLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenRegulatedVacuumFromGaugeRankLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenRegulatedVacuumCriterionLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum
    kind := PaperArgumentStepKind.theorem
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum ]
    supports := [ PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ] }

example :
    wittenRegulatedVacuumCriterionLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenRegulatedVacuumCriterionLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenContinuumVacuumBridgeSourceBoundaryLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
    kind := PaperArgumentStepKind.hypothesis
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory ]
    produces :=
      [ `PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toContinuumBridge,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridge_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumTransfer_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferRegulatedVacuumSupport_eq_obstruction,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToBridge,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryBridgeMatchesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferMatchesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundarySupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryVacuumFromNonzero,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.continuumTransferSupport_mem_supportDependencies,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id ] }

example :
    wittenContinuumVacuumBridgeSourceBoundaryLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenContinuumVacuumBridgeSourceBoundaryLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenTargetVacuumFromRegulatedGaugeRankLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq,
        `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumLabelFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateMatchesRegulated,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateWitnessFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumIsVacuumFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumFromRegulated,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id ] }

example :
    wittenTargetVacuumFromRegulatedGaugeRankLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenTargetVacuumFromRegulatedGaugeRankLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenSupersymmetricVacuumFromGaugeRankLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
    kind := PaperArgumentStepKind.theorem
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData ]
    supports := [PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id] }

example :
    wittenSupersymmetricVacuumFromGaugeRankLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenSupersymmetricVacuumFromGaugeRankLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenRegulatorBridgeLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge
    kind := PaperArgumentStepKind.bridge
    dependsOn :=
      [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.boundaryConditionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex ] }

example :
    wittenRegulatorBridgeLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenRegulatorBridgeLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenObstructionLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank
    kind := PaperArgumentStepKind.obstruction
    dependsOn :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ]
    produces :=
      [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstructionFromGaugeRank ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank ] }

example :
    wittenObstructionLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenObstructionLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

def wittenMainDerivationLedgerTestStep : PaperArgumentStep :=
  { step :=
      `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
    kind := PaperArgumentStepKind.theorem
    dependsOn :=
      [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex,
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
        `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ]
    produces :=
      [ `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ]
    supports :=
      [ PhysicsLogic.Papers.WittenConstraints.boundaryConditionSupport.id,
        PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport.id,
        PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport.id,
        PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport.id,
        PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport.id,
        PhysicsLogic.Papers.WittenConstraints.obstructionSupport.id ]
    closes :=
      [ PaperGapCapture.theoremBoundary
          `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ] }

example :
    wittenMainDerivationLedgerTestStep ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.argumentLedger := by
  simp [wittenMainDerivationLedgerTestStep,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.argumentLedger]

example :
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed ∈
      PhysicsLogic.Papers.WittenConstraints.readerReconstruction.theoremInventory := by
  simp [PhysicsLogic.Papers.WittenConstraints.readerReconstruction,
    PhysicsLogic.Papers.WittenConstraints.theoremNames]

example : CompactSpace PhysicsLogic.SpaceTime.T3 := inferInstance

example :
    PhysicsLogic.Papers.WittenConstraints.t3RegulatorGeometry.manifold =
      PhysicsLogic.SpaceTime.T3 :=
  PhysicsLogic.Papers.WittenConstraints.t3RegulatorGeometry.identifiesWithUnitTorus

example {G : Type} [Group G] :
    Nonempty (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.SimultaneousConjugation G 3
      (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3)
      (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3)) :=
  PhysicsLogic.QFT.GaugeTheory.CommutingTuple.simultaneouslyConjugate_refl G 3
    (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3)

example {G : Type} [Group G] :
    PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 G =
      PhysicsLogic.QFT.GaugeTheory.FlatModuli G 3 :=
  rfl

example {G : Type} [Group G]
    (tuple : PhysicsLogic.QFT.GaugeTheory.CommutingTuple G 3) :
    let triple :=
      (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple G)
        tuple
    triple.first = tuple.generator 0 ∧
      triple.second = tuple.generator 1 ∧
        triple.third = tuple.generator 2 :=
  PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
    tuple

example {G : Type} [Group G]
    (left right : PhysicsLogic.QFT.GaugeTheory.CommutingTriple G) :
    Nonempty
        (PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation
          G left right) ↔
      Nonempty
        (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.SimultaneousConjugation
          G 3 left.toTuple right.toTuple) :=
  PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff
    left right

noncomputable example {G : Type} [Group G] :
    PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple G ≃
      PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 G :=
  PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv G

example :
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example {G : Type} [CommGroup G] [Fintype G] (n : ℕ) :
    letI : Fintype (PhysicsLogic.QFT.GaugeTheory.FlatModuli G n) :=
      PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianFintype G n
    Fintype.card (PhysicsLogic.QFT.GaugeTheory.FlatModuli G n) =
      Fintype.card G ^ n :=
  PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian G n

example {G : Type} [CommGroup G] [Fintype G] :
    letI : Fintype (PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 G) :=
      PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianFintype G 3
    Fintype.card (PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 G) =
      Fintype.card G ^ 3 :=
  PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3 G

example {G : Type} [CommGroup G] (g0 g1 g2 : G) :
    PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv G
        (PhysicsLogic.QFT.GaugeTheory.FlatModuli.ofCommutingTuple
          (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.ofGenerators
            (fun i : Fin 3 =>
              if i = (0 : Fin 3) then g0
              else if i = (1 : Fin 3) then g1
              else g2))) =
      (g0, g1, g2) :=
  PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators
    g0 g1 g2

example :
    ∃ inst : Fintype su2QuantizedVacuumSectorT3.Sector,
      @Fintype.card su2QuantizedVacuumSectorT3.Sector inst = 2 :=
  su2QuantizedVacuumSectorT3_card_eq_two

example (sector : su2QuantizedVacuumSectorT3.Sector) :
    su2QuantizedVacuumSectorT3.classicalFlatConnection sector =
      trivialSU2FlatConnectionT3 :=
  su2QuantizedVacuumSectorT3_classical_projection_constant sector

example (E : ℝ) :
    AffineEMPotential.fieldStrength (constantElectricXPotential E)
      (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = E :=
  constantElectricX_fieldStrength_time_x E

example (E : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.fieldStrength
        (AffineEMPotential.gaugeTransform (constantElectricXPotential E) lambda)
        (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = E :=
  constantElectricX_fieldStrength_gaugeInvariant E lambda

example (E : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform (constantElectricXPotential E) lambda) =
      AffineEMPotential.maxwellLagrangianDensityQuantity.value
        (constantElectricXPotential E) :=
  constantElectricX_lagrangianQuantity_gaugeInvariant E lambda

example (B : ℝ) :
    AffineEMPotential.fieldStrength (constantMagneticZPotential B)
        (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 4) = B ∧
      AffineEMPotential.fieldStrength (constantMagneticZPotential B)
        (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = -B :=
  constantMagneticZ_fieldStrength_xy_yx B

example (B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform (constantMagneticZPotential B) lambda) =
      AffineEMPotential.maxwellLagrangianDensityQuantity.value
        (constantMagneticZPotential B) :=
  constantMagneticZ_lagrangianQuantity_gaugeInvariant B lambda

example (E B : ℝ) :
    AffineEMPotential.fieldStrength
        (constantElectricXMagneticZPotential E B)
        (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = E ∧
      AffineEMPotential.fieldStrength
        (constantElectricXMagneticZPotential E B)
        (⟨1, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 4) = -E ∧
      AffineEMPotential.fieldStrength
        (constantElectricXMagneticZPotential E B)
        (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 4) = B ∧
      AffineEMPotential.fieldStrength
        (constantElectricXMagneticZPotential E B)
        (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = -B :=
  constantElectricXMagneticZ_fieldStrength_components E B

example (E B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform
        (constantElectricXMagneticZPotential E B) lambda) =
      AffineEMPotential.maxwellLagrangianDensityQuantity.value
        (constantElectricXMagneticZPotential E B) :=
  constantElectricXMagneticZ_lagrangianQuantity_gaugeInvariant E B lambda

example (E B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.energyDensityQuantity.value
      (AffineEMPotential.gaugeTransform
        (constantElectricXMagneticZPotential E B) lambda) =
      AffineEMPotential.energyDensityQuantity.value
        (constantElectricXMagneticZPotential E B) :=
  constantElectricXMagneticZ_energyDensity_gaugeInvariant E B lambda

example (A : AffineEMPotential) (μ ν : Fin 4) :
    AffineEMPotential.stressEnergyTensor A μ ν =
      AffineEMPotential.stressEnergyTensor A ν μ :=
  AffineEMPotential.stressEnergyTensor_symm A μ ν

example (A : AffineEMPotential) :
    AffineEMPotential.stressEnergyTrace A = 0 :=
  AffineEMPotential.stressEnergyTrace_zero A

example (E B : ℝ) :
    AffineEMPotential.stressEnergyTensor
        (constantElectricXMagneticZPotential E B)
        (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 4) = -(E * B) ∧
      AffineEMPotential.stressEnergyTensor
        (constantElectricXMagneticZPotential E B)
        (⟨2, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 4) = -(E * B) :=
  constantElectricXMagneticZ_stressEnergy_time_y E B

example (E : ℝ) :
    AffineEMPotential.sourceFreeMaxwell (constantElectricXPotential E) :=
  AffineEMPotential.sourceFreeMaxwell_of_affine _

example (E : ℝ) :
    PhysicsLogic.Philosophy.FrameworkRealization
      (affineMaxwellFrameworkView E) AffineEMPotential :=
  constantElectricXFrameworkRealization E

example (E : ℝ) :
    (affineMaxwellFrameworkView E).id =
      PhysicsLogic.Philosophy.mkCanonicalFrameworkId
        PhysicsLogic.Philosophy.CanonicalFrameworkId.classicalU1MaxwellAffine :=
  rfl

example (E : ℝ) :
    (affineMaxwellFrameworkView E).validity (constantElectricXTheory E) :=
  PhysicsLogic.Philosophy.FrameworkRealization.selected_validity
    (constantElectricXFrameworkRealization E)

example :
    AffineScalarField.toScalarField timeLinearScalar (fun _ => 0) = 1 := by
  simp [AffineScalarField.toScalarField, timeLinearScalar]

example :
    AffineScalarField.coordinateDerivative timeLinearScalar 0 = 2 := by
  simp [AffineScalarField.coordinateDerivative, timeLinearScalar]

example (i : Fin 3) :
    AffineScalarField.coordinateDerivative timeLinearScalar i.succ = 0 := by
  simp [AffineScalarField.coordinateDerivative, timeLinearScalar, Fin.succ_ne_zero]

example (x : PhysicsLogic.SpaceTime.SpaceTimePoint) :
    AffineScalarField.typedKleinGordonResidual
      timeLinearScalar (0 : TypedMassScale) x = 0 :=
  timeLinearScalar_masslessKleinGordonResidual x

example (k t x : ℝ) :
    HasDerivAt (fun τ : ℝ => leftMovingWave k τ x)
      (-k * Real.cos (k * (x - t))) t :=
  leftMovingWave_time_hasDerivAt k t x

example (k t x : ℝ) :
    HasDerivAt (fun y : ℝ => leftMovingWave k t y)
      (k * Real.cos (k * (x - t))) x :=
  leftMovingWave_space_hasDerivAt k t x

example (k t x : ℝ) :
    masslessWaveResidual
      (-(k ^ 2) * Real.sin (k * (x - t)))
      (-(k ^ 2) * Real.sin (k * (x - t))) = 0 :=
  (leftMovingWave_solves_massless_wave_equation k t x).2.2

example (d : ℕ) [NeZero d] (O : Set (SpaceTimePointD d)) :
    StateOnAlgebra (complexScalarAlgebraNet d) O :=
  complexScalarState d O

example (d : ℕ) [NeZero d] :
    (fun _ : Fin d => 0) ∈
      (zeroMomentumSpectrum d).spectrum :=
  (zeroMomentumSpectrum d).vacuum_in_spectrum

example (d : ℕ) [NeZero d]
    {O₁ O₂ O : Set (SpaceTimePointD d)}
    (A : (complexScalarAlgebraNet d).Algebra O₁)
    (B : (complexScalarAlgebraNet d).Algebra O₂)
    (h₁ : O₁ ⊆ O) (h₂ : O₂ ⊆ O) :
    (complexScalarAlgebraNet d).inclusion h₁ A *
        (complexScalarAlgebraNet d).inclusion h₂ B =
      (complexScalarAlgebraNet d).inclusion h₂ B *
        (complexScalarAlgebraNet d).inclusion h₁ A :=
  complexScalarNet_locality d A B h₁ h₂

example (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ masslessFreeBosonLogFluctuation r > M :=
  masslessFreeBosonLogFluctuation_unbounded M

example (ψ χ : ℂ) :
    PhysicsLogic.QFT.GaugeTheory.trivialVectorLikeFermionPair.conjugatePairing ψ χ =
      ψ * χ :=
  rfl

example : WittenIndexDefined pairedSpectrumWittenIndexData :=
  { traceFormula := pairedSpectrumWittenIndexData.traceFormula }

example :
    ∃ state, trivialVacuumCriterion.isVacuum state :=
  trivialVacuumCriterion.exists_vacuum_of_label PUnit.unit

example :
    ∃ state, pairedSpectrumVacuumCriterion.isVacuum state :=
  pairedSpectrumVacuumCriterion.exists_vacuum_of_label PUnit.unit

example :
    `PhysicsLogic.QFT.Supersymmetry.SupersymmetricVacuumCriterion.exists_vacuum_of_label ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example :
    `PhysicsLogic.QFT.Supersymmetry.FourDimensionalN1SYMData.hasSupersymmetricVacuum_of_label ∈
      PhysicsLogic.Papers.WittenConstraints.theoremNames := by
  simp [PhysicsLogic.Papers.WittenConstraints.theoremNames]

example : PhysicsLogic.Papers.WittenConstraints.notesAudit.length = 4 :=
  rfl

example (entry : ClosedNotesAuditRecord)
    (_h : entry ∈ PhysicsLogic.Papers.WittenConstraints.notesAudit) :
    ¬ entry.record.classification.RequiresTypedReplacement ∨
      entry.record.typedReplacement ≠ none :=
  entry.semanticallyClosed

example :
    `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor ∈
      PhysicsLogic.Paper.WeinbergWitten.theoremNames := by
  simp [PhysicsLogic.Paper.WeinbergWitten.theoremNames]

example :
    `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ∈
      PhysicsLogic.Paper.WeinbergWitten.theoremNames := by
  simp [PhysicsLogic.Paper.WeinbergWitten.theoremNames]

example :
    `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor_from_energy_forward_limit_bridge ∈
      PhysicsLogic.Paper.WeinbergWitten.theoremNames := by
  simp [PhysicsLogic.Paper.WeinbergWitten.theoremNames]

example :
    `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client ∈
      PhysicsLogic.Paper.WeinbergWitten.theoremNames := by
  simp [PhysicsLogic.Paper.WeinbergWitten.theoremNames]

example :
    `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client ∈
      PhysicsLogic.Paper.WeinbergWitten.theoremNames := by
  simp [PhysicsLogic.Paper.WeinbergWitten.theoremNames]

example :
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.libraryTheorem =
      `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_component_forward_limit_client := by
  rfl

example :
    PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger.libraryTheorem =
      `PhysicsLogic.Paper.WeinbergWitten.no_current_charge_for_spin_gt_half_from_component_forward_limit_client := by
  rfl

example :
    ∃ gap ∈ PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.sourceClaim
          PhysicsLogic.Paper.WeinbergWitten.stressForwardLimitSupport.id := by
  simp [PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.theoremBoundary
          `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode := by
  simp [PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    `PhysicsLogic.PaperLogic.Catalog.Misconceptions.weinberg_witten_stress_tensor_hypothesis_optional ∈
      PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.associatedMisconceptions := by
  simp [PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor := by
  simp [PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    ∃ gap ∈ PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger.paperGaps,
      gap.capturedAs =
        PaperGapCapture.assumption AssumptionId.wwCurrentBranchHelicityBound := by
  simp [PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger]

example :
    ∃ sibling ∈ PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger.siblings,
      sibling.theoremName =
        `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge := by
  simp [PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger]

example :
    `PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.requiredLedgers := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.status =
      ReaderReconstructionStatus.partiallyReconstructible :=
  rfl

example :
    `PhysicsLogic.Paper.WeinbergWitten.stress_branch_helicity_bound ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.theoremInventory := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.mainConclusionTheorem =
      some `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients :=
  rfl

example :
    `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivation ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromExactClients ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.Paper.WeinbergWitten.weinbergWittenMainDerivationFromComponentClients ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.derivationTheorems := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentChain := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentChain := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentChain := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentChain := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentChain := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ step ∈ PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentLedger,
      step.step =
          `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient ∧
        `PhysicsLogic.QFT.Smatrix.vectorModeValue_energyCurrent_eq_component ∈ step.dependsOn ∧
        `PhysicsLogic.QFT.Smatrix.forwardVectorModeValue_energyCurrent_eq_component ∈ step.dependsOn ∧
        PhysicsLogic.Paper.WeinbergWitten.currentForwardLimitSupport.id ∈ step.supports ∧
        PaperGapCapture.theoremBoundary
            `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient ∈
          step.closes := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ step ∈ PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentLedger,
      step.step =
          `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient ∧
        `PhysicsLogic.QFT.Smatrix.tensorModeValue_energyEnergy_eq_component ∈ step.dependsOn ∧
        `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_eq_component ∈ step.dependsOn ∧
        PhysicsLogic.Paper.WeinbergWitten.stressForwardLimitSupport.id ∈ step.supports ∧
        PaperGapCapture.theoremBoundary
            `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient ∈
          step.closes := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ step ∈ PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.argumentLedger,
      step.step =
          `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ∧
        `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero ∈ step.dependsOn ∧
        PhysicsLogic.Paper.WeinbergWitten.stressForwardLimitSupport.id ∈ step.supports ∧
        PaperGapCapture.theoremBoundary
            `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ∈
          step.closes := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item = `PhysicsLogic.QFT.Smatrix.CurrentRotationNoGoBridge ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        PaperGapCapture.assumption AssumptionId.wwCurrentBranchHelicityBound ∈
          boundary.captures := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item = `PhysicsLogic.QFT.Smatrix.EnergyCurrentComponentForwardLimitClient ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        PaperGapCapture.sourceClaim
            PhysicsLogic.Paper.WeinbergWitten.currentForwardLimitSupport.id ∈
          boundary.captures := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item = `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        PaperGapCapture.sourceClaim
            PhysicsLogic.Paper.WeinbergWitten.stressForwardLimitSupport.id ∈
          boundary.captures := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item = `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient ∧
        boundary.kind = PaperContentBoundaryKind.sourceBoundary ∧
        PaperGapCapture.sourceClaim
            PhysicsLogic.Paper.WeinbergWitten.stressForwardLimitSupport.id ∈
          boundary.captures := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item =
          `PhysicsLogic.QFT.Smatrix.tensorModeValue_energyEnergy_eq_component ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item =
          `PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    ∃ boundary ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.contentBoundaries,
      boundary.item =
          `PhysicsLogic.Paper.WeinbergWitten.no_local_stress_tensor_for_spin_gt_one_from_energy_forward_limit_bridge ∧
        boundary.kind = PaperContentBoundaryKind.derivedInLean ∧
        `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode ∈
          boundary.dependsOn := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.blockingGaps := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    `PhysicsLogic.QFT.Smatrix.EnergyStressComponentForwardLimitClient ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.blockingGaps := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    PaperGapCapture.theoremBoundary
        `PhysicsLogic.QFT.Smatrix.EnergyStressForwardLimitBridge ∈
      PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.blockingGapCaptures := by
  simp [PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example (p : PhysicsLogic.QFT.Smatrix.OnShellMomentum (0 : InvariantMass)) :
    PhysicsLogic.QFT.Smatrix.forwardStressTensorEntry p 0 0 ≠ 0 :=
  PhysicsLogic.QFT.Smatrix.forwardStressTensorEntry_energy_energy_nonzero p

example (charge : ℝ)
    (p : PhysicsLogic.QFT.Smatrix.OnShellMomentum (0 : InvariantMass))
    (h_charge : charge ≠ 0) :
    PhysicsLogic.QFT.Smatrix.forwardCurrentEntry charge p 0 ≠ 0 :=
  PhysicsLogic.QFT.Smatrix.forwardCurrentEntry_energy_nonzero charge p h_charge

example (p : PhysicsLogic.QFT.Smatrix.OnShellMomentum (0 : InvariantMass)) :
    PhysicsLogic.QFT.Smatrix.forwardTensorModeValue
        PhysicsLogic.QFT.Smatrix.energyEnergyTensorModeCoeff p ≠ 0 :=
  PhysicsLogic.QFT.Smatrix.forwardTensorModeValue_energyEnergy_nonzero p

example : (PhysicsLogic.Examples.WightmanZero.zeroSchwartzFunction 4).profile = 0 :=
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

example :
    twoModeSUSYAlgebra.selectedSupercharge = zeroOddSupercharge :=
  by simp [twoModeSUSYAlgebra]

example :
    twoModeSUSYAlgebra.supercharges ≠ [] :=
  twoModeSUSYAlgebra.superchargesNonempty

example : twoModeSUSYAlgebra.supercharges.length = 1 :=
  rfl

example
    (block :
      PhysicsLogic.QFT.Supersymmetry.NonzeroEnergySUSYPairingBlock) :
    Function.Bijective block.superchargeMap :=
  block.supercharge_bijective

example
    (block :
      PhysicsLogic.QFT.Supersymmetry.NonzeroEnergySUSYPairingBlock) :
    letI : Fintype block.BosonicEigenspace := block.bosonicFintype
    letI : Fintype block.FermionicEigenspace := block.fermionicFintype
    Fintype.card block.BosonicEigenspace =
      Fintype.card block.FermionicEigenspace :=
  block.bosonic_card_eq_fermionic

example :
    pairedPositiveEnergyBlock.energy = 2 :=
  rfl

example :
    pairedSpectrumSUSYAlgebra.selectedSupercharge = pairedOddSupercharge :=
  by simp [pairedSpectrumSUSYAlgebra]

example (mode : PositiveBosonicMode) :
    pairedOddSupercharge.action (positiveBosonicModeState mode) =
      positiveFermionicModeState
        (pairedPositiveEnergyBlock.superchargeMap mode) :=
  pairedPositiveEnergyBlock_supercharge_matches_model mode

example (mode : PositiveBosonicMode) :
    pairedSpectrumSUSYAlgebra.hamiltonian (positiveBosonicModeState mode) =
      (2 : ℂ) • positiveBosonicModeState mode :=
  pairedPositiveBosonicMode_energy_two mode

example :
    letI : Fintype pairedPositiveEnergyBlock.BosonicEigenspace :=
      pairedPositiveEnergyBlock.bosonicFintype
    letI : Fintype pairedPositiveEnergyBlock.FermionicEigenspace :=
      pairedPositiveEnergyBlock.fermionicFintype
    Fintype.card pairedPositiveEnergyBlock.BosonicEigenspace =
      Fintype.card pairedPositiveEnergyBlock.FermionicEigenspace :=
  pairedPositiveEnergyBlock_multiplicities_equal

example (level : PositiveBosonicMode) :
    pairedSpectrumFinitePairedSpectrum.bosonicMultiplicity (some level) =
      pairedSpectrumFinitePairedSpectrum.fermionicMultiplicity (some level) :=
  pairedSpectrumFinitePairing_derived_from_block level

example (beta : ValidationBeta) :
    pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta =
      (pairedSpectrumFinitePairedSpectrum.zeroModeIndex : ℝ) :=
  pairedSpectrumFiniteBlockPairedSpectrum.gradedTraceReal_eq_zeroModeIndex_from_blocks beta

example : ∃ state, twoModeFockGrading.bosonicSector state :=
  let ⟨state, hstate⟩ := twoModeFockGrading.bosonicSector_substantive
  ⟨state, ⟨hstate⟩⟩

example : ∃ state, twoModeFockGrading.fermionicSector state :=
  let ⟨state, hstate⟩ := twoModeFockGrading.fermionicSector_substantive
  ⟨state, ⟨hstate⟩⟩

example (state : twoModeFockGrading.State) :
    twoModeFockGrading.bosonicSector state ↔
      twoModeFockGrading.parityOperator state = state :=
  ⟨fun hstate => hstate.parity_eq_self, fun hstate => ⟨hstate⟩⟩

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
  { traceFormula := pairedSpectrumWittenIndexData.traceFormula }

example :
    WittenIndexBetaIndependent pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_betaIndependent

example :
    Nonempty (NonzeroWittenIndexWitness pairedSpectrumWittenIndexData) :=
  ⟨pairedSpectrumWittenIndex_nonzero⟩

example :
    Nonempty (NonzeroWittenIndexWitness pairedSpectrumWittenIndexData) :=
  ⟨pairedSpectrumWittenIndex_nonzero_from_traceValue⟩

example (beta : ValidationBeta) (h_beta : beta.value > 0) :
    pairedSpectrumWittenIndexData.indexValue beta ≠ 0 :=
  pairedSpectrumWittenIndex_nonzero_at_positive beta h_beta

example (beta : ValidationBeta) :
    pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta =
      (pairedSpectrumFinitePairedSpectrum.zeroModeIndex : ℝ) :=
  pairedSpectrumFinitePairedSpectrum_trace_eq_index beta

example (beta : ValidationBeta) :
    ∃ index : Int,
      pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta = (index : ℝ) :=
  pairedSpectrumFiniteBlockPairedSpectrum.gradedTraceReal_integerValued_from_blocks beta

example (beta₁ beta₂ : ValidationBeta) :
    pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta₁ =
      pairedSpectrumFinitePairedSpectrum.gradedTraceReal beta₂ :=
  pairedSpectrumFinitePairedSpectrum_betaIndependent beta₁ beta₂

example (beta : ValidationBeta) :
    (pairedSpectrumDerivedWittenIndexData.traceExpressionAt beta).realTrace =
      ((pairedSpectrumDerivedWittenIndexData.traceValue
        (pairedSpectrumDerivedWittenIndexData.traceExpressionAt beta)) : ℝ) :=
  pairedSpectrumDerivedWittenTrace_real_eq_index beta

example :
    WittenIndexDefined pairedSpectrumDerivedWittenIndexData :=
  { traceFormula := pairedSpectrumDerivedWittenIndexData.traceFormula }

example :
    WittenIndexBetaIndependent pairedSpectrumDerivedWittenIndexData :=
  { betaIndependent := by
      intro beta₁ beta₂ _h₁ _h₂
      rfl }

example :
    Nonempty (NonzeroWittenIndexWitness pairedSpectrumDerivedWittenIndexData) :=
  ⟨pairedSpectrumDerivedWittenIndex_nonzero⟩

example :
    0 < pairedSpectrumFiniteBlockPairedSpectrum.bosonicZeroModes ∨
      0 < pairedSpectrumFiniteBlockPairedSpectrum.fermionicZeroModes := by
  apply FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present
  change pairedSpectrumFinitePairedSpectrum.zeroModeIndex ≠ 0
  rw [pairedSpectrumFinitePairedSpectrum_zeroModeIndex_eq_one]
  norm_num

example :
    Nonempty pairedSpectrumFiniteBlockPairedSpectrum.BosonicZeroMode ∨
      Nonempty pairedSpectrumFiniteBlockPairedSpectrum.FermionicZeroMode := by
  apply FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty
  change pairedSpectrumFinitePairedSpectrum.zeroModeIndex ≠ 0
  rw [pairedSpectrumFinitePairedSpectrum_zeroModeIndex_eq_one]
  norm_num

example {Beta : Type*}
    (spectrum : FiniteBlockGroundStateSpectrum Beta)
    (h_nonzero :
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0) :
    ∃ state : spectrum.State,
      spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state :=
  spectrum.zeroModeIndex_nonzero_implies_zeroEnergyState h_nonzero

example {Beta : Type*}
    (spectrum : FiniteBlockGroundStateSpectrum Beta) (beta : Beta)
    (h_trace :
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta ≠ 0) :
    ∃ state : spectrum.State,
      spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state :=
  spectrum.zeroEnergyState_of_gradedTraceReal_ne_zero beta h_trace

example :
    ∃ state : TwoModeFockState,
      pairedSpectrumSUSYAlgebra.hamiltonian state = 0 ∧
        (twoModeFockGrading.bosonicSector state ∨
          twoModeFockGrading.fermionicSector state) :=
  pairedSpectrum_nonzeroIndex_zeroEnergyState

def oscillatorBetaOne : PositiveOscillatorBeta :=
  ⟨1, by norm_num⟩

example (cutoff : ℕ) :
    cutoffSupertrace oscillatorBetaOne cutoff = 1 :=
  cutoffSupertrace_eq_one oscillatorBetaOne cutoff

example (cutoff : ℕ) :
    ∃ index : Int, cutoffSupertrace oscillatorBetaOne cutoff = (index : ℝ) :=
  cutoffSupertrace_integerValued oscillatorBetaOne cutoff

example :
    Filter.Tendsto (fun cutoff : ℕ => cutoffSupertrace oscillatorBetaOne cutoff)
      Filter.atTop (nhds (1 : ℝ)) :=
  cutoffSupertrace_tendsto_one oscillatorBetaOne

example (cutoff : ℕ) :
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal
      oscillatorBetaOne =
      (1 : ℝ) :=
  cutoffBlockPairedSpectrum_trace_eq_one oscillatorBetaOne cutoff

example (cutoff : ℕ) :
    (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum =
      cutoffGroundStateSpectrum cutoff :=
  (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    oscillatorBetaOne cutoff).groundStateSpectrum_eq_cutoff

example (cutoff : ℕ) :
    ((PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal
        oscillatorBetaOne =
      (((PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex : ℝ) :=
  (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    oscillatorBetaOne cutoff).traceEqualsZeroModeIndex

example (cutoff : ℕ) :
    ((PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex =
      (1 : Int) :=
  (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    oscillatorBetaOne cutoff).zeroModeIndex_eq_one

example (cutoff : ℕ) :
    ((PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠
      0 :=
  (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    oscillatorBetaOne cutoff).zeroModeIndex_ne_zero

example (cutoff : ℕ) :
    ((PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal
        oscillatorBetaOne ≠
      0 :=
  (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    oscillatorBetaOne cutoff).trace_ne_zero

example (cutoff : ℕ) :
    ∃ state :
      (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.State,
      (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
        oscillatorBetaOne cutoff).groundStateSpectrum.zeroEnergyCondition state ∧
        (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
          oscillatorBetaOne cutoff).groundStateSpectrum.IsZeroModeState state :=
  (PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
    oscillatorBetaOne cutoff).groundStateFromTrace

example :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal
          oscillatorBetaOne)
      Filter.atTop (nhds (1 : ℝ)) :=
  cutoffBlockPairedSpectrum_trace_tendsto_one oscillatorBetaOne

example :
    cutoffBlockTraceLimitToIndexOne.target = (1 : Int) :=
  rfl

example :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        cutoffBlockTraceLimitToIndexOne.approxValue
          (cutoffBlockTraceLimitToIndexOne.approximants cutoff)
          oscillatorBetaOne)
      cutoffBlockTraceLimitToIndexOne.filter
      (nhds (cutoffBlockTraceLimitToIndexOne.targetValue
        cutoffBlockTraceLimitToIndexOne.target oscillatorBetaOne)) :=
  cutoffBlockTraceLimitToIndexOne.tendsTo oscillatorBetaOne

example (cutoff : ℕ) :
    ∃! state : CutoffOscillatorState cutoff, cutoffStateEnergy state = 0 :=
  cutoffZeroEnergy_unique cutoff

example (cutoff : ℕ) :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state) :=
  cutoffBlockSpectrum_nonzeroIndex_zeroEnergyState cutoff

example (cutoff : ℕ) :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state) :=
  cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState oscillatorBetaOne cutoff

example :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

example :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
      pairedSpectrumSUSYQMExampleAudit.validatedCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

example :
    SUSYQMValidationCapability.infiniteDimensionalOscillator ∈
      pairedSpectrumSUSYQMExampleAudit.missingCapabilities :=
  by simp [pairedSpectrumSUSYQMExampleAudit]

example :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      ∃ state : TwoModeFockState, pairedOddSupercharge.action state ≠ 0 :=
  pairedSpectrumSUSYQM_nonzero_supercharge_sound

example :
    SUSYQMValidationCapability.computedHamiltonianFromSupercharges ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      ∀ state : TwoModeFockState,
        pairedSpectrumSUSYAlgebra.anticommutator
            pairedOddSupercharge pairedOddSupercharge state =
          pairedSpectrumSUSYAlgebra.hamiltonian state :=
  pairedSpectrumSUSYQM_computedHamiltonian_sound

example :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      WittenIndexDefined pairedSpectrumWittenIndexData ∧
      WittenIndexBetaIndependent pairedSpectrumWittenIndexData ∧
      Nonempty (NonzeroWittenIndexWitness pairedSpectrumWittenIndexData) :=
  pairedSpectrumSUSYQM_computedIndex_sound

example :
    SUSYQMValidationCapability.nonzeroIndexGroundStateBridge ∈
        pairedSpectrumSUSYQMExampleAudit.validatedCapabilities ∧
      ∃ state : TwoModeFockState,
        pairedSpectrumSUSYAlgebra.hamiltonian state = 0 ∧
          (twoModeFockGrading.bosonicSector state ∨
            twoModeFockGrading.fermionicSector state) :=
  pairedSpectrumSUSYQM_groundStateBridge_sound

example :
    SUSYQMValidationCapability.z2Grading ∈
      twoModeSUSYQMExampleAudit.validatedCapabilities :=
  twoModeSUSYQMExampleAudit.gradingValidated

example :
    SUSYQMValidationCapability.nonzeroOddSupercharge ∈
      twoModeSUSYQMExampleAudit.missingCapabilities :=
  by simp [twoModeSUSYQMExampleAudit]

example :
    SUSYQMValidationCapability.computedWittenIndexTrace ∈
      twoModeSUSYQMExampleAudit.missingCapabilities :=
  by simp [twoModeSUSYQMExampleAudit]

example {consts : GRConstants} (bh : BlackHole consts) :
    ∃ x, x ∈ bh.eventHorizon :=
  bh.eventHorizon_nonempty

example {consts : GRConstants} (bh : BlackHole consts) :
    bh.eventHorizon = EventHorizon consts bh bh.asymptoticStructure :=
  bh.eventHorizon_eq_causal

example (strength : ℝ) (hstrength : 0 < strength) :
    ∀ C : ℝ, ∀ ε > 0, ∃ r : ℝ,
      0 < r ∧ r < ε ∧ inverseRadiusInvariant strength r > C :=
  inverseRadiusInvariant_blowsUpAtOrigin strength hstrength

example (m1 m2 : InvariantMass) (hm1 : m1 > 0) (hm2 : m2 > 0) :
    binaryChirpMass m1 m2 > 0 :=
  binaryChirpMass_pos m1 m2 hm1 hm2

example (amplitude : ℝ) (x : PhysicsLogic.SpaceTime.SpaceTimePoint) (μ ν : Fin 4) :
    plusPolarizationTensor amplitude x μ ν =
      plusPolarizationTensor amplitude x ν μ :=
  plusPolarizationTensor_symmetric amplitude x μ ν

example (amplitude : ℝ) (x : PhysicsLogic.SpaceTime.SpaceTimePoint) (μ ν : Fin 4) :
    crossPolarizationTensor amplitude x μ ν =
      crossPolarizationTensor amplitude x ν μ :=
  crossPolarizationTensor_symmetric amplitude x μ ν

example :
    PhysicsLogic.GeneralRelativity.MasslessSupergravityMultipletDof.gravitonDof
      elevenDMasslessSupergravityDof = 44 :=
  elevenD_graviton_physicalDof

example :
    PhysicsLogic.GeneralRelativity.MasslessSupergravityMultipletDof.threeFormDof
      elevenDMasslessSupergravityDof = 84 :=
  elevenD_threeForm_physicalDof

example :
    PhysicsLogic.GeneralRelativity.MasslessSupergravityMultipletDof.bosonicDof
      elevenDMasslessSupergravityDof =
      PhysicsLogic.GeneralRelativity.MasslessSupergravityMultipletDof.fermionicDof
        elevenDMasslessSupergravityDof :=
  elevenD_supergravity_bose_fermi_balance

example :
    PhysicsLogic.GeneralRelativity.MasslessSupergravityMultipletDof.totalPhysicalDof
      elevenDMasslessSupergravityDof = 256 :=
  elevenD_supergravity_total_physicalDof

example (m k q p : ℝ) (hm : m ≠ 0) :
    deriv (fun p' => oscillatorHamiltonian m k q p') p = p / m :=
  oscillatorHamiltonian_partial_p m k q p hm

example (m k q p : ℝ) :
    deriv (fun q' => oscillatorHamiltonian m k q' p) q = k * q :=
  oscillatorHamiltonian_partial_q m k q p

example (m A B ω : ℝ) (hm : m ≠ 0) :
    SatisfiesOscillatorHamiltonEquations m (m * ω ^ 2)
      (sinusoidalPosition A B ω) (sinusoidalMomentum m A B ω) :=
  sinusoidalSolution_satisfiesHamiltonEquations m A B ω hm

example (m A B ω t : ℝ) (hm : m ≠ 0) :
    oscillatorHamiltonian m (m * ω ^ 2)
      (sinusoidalPosition A B ω t) (sinusoidalMomentum m A B ω t) =
        (m * ω ^ 2 / 2) * (A ^ 2 + B ^ 2) :=
  sinusoidalSolution_energy_eq_amplitude m A B ω t hm

example {F Mode : Type*} {S : ActionFunctional F}
    (data : GoldstoneModeConclusion F Mode S) :
    ∃ mode : Mode, data.generatedByBrokenCurrent mode ∧ data.energyGap mode = 0 :=
  data.gapless_mode_exists

example (r : LengthScale) (hr : 0 ≤ r.value) :
    spatialRadius (schwarzschildAxisPoint r) = r :=
  spatialRadius_schwarzschildAxisPoint_of_nonneg r hr

example (U h y : ℝ) :
    PhysicsLogic.FluidMechanics.planarShearLaplacian
        (couetteVelocity U h) y = 0 :=
  by
    unfold PhysicsLogic.FluidMechanics.planarShearLaplacian
    have h_deriv (z : ℝ) :
        deriv (couetteVelocity U h) z = U / h := by
      simpa [couetteVelocity] using
        (deriv_const_mul (𝕜 := ℝ) (x := z) (c := U / h)
          (d := fun z : ℝ => z) differentiableAt_id)
    rw [funext h_deriv]
    simp

example (U h : ℝ) (hh : h ≠ 0) :
    couetteVelocity U h 0 = 0 ∧ couetteVelocity U h h = U :=
  by
    constructor
    · simp [couetteVelocity]
    · unfold couetteVelocity
      field_simp [hh]

example (U h μ : ℝ) (hh : 0 < h) :
    PhysicsLogic.FluidMechanics.SatisfiesSteadyPlanarShearNavierStokes
      0 μ 0 (couetteVelocity U h) 0 h :=
  couette_satisfies_steady_planar_shear_navier_stokes U h μ hh

example {ρ ν : ℝ} {fx fy u v p : ℝ → ℝ → ℝ}
    (solution :
      PhysicsLogic.FluidMechanics.SatisfiesSteadyPlanarIncompressibleNavierStokes
        ρ ν fx fy u v p) :
    ∀ x y, PhysicsLogic.FluidMechanics.planarDivergence u v x y = 0 :=
  solution.divergence_zero

example (a x y : ℝ) :
    PhysicsLogic.FluidMechanics.planarPotentialVelocityX
        (stagnationPotential a) x y = stagnationU a x y :=
  stagnationPotential_velocity_x a x y

example (a : ℝ) :
    PhysicsLogic.FluidMechanics.IsPlanarPotentialFlow
      (stagnationPotential a) (stagnationU a) (stagnationV a) :=
  stagnation_is_planar_potential_flow a

example (a x y : ℝ) :
    PhysicsLogic.FluidMechanics.planarScalarVorticity
        (stagnationU a) (stagnationV a) x y = 0 :=
  stagnation_planar_vorticity_zero a x y

example (a x y : ℝ) :
    PhysicsLogic.FluidMechanics.planarVorticityAdvectionResidual
      (stagnationU a) (stagnationV a)
      (fun x y =>
        PhysicsLogic.FluidMechanics.planarScalarVorticity
          (stagnationU a) (stagnationV a) x y) x y = 0 :=
  stagnation_vorticity_advection_residual_zero a x y

example (u : ℝ) :
    (∑ i : Fin 3, xVelocity u i * xNormal i) = u :=
  xVelocity_dot_xNormal u

example (ρUp ρDown uUp : ℝ) (hρDown : ρDown ≠ 0) :
    ρUp * uUp =
      ρDown * downstreamVelocityFromMassFlux ρUp ρDown uUp :=
  downstream_mass_flux_eq ρUp ρDown uUp hρDown

example (ρUp ρDown pUp uUp : ℝ) (hρDown : ρDown ≠ 0) :
    PhysicsLogic.FluidMechanics.rankineHugoniotConditions
      (xVelocity uUp)
      (xVelocity (downstreamVelocityFromMassFlux ρUp ρDown uUp))
      ρUp ρDown pUp
      (downstreamPressureFromMomentum ρUp ρDown pUp uUp
        (downstreamVelocityFromMassFlux ρUp ρDown uUp))
      xNormal :=
  normalShock_rankineHugoniotConditions ρUp ρDown pUp uUp hρDown

example (R ΔP μ L : ℝ) (hR : 0 < R) (hμ : 0 < μ) (hL : 0 < L) :
    PhysicsLogic.FluidMechanics.SatisfiesSteadyPipeAxialNavierStokes
      (poiseuillePressureGradient ΔP L) μ 0
      (poiseuilleAxialVelocity R ΔP μ L) 0 R :=
  poiseuille_satisfies_steady_pipe_axial_navier_stokes R ΔP μ L hR hμ hL

example (consts : GRConstants) (a : ℝ → ℝ) (hΛ : consts.Λ.value = 0) :
    satisfiesFriedmann1 consts a
      (fun t => criticalDensity consts (hubbleParameter a t)) 0 :=
  criticalDensity_satisfies_flat_friedmann1_noLambda consts a hΛ

example (consts : GRConstants) (Λval : CurvatureScale) (t : ℝ) :
    0 < deSitterScaleFactor consts Λval t :=
  deSitterScaleFactor_positive consts Λval t

example (consts : GRConstants) (Λval : CurvatureScale) (t : ℝ) :
    (hubbleParameter (deSitterScaleFactor consts Λval) t).value =
      deSitterHubbleConstant consts Λval :=
  hubbleParameter_deSitterScaleFactor consts Λval t

example (a : ℝ → ℝ) (t₀ t : ℝ) :
    1 + cosmologicalRedshift a t₀ t = a t₀ / a t :=
  cosmologicalRedshift_one_plus a t₀ t

example (a : ℝ → ℝ) (T₀ : TemperatureScale) (t₀ t : ℝ) :
    (cmbTemperatureFromScaleFactor a T₀ t₀ t).value =
      T₀.value * a t₀ / a t :=
  rfl

example (ρ p : ℝ) (x : SpaceTime.SpaceTimePoint) (v : Fin 4 → ℝ) :
    stressQuadratic (minkowskiRestPerfectFluidStressEnergy ρ p) x v =
      ρ * (v 0)^2 + p * ((v 1)^2 + (v 2)^2 + (v 3)^2) :=
  minkowskiRestPerfectFluid_stressQuadratic ρ p x v

example (ρ p : ℝ) (hρ : 0 ≤ ρ) (hρp : 0 ≤ ρ + p) :
    WeakEnergyCondition SpaceTime.minkowskiMetric
      (minkowskiRestPerfectFluidStressEnergy ρ p) :=
  minkowskiRestPerfectFluid_satisfies_weakEnergyCondition ρ p hρ hρp

example (ρ p : ℝ) (hρp : 0 ≤ ρ + p) :
    NullEnergyCondition SpaceTime.minkowskiMetric
      (minkowskiRestPerfectFluidStressEnergy ρ p) :=
  minkowskiRestPerfectFluid_satisfies_nullEnergyCondition ρ p hρp

example (consts : GRConstants) :
    einsteinStressCoupling consts ≠ 0 :=
  einsteinStressCoupling_ne_zero consts

example {metric : SpaceTime.SpacetimeMetric}
    (consts : GRConstants)
    (curv : SpaceTime.CurvatureTheory metric)
    (hVac : VacuumEFE consts curv) :
    satisfiesEFE consts curv zeroStressEnergyTensor :=
  vacuumEFE_satisfiesEFE_zeroStress consts curv hVac

example {metric : SpaceTime.SpacetimeMetric}
    (consts : GRConstants)
    (conn : SpaceTime.ConnectionTheory metric)
    (curv : SpaceTime.CurvatureTheory metric)
    (T : TensorField 4 4)
    (hdiv : ∀ x nu,
      curv.covariantDivergenceEinstein x nu =
        einsteinStressCoupling consts * stressEnergyDivergence conn T x nu) :
    StressEnergyConserved conn T :=
  stress_energy_conservation_from_efe consts conn curv T hdiv

example (h : TensorField 4 4)
    (h_symm : ∀ x μ ν, h x μ ν = h x ν μ)
    (x : SpaceTime.SpaceTimePoint) (μ ν : Fin 4) :
    linearizedMetricTensor h x μ ν = linearizedMetricTensor h x ν μ :=
  linearizedMetricTensor_symmetric h h_symm x μ ν

#check PhysicsLogic.QFT.Euclidean.Coleman2D.coleman_no_goldstone_2d
#check PhysicsLogic.Papers.Coleman2D.coleman_no_continuous_ssb_in_2d
#check PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem

end PhysicsLogicTest
