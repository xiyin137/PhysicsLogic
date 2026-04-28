import PhysicsLogic.Assumptions
import PhysicsLogic.Examples
import PhysicsLogic.FluidMechanics
import PhysicsLogic.GeneralRelativity.Cosmology
import PhysicsLogic.GeneralRelativity.GravitationalWaves
import PhysicsLogic.GeneralRelativity.Kerr
import PhysicsLogic.GeneralRelativity.ReissnerNordstrom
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
import PhysicsLogic.Papers.BenchmarkStacks
import PhysicsLogic.Papers.Bell
import PhysicsLogic.Papers.Coleman2D
import PhysicsLogic.Papers.cTheorem
import PhysicsLogic.Papers.WeinbergWitten
import PhysicsLogic.Papers.WittenConstraints
import PhysicsLogic.StringTheory.SourceClaims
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

def stringSuperBackgroundEntry : AssumptionEntry :=
  ⟨AssumptionId.stringSuperBackgroundNsnsTreeEffectiveAction, "test entry"⟩

def stringSuperPerturbativeEntry : AssumptionEntry :=
  ⟨AssumptionId.stringSuperPerturbativePcoFormalism, "test entry"⟩

def stringDInstantonEntry : AssumptionEntry :=
  ⟨AssumptionId.stringDinstantonTransseriesAndModuliIntegral, "test entry"⟩

def stringHolographyEntry : AssumptionEntry :=
  ⟨AssumptionId.stringHolographyScalarBoundaryCondition, "test entry"⟩

def stringPerturbativeEntry : AssumptionEntry :=
  ⟨AssumptionId.stringPerturbativeGaugeFixedModuliAmplitude, "test entry"⟩

def stringDbraneBosonicEntry : AssumptionEntry :=
  ⟨AssumptionId.stringDbraneDynamicsBosonicOpenClosedPerturbation, "test entry"⟩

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

example : stringSuperBackgroundEntry.classification.kind =
    AssumptionKind.importedPhysicsTheorem := by
  native_decide

example : stringSuperPerturbativeEntry.classification.kind =
    AssumptionKind.importedPhysicsTheorem := by
  native_decide

example : stringDInstantonEntry.classification.replacementTarget =
    some `PhysicsLogic.StringTheory.StringSourceClaim := by
  native_decide

example : stringHolographyEntry.classification.kind =
    AssumptionKind.importedPhysicsTheorem := by
  native_decide

example : stringPerturbativeEntry.classification.replacementTarget =
    some `PhysicsLogic.StringTheory.StringSourceClaim := by
  native_decide

example : stringDbraneBosonicEntry.classification.kind =
    AssumptionKind.importedPhysicsTheorem := by
  native_decide

example :
    noBroadcastingEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.NoBroadcastingStatement := by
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

def stringSourceSmokeClaim : SourceClaim :=
  { id := mkSupportId AssumptionId.stringSuperBackgroundNsnsTreeEffectiveAction
    statement := (4 : Nat) = 4
    evidence := rfl
    notes := "Smoke-test string-theory source claim; not semantic content." }

def stringSourceSmokeToken :
    StringSourceClaim AssumptionId.stringSuperBackgroundNsnsTreeEffectiveAction
      ((4 : Nat) = 4) :=
  StringSourceClaim.exact
    AssumptionId.stringSuperBackgroundNsnsTreeEffectiveAction
    stringSourceSmokeClaim
    rfl
    rfl

example : (4 : Nat) = 4 :=
  stringSourceSmokeToken.discharge

example :
    stringSourceSmokeToken.claim.id =
      mkSupportId AssumptionId.stringSuperBackgroundNsnsTreeEffectiveAction :=
  stringSourceSmokeToken.claim_id_eq

example (Target : Type*) :
    PhysicsLogic.StringTheory.WeylInvariantBackground
      (PhysicsLogic.StringTheory.zeroSigmaModelBetaData Target) :=
  PhysicsLogic.StringTheory.zeroSigmaModelBetaData_weylInvariant Target

example {Target : Type*} {β : PhysicsLogic.StringTheory.SigmaModelBetaData Target}
    {eom : PhysicsLogic.StringTheory.SpacetimeEffectiveEOMData Target}
    (identification : PhysicsLogic.StringTheory.BetaEOMIdentification β eom) :
    PhysicsLogic.StringTheory.WeylToSpacetimeEOM β eom :=
  PhysicsLogic.StringTheory.betaEOMIdentification_weylToSpacetimeEOM identification

example (n : ℕ) :
    PhysicsLogic.StringTheory.BackgroundBetaSystemConsistency
      (PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem n) :=
  PhysicsLogic.StringTheory.flatCoordinateBackgroundBetaSystem_consistency n

example {k0 k1 : ℝ}
    (h_lightlike : PhysicsLogic.StringTheory.COneLightlikeMomentum k0 k1) :
    PhysicsLogic.StringTheory.COneTachyonMassless k0 k1 :=
  PhysicsLogic.StringTheory.cOneTachyonMassless_of_lightlike h_lightlike

example (N : ℕ) (c : ProbabilityWeight) :
    Complex.normSq
        (PhysicsLogic.StringTheory.largeNRealFluxAmplitude N c) =
      PhysicsLogic.StringTheory.largeNFluxBound N c :=
  PhysicsLogic.StringTheory.largeNRealFluxAmplitude_normSq N c

example (N : ℕ) {c : ProbabilityWeight} (h_c : 0 ≤ c) :
    PhysicsLogic.StringTheory.LargeNFluxStringSuppression N
      (PhysicsLogic.StringTheory.largeNRealFluxAmplitude N c) :=
  PhysicsLogic.StringTheory.largeNRealFluxAmplitude_suppressed N h_c

example {N M : ℕ} (hNM : N ≤ M)
    {splittingAmplitude joiningAmplitude : ComplexAmplitude}
    (h_limit :
      PhysicsLogic.StringTheory.LargeNYangMillsStringLimit M
        splittingAmplitude joiningAmplitude) :
    PhysicsLogic.StringTheory.LargeNYangMillsStringLimit N
      splittingAmplitude joiningAmplitude :=
  PhysicsLogic.StringTheory.largeNYangMillsStringLimit_weaken_rank hNM h_limit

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
    PhysicsLogic.StringTheory.CriticalBosonicCondition D ↔ D = 26 :=
  PhysicsLogic.StringTheory.criticalBosonicCondition_iff_dimension_eq_26 D

def dischargeSmokeSupport : SupportId :=
  mkSupportId "test.assumption_discharge_handle"

def mathSupportDischargeHandle :
    AssumptionDischargeHandle dischargeSmokeSupport ((1 : Nat) = 1) :=
  AssumptionDischargeHandle.fromMathSupport dischargeSmokeSupport mathSupportToken

example : (1 : Nat) = 1 :=
  AssumptionDischargeHandle.discharge mathSupportDischargeHandle

example {P : Prop} (claim : FormalClaim P)
    (h : claim.justification = ClaimJustificationKind.assumptionDischarge) :
    claim.IsAssumptionDischarge :=
  h

def commentaryNoteAudit : NotesAuditRecord :=
  NotesAuditRecord.commentary `PhysicsLogicTest.commentaryNoteAudit

example : commentaryNoteAudit.SemanticallyClosed :=
  NotesAuditRecord.commentary_semanticallyClosed
    `PhysicsLogicTest.commentaryNoteAudit

def typedNoteAudit : NotesAuditRecord :=
  NotesAuditRecord.withTypedReplacement
    `PhysicsLogicTest.typedNoteAudit
    `PhysicsLogicTest.sourceClaimToken
    NoteSemanticClass.hiddenAssumption

example : typedNoteAudit.SemanticallyClosed :=
  NotesAuditRecord.withTypedReplacement_semanticallyClosed
    `PhysicsLogicTest.typedNoteAudit
    `PhysicsLogicTest.sourceClaimToken
    NoteSemanticClass.hiddenAssumption

example : typedNoteAudit.HasTypedReplacement := by
  simp [typedNoteAudit, NotesAuditRecord.HasTypedReplacement,
    NotesAuditRecord.withTypedReplacement]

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
      "test.legacy_paradigm").IsLegacyString :=
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalParadigmId
      PhysicsLogic.Philosophy.CanonicalParadigmId.gaugeRedundancy).IsAudited := by
  left
  rfl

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
    ).IsAudited := by
  left
  rfl

example :
    (PhysicsLogic.PaperLogic.mkCanonicalClaimId
      PhysicsLogic.Philosophy.CanonicalClaimId.dualityIsStructuredEquivalence
    ).IsAudited := by
  left
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalBridgeId
      PhysicsLogic.Philosophy.CanonicalBridgeId.witten1982RegulatorToSym
    ).IsAudited := by
  left
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalArgumentId
      PhysicsLogic.Philosophy.CanonicalArgumentId.stackBellChsh).IsAudited := by
  left
  rfl

example :
    (PhysicsLogic.Philosophy.mkCanonicalPremiseId
      PhysicsLogic.Philosophy.CanonicalPremiseId.bellMeasurementIndependence
    ).IsAudited := by
  left
  rfl

example :
    PhysicsLogic.PaperLogic.Catalog.Misconceptions.allCorrectedClaimsAudited :=
  PhysicsLogic.PaperLogic.Catalog.Misconceptions.all_correctedClaims_audited

example (record : MisconceptionRecord) :
    record.FormalAnchorNamed :=
  record.formalAnchor.nonanonymous

example :
    Bell.Meta.manifest.maturity = PaperMaturity.theoremCarrier :=
  rfl

example :
    Bell.Meta.manifest.declaredUniverseCount = 0 :=
  rfl

example :
    Bell.Meta.manifest.WithinUniverseBudget :=
  Bell.Meta.manifest.declaredUniverseCount_within_maturity

example :
    Bell.Meta.manifest.HasTheorem `Bell.bell_theorem := by
  simp [PaperFileManifest.HasTheorem, Bell.Meta.manifest]

example :
    ¬∃ (theory : PhysicsLogic.QuantumInformation.BellCHSH.LHVT),
      ∀ (a b : PhysicsLogic.QuantumInformation.BellCHSH.Setting),
        PhysicsLogic.QuantumInformation.BellCHSH.lhvt_correlation theory a b =
          PhysicsLogic.QuantumInformation.BellCHSH.quantum_correlation_singlet a b :=
  PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem

example :
    Bell.Meta.finiteCHSHFaithfulnessLedger.HasMisconception
      `PhysicsLogic.PaperLogic.Catalog.Misconceptions.measurement_independence_optional := by
  simp [FaithfulnessLedger.HasMisconception,
    Bell.Meta.finiteCHSHFaithfulnessLedger]

example :
    Bell.Meta.finiteCHSHFaithfulnessLedger.HasSibling
      `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality := by
  simp [FaithfulnessLedger.HasSibling,
    Bell.Meta.finiteCHSHFaithfulnessLedger]

example :
    Bell.Meta.readerReconstruction.IsPassing :=
  rfl

example :
    PhysicsLogic.Papers.Coleman2D.Meta.manifest.maturity =
      PaperMaturity.theoremCarrier :=
  rfl

example :
    PhysicsLogic.Papers.Coleman2D.Meta.manifest.WithinUniverseBudget :=
  PhysicsLogic.Papers.Coleman2D.Meta.manifest.declaredUniverseCount_within_maturity

example :
    PhysicsLogic.Papers.Coleman2D.Meta.manifest.HasTheorem
      `PhysicsLogic.Papers.Coleman2D.coleman_no_goldstone_2d := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.Coleman2D.Meta.manifest]

example :
    ((PhysicsLogic.Papers.Coleman2D.Meta.noGoldstoneHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.colemanNoContinuousSSB2D :=
  rfl

example :
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest.maturity =
      PaperMaturity.theoremCarrier :=
  rfl

example :
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest.WithinUniverseBudget :=
  PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest.declaredUniverseCount_within_maturity

example :
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest.HasTheorem
      `PhysicsLogic.Papers.Zamolodchikov1986.zamolodchikov_c_theorem := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest]

example :
    ((PhysicsLogic.Papers.Zamolodchikov1986.Meta.monotonicityHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.zamolodchikovCFunctionMonotone :=
  rfl

example :
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest.HasTheorem
      `PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.Zamolodchikov1986.Meta.manifest]

example :
    ((PhysicsLogic.Papers.Zamolodchikov1986.Meta.irreversibilityHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.zamolodchikovRGIrreversibility :=
  rfl

example :
    _root_.AMPS.Meta.manifest.maturity = PaperMaturity.theoremCarrier :=
  rfl

example :
    _root_.AMPS.Meta.manifest.WithinUniverseBudget :=
  _root_.AMPS.Meta.manifest.declaredUniverseCount_within_maturity

example :
    _root_.AMPS.Meta.manifest.HasTheorem `AMPS.amps_firewall_paradox := by
  simp [PaperFileManifest.HasTheorem, _root_.AMPS.Meta.manifest]

example :
    ((_root_.AMPS.Meta.firewallHeader).id).canonical =
      some PhysicsLogic.Philosophy.CanonicalClaimId.ampsFirewallEntropyContradiction :=
  rfl

example :
    PhysicsLogic.Papers.BenchmarkStacks.AMPSStack.stack.HasClaim
      (PhysicsLogic.Philosophy.mkCanonicalClaimId
        PhysicsLogic.Philosophy.CanonicalClaimId.ampsFirewallEntropyContradiction) :=
  ⟨PhysicsLogic.Papers.BenchmarkStacks.AMPSStack.claim,
    by
      simp [PhysicsLogic.Papers.BenchmarkStacks.AMPSStack.stack,
        PhysicsLogic.Papers.BenchmarkStacks.singletonFormalizationStack],
    rfl⟩

example :
    PhysicsLogic.Papers.BenchmarkStacks.ColemanStack.stack.HasClaim
      (PhysicsLogic.Philosophy.mkCanonicalClaimId
        PhysicsLogic.Philosophy.CanonicalClaimId.colemanNoContinuousSSB2D) :=
  ⟨PhysicsLogic.Papers.BenchmarkStacks.ColemanStack.claim,
    by
      simp [PhysicsLogic.Papers.BenchmarkStacks.ColemanStack.stack,
        PhysicsLogic.Papers.BenchmarkStacks.singletonFormalizationStack],
    rfl⟩

example :
    PhysicsLogic.Papers.BenchmarkStacks.CTheoremStack.stack.HasClaim
      (PhysicsLogic.Philosophy.mkCanonicalClaimId
        PhysicsLogic.Philosophy.CanonicalClaimId.zamolodchikovCFunctionMonotone) :=
  ⟨PhysicsLogic.Papers.BenchmarkStacks.CTheoremStack.claim,
    by
      simp [PhysicsLogic.Papers.BenchmarkStacks.CTheoremStack.stack,
        PhysicsLogic.Papers.BenchmarkStacks.singletonFormalizationStack],
    rfl⟩

example :
    PhysicsLogic.Papers.BenchmarkStacks.WittenConstraintsStack.stack.HasClaim
      (PhysicsLogic.Philosophy.mkCanonicalClaimId
        PhysicsLogic.Philosophy.CanonicalClaimId.witten1982NonzeroIndexObstructsSUSYBreaking) :=
  ⟨PhysicsLogic.Papers.BenchmarkStacks.WittenConstraintsStack.claim,
    by
      simp [PhysicsLogic.Papers.BenchmarkStacks.WittenConstraintsStack.stack,
        PhysicsLogic.Papers.BenchmarkStacks.singletonFormalizationStack],
    rfl⟩

example :
    PhysicsLogic.Papers.BenchmarkStacks.WeinbergWittenStack.stack.HasClaim
      (PhysicsLogic.Philosophy.mkCanonicalClaimId
        PhysicsLogic.Philosophy.CanonicalClaimId.weinbergWittenNoLocalStressTensorSpinGtOne) :=
  ⟨PhysicsLogic.Papers.BenchmarkStacks.WeinbergWittenStack.claim,
    by
      simp [PhysicsLogic.Papers.BenchmarkStacks.WeinbergWittenStack.stack,
        PhysicsLogic.Papers.BenchmarkStacks.singletonFormalizationStack],
    rfl⟩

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
    promotion.replacedConjecture = conjecture :=
  promotion.replacedConjecture_eq

example {P : Prop} {conjecture : Conjecture P}
    (promotion : ConjecturePromotion conjecture) :
    ConjectureProofMethod :=
  promotion.proofMethod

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
  counterterm_mem_allStandardModelBareTermKinds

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

example :
    integratedOneModeCanonicalAudit.maturity =
      InstanceValidationMaturity.partialValidation :=
  rfl

example :
    integratedOneModeCanonicalAudit.Validates
      IntegratedOneModeValidatedCapability.nonzeroDistributionalTwoPoint :=
  integratedOneModeAudit.validatesNonzeroTwoPoint

example :
    integratedOneModeCanonicalAudit.MissingCanonical
      IntegratedOneModeMissingCanonicalCapability.kleinGordonEquation :=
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
    (eft.operator op).symmetryAllowed :=
  eft.included_operator_symmetryAllowed h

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
  lagrangian.counterterm_is_term term hterm

example {F : Type*}
    (presentation : PhysicsLogic.QFT.PathIntegral.BareActionPresentation F)
    {term : PhysicsLogic.QFT.PathIntegral.BareActionTermData F}
    (hterm : term ∈ presentation.countertermTerms) :
    term ∈ presentation.terms :=
  presentation.counterterm_is_term hterm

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
    definition.relation regulator
      (definition.bareCouplingAtRegulator regulator)
      definition.physicalCoupling :=
  definition.defined_by_relation regulator

example {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.derivativeExpansionEFT.definitionMode =
      QFTDefinitionMode.perturbativeDerivativeEFT :=
  classification.derivativeExpansion_mode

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
  classification.qcd_uvStatus

example (data : HeteroticWorldsheetData) :
    SourceClaim :=
  data.localChiralSupersymmetry

example (data : HeteroticWorldsheetData)
    (h_source : StringSourceClaim
      AssumptionId.stringHeteroticWorldsheetChiralSupersymmetry
      (HeteroticWorldsheetPackage data)) :
    HeteroticWorldsheetPackage data :=
  PhysicsLogic.StringTheory.heterotic_worldsheet_package_via_source_claim data h_source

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

example (genus externalStates : ℕ) :
    bosonicAmplitudeGsExponent (genus + 1) externalStates =
      bosonicAmplitudeGsExponent genus externalStates + 2 :=
  bosonicAmplitudeGsExponent_handle_shift genus externalStates

example (gs alphaPrime : ℝ) :
    heteroticYangMillsCoupling gs alphaPrime =
      2 * heteroticKappa gs / Real.sqrt alphaPrime :=
  heteroticYangMills_eq_two_kappa_over_sqrt gs alphaPrime

example {alphaPrime go : ℝ} (h_alpha : 0 < alphaPrime) (h_go : go ≠ 0) :
    0 < bosonicDbraneTensionFromOpen alphaPrime go :=
  bosonicDbraneTensionFromOpen_positive h_alpha h_go

example (alphaPrime kappa : ℝ) :
    typeIIDbraneTension 3 alphaPrime kappa = Real.sqrt Real.pi / kappa :=
  typeIID3braneTension_eq_sqrt_pi_over_kappa alphaPrime kappa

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
  cOneFermiDensity_eq_groundDensity mu lambda

example (mu omega1 omega2 : ℝ) :
    collectiveBornOneToTwoAmplitude mu omega1 omega2 =
      collectiveBornOneToTwoAmplitude mu omega2 omega1 :=
  collectiveBornOneToTwoAmplitude_symm mu omega1 omega2

example (cutoffL bareEnergy : ℝ) :
    longStringRenormalizedEnergy cutoffL bareEnergy +
      (cutoffL - 1) / Real.pi = bareEnergy :=
  longStringRenormalizedEnergy_add_counterterm cutoffL bareEnergy

example (data : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwData)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dAds3BosonicWzwLevelRadius
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwLevelRadiusRelation data)) :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwLevelRadiusRelation data :=
  PhysicsLogic.QFT.CFT.TwoDimensional.ads3_sl2_bosonic_wzw_level_radius_relation_via_assumption
    data h_phys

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

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.maturity =
      PaperMaturity.partiallyProved :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.declaredUniverseCount = 0 :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.WithinUniverseBudget :=
  PhysicsLogic.Papers.WittenConstraints.manifest.declaredUniverseCount_within_maturity

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.HasTheorem
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.WittenConstraints.manifest]

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.HasTheorem
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.WittenConstraints.manifest]

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.HasTheorem
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.WittenConstraints.manifest]

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.HasTheorem
      `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.WittenConstraints.manifest]

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.HasTheorem
      `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.WittenConstraints.manifest]

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.HasTheorem
      `PhysicsLogic.Papers.WittenConstraints.t3PreservedSupercharges_complete := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Papers.WittenConstraints.manifest]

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
    PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.CardinalityEquals
      su2QuantizedVacuumSectorT3 2 :=
  su2QuantizedVacuumSectorT3_card_eq_two

example (sector : su2QuantizedVacuumSectorT3.Sector) :
    su2QuantizedVacuumSectorT3.classicalFlatConnection sector =
      trivialSU2FlatConnectionT3 :=
  su2QuantizedVacuumSectorT3_classical_projection_constant sector

example :
    PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.theoremBoundary
        `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockTraceLimitToIndexOne) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger.HasSibling
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one := by
  simp [FaithfulnessLedger.HasSibling,
    PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.HasMisconception
      `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking := by
  simp [FaithfulnessLedger.HasMisconception,
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.assumption AssumptionId.wittenT3RegulatorPreservesSUSY) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.assumption AssumptionId.wittenT3SpectrumDiscrete) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.assumption
        AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger]

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.IsFailing :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.RequiresLedger
      `PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger := by
  simp [ReaderReconstructionTest.RequiresLedger,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example :
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction.RequiresLedger
      `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger := by
  simp [ReaderReconstructionTest.RequiresLedger,
    PhysicsLogic.Papers.WittenConstraints.readerReconstruction]

example : CompactSpace PhysicsLogic.SpaceTime.T3 := inferInstance

example :
    PhysicsLogic.Papers.WittenConstraints.t3RegulatorGeometry.manifold =
      PhysicsLogic.SpaceTime.T3 :=
  PhysicsLogic.Papers.WittenConstraints.t3RegulatorGeometry.identifiesWithUnitTorus

example {G : Type} [Group G] :
    PhysicsLogic.QFT.GaugeTheory.CommutingTuple.SimultaneouslyConjugate G 3
      (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3)
      (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3) :=
  PhysicsLogic.QFT.GaugeTheory.CommutingTuple.simultaneouslyConjugate_refl G 3
    (PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3)

example {G : Type} [Group G] :
    PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 G =
      PhysicsLogic.QFT.GaugeTheory.FlatModuli G 3 :=
  rfl

example :
    PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.CardinalityEquals
      su2QuantizedVacuumSectorT3 2 :=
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

example (E : ℝ) :
    AffineEMPotential.fieldStrengthContraction
      (constantElectricXPotential E) = -2 * E ^ 2 :=
  constantElectricX_fieldStrengthContraction E

example (E : ℝ) :
    AffineEMPotential.maxwellLagrangianDensity
      (constantElectricXPotential E) = E ^ 2 / 2 :=
  constantElectricX_maxwellLagrangianDensity E

example (E : ℝ) :
    AffineEMPotential.fieldStrengthContractionQuantity.value
      (constantElectricXPotential E) = -2 * E ^ 2 :=
  constantElectricX_contractionQuantity_value E

example (E : ℝ) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (constantElectricXPotential E) = E ^ 2 / 2 :=
  constantElectricX_lagrangianQuantity_value E

example (E : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform (constantElectricXPotential E) lambda) =
        E ^ 2 / 2 :=
  constantElectricX_lagrangianQuantity_gaugeInvariant E lambda

example (B : ℝ) :
    AffineEMPotential.fieldStrength (constantMagneticZPotential B)
        (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 4) = B ∧
      AffineEMPotential.fieldStrength (constantMagneticZPotential B)
        (⟨2, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = -B :=
  constantMagneticZ_fieldStrength_xy_yx B

example (B : ℝ) :
    AffineEMPotential.fieldStrengthContraction
      (constantMagneticZPotential B) = 2 * B ^ 2 :=
  constantMagneticZ_fieldStrengthContraction B

example (B : ℝ) :
    AffineEMPotential.maxwellLagrangianDensity
      (constantMagneticZPotential B) = -(B ^ 2) / 2 :=
  constantMagneticZ_maxwellLagrangianDensity B

example (B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform (constantMagneticZPotential B) lambda) =
        -(B ^ 2) / 2 :=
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

example (E B : ℝ) :
    AffineEMPotential.fieldStrengthContraction
      (constantElectricXMagneticZPotential E B) = 2 * (B ^ 2 - E ^ 2) :=
  constantElectricXMagneticZ_fieldStrengthContraction E B

example (E B : ℝ) :
    AffineEMPotential.maxwellLagrangianDensity
      (constantElectricXMagneticZPotential E B) = (E ^ 2 - B ^ 2) / 2 :=
  constantElectricXMagneticZ_maxwellLagrangianDensity E B

example (E B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.maxwellLagrangianDensityQuantity.value
      (AffineEMPotential.gaugeTransform
        (constantElectricXMagneticZPotential E B) lambda) =
        (E ^ 2 - B ^ 2) / 2 :=
  constantElectricXMagneticZ_lagrangianQuantity_gaugeInvariant E B lambda

example (E B : ℝ) :
    AffineEMPotential.energyDensity
      (constantElectricXMagneticZPotential E B) = (E ^ 2 + B ^ 2) / 2 :=
  constantElectricXMagneticZ_energyDensity E B

example (E B : ℝ) (lambda : AffineEMPotential.QuadraticGaugeParameter) :
    AffineEMPotential.energyDensityQuantity.value
      (AffineEMPotential.gaugeTransform
        (constantElectricXMagneticZPotential E B) lambda) =
        (E ^ 2 + B ^ 2) / 2 :=
  constantElectricXMagneticZ_energyDensity_gaugeInvariant E B lambda

example (A : AffineEMPotential) (μ ν : Fin 4) :
    AffineEMPotential.stressEnergyTensor A μ ν =
      AffineEMPotential.stressEnergyTensor A ν μ :=
  AffineEMPotential.stressEnergyTensor_symm A μ ν

example (A : AffineEMPotential) :
    AffineEMPotential.stressEnergyTrace A = 0 :=
  AffineEMPotential.stressEnergyTrace_zero A

example (E B : ℝ) :
    0 ≤ AffineEMPotential.energyDensity
      (constantElectricXMagneticZPotential E B) :=
  constantElectricXMagneticZ_energyDensity_nonnegative E B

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
    PhysicsLogic.Philosophy.IsFrameworkInstance
      (affineMaxwellFrameworkView E) AffineEMPotential :=
  constantElectricXIsFrameworkInstance E

example (E : ℝ) :
    (affineMaxwellFrameworkView E).id =
      PhysicsLogic.PaperLogic.Catalog.Frameworks.classical_u1_maxwell_affine :=
  rfl

example (E : ℝ) :
    (affineMaxwellFrameworkView E).validity (constantElectricXTheory E) :=
  PhysicsLogic.Philosophy.IsFrameworkInstance.validity_holds
    (constantElectricXIsFrameworkInstance E)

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
  pairedSpectrumWittenIndexData.traceFormula

example : PhysicsLogic.Papers.WittenConstraints.notesAudit.length = 5 :=
  rfl

example (entry : ClosedNotesAuditRecord)
    (_h : entry ∈ PhysicsLogic.Papers.WittenConstraints.notesAudit) :
    entry.record.SemanticallyClosed :=
  entry.semanticallyClosed

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.maturity =
      PaperMaturity.theoremCarrier :=
  rfl

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.declaredUniverseCount = 0 :=
  rfl

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.WithinUniverseBudget :=
  PhysicsLogic.Paper.WeinbergWitten.manifest.declaredUniverseCount_within_maturity

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.HasTheorem
      `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor := by
  simp [PaperFileManifest.HasTheorem,
    PhysicsLogic.Paper.WeinbergWitten.manifest]

example :
    PhysicsLogic.Paper.WeinbergWitten.manifest.reusableTypeDebt = [] := by
  simp [
    PhysicsLogic.Paper.WeinbergWitten.manifest]

example :
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.sourceClaim
        PhysicsLogic.Paper.WeinbergWitten.stressForwardLimitSupport.id) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.HasMisconception
      `PhysicsLogic.PaperLogic.Catalog.Misconceptions.weinberg_witten_stress_tensor_hypothesis_optional := by
  simp [FaithfulnessLedger.HasMisconception,
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger.HasSibling
      `PhysicsLogic.Paper.WeinbergWitten.spin_two_no_local_stress_tensor := by
  simp [FaithfulnessLedger.HasSibling,
    PhysicsLogic.Paper.WeinbergWitten.stressBranchFaithfulnessLedger]

example :
    PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger.HasGapCapture
      (PaperGapCapture.assumption AssumptionId.wwCurrentBranchHelicityBound) := by
  simp [FaithfulnessLedger.HasGapCapture,
    PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger]

example :
    PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger.HasSibling
      `PhysicsLogic.Paper.WeinbergWitten.current_branch_helicity_bound_from_rotation_bridge := by
  simp [FaithfulnessLedger.HasSibling,
    PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger]

example :
    PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.RequiresLedger
      `PhysicsLogic.Paper.WeinbergWitten.currentBranchFaithfulnessLedger := by
  simp [ReaderReconstructionTest.RequiresLedger,
    PhysicsLogic.Paper.WeinbergWitten.readerReconstruction]

example :
    PhysicsLogic.Paper.WeinbergWitten.readerReconstruction.IsPartial :=
  rfl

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

example : PhysicsAssumption "test.math_support" ((1 : Nat) = 1) :=
  MathSupportAssumption.toPhysicsAssumption mathSupportToken

example : PhysicsAssumption "test.physics_axiom" ((2 : Nat) = 2) :=
  PhysicsAxiomatization.toPhysicsAssumption physicsAxiomToken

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
  twoModeFockGrading.bosonicSector_substantive

example : ∃ state, twoModeFockGrading.fermionicSector state :=
  twoModeFockGrading.fermionicSector_substantive

example (state : twoModeFockGrading.State) :
    twoModeFockGrading.bosonicSector state ↔
      twoModeFockGrading.parityOperator state = state :=
  twoModeFockGrading.bosonicSector_iff_fixed state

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
  pairedSpectrumWittenIndexData.traceFormula

example :
    WittenIndexBetaIndependent pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_betaIndependent

example :
    WittenIndexNonzero pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_nonzero

example :
    WittenIndexNonzero pairedSpectrumWittenIndexData :=
  pairedSpectrumWittenIndex_nonzero_from_traceValue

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
  pairedSpectrumDerivedWittenIndexData.traceFormula

example :
    WittenIndexBetaIndependent pairedSpectrumDerivedWittenIndexData :=
  by
    intro beta₁ beta₂ _h₁ _h₂
    rfl

example :
    WittenIndexNonzero pairedSpectrumDerivedWittenIndexData :=
  pairedSpectrumDerivedWittenIndex_nonzero

example :
    0 < pairedSpectrumFiniteBlockPairedSpectrum.bosonicZeroModes ∨
      0 < pairedSpectrumFiniteBlockPairedSpectrum.fermionicZeroModes :=
  pairedSpectrum_nonzeroIndex_zeroMode_present

example :
    Nonempty pairedSpectrumFiniteBlockPairedSpectrum.BosonicZeroMode ∨
      Nonempty pairedSpectrumFiniteBlockPairedSpectrum.FermionicZeroMode :=
  pairedSpectrum_nonzeroIndex_zeroMode_nonempty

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
      WittenIndexNonzero pairedSpectrumWittenIndexData :=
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
    pairedSpectrumSUSYQMCanonicalAudit.Validates
      SUSYQMValidationCapability.nonzeroOddSupercharge :=
  by
    simp [CanonicalInstanceAudit.Validates, pairedSpectrumSUSYQMCanonicalAudit,
      SUSYQMExampleAudit.toCanonicalInstanceAudit, pairedSpectrumSUSYQMExampleAudit]

example :
    pairedSpectrumSUSYQMCanonicalAudit.MissingCanonical
      SUSYQMValidationCapability.infiniteDimensionalOscillator :=
  by
    simp [CanonicalInstanceAudit.MissingCanonical, pairedSpectrumSUSYQMCanonicalAudit,
      SUSYQMExampleAudit.toCanonicalInstanceAudit, pairedSpectrumSUSYQMExampleAudit]

example :
    twoModeSUSYQMCanonicalAudit.MissingCanonical
      SUSYQMValidationCapability.nonzeroOddSupercharge :=
  by
    simp [CanonicalInstanceAudit.MissingCanonical, twoModeSUSYQMCanonicalAudit,
      SUSYQMExampleAudit.toCanonicalInstanceAudit, twoModeSUSYQMExampleAudit]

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
  bh.eventHorizon_eq_EventHorizon

example (consts : GRConstants)
    (surfaceGravity : SurfaceGravityScale)
    (areaVariation : AreaScale)
    (angularMomentumVariation : ActionScale)
    (chargeVariation : ChargeScale)
    (angularVelocity : FrequencyScale)
    (electricPotential : PotentialScale) :
    firstLawVariationResidual consts surfaceGravity
      (firstLawSolvedVariation consts surfaceGravity areaVariation
        angularMomentumVariation chargeVariation angularVelocity
        electricPotential) = 0 :=
  firstLawSolvedVariation_residual_zero consts surfaceGravity areaVariation
    angularMomentumVariation chargeVariation angularVelocity electricPotential

example (strength : ℝ) (hstrength : 0 < strength) :
    RadialInvariantBlowsUpAtOrigin (inverseRadiusInvariant strength) :=
  inverseRadiusInvariant_blowsUpAtOrigin strength hstrength

example (consts : GRConstants) (M : MassScale) (Q : ChargeScale)
    (hdisc : rnHorizonDiscriminant consts M Q = 0) :
    (rnInnerHorizon consts M Q).value = (rnOuterHorizon consts M Q).value :=
  rnHorizons_coincide_of_zero_discriminant consts M Q hdisc

example (consts : GRConstants) (M : MassScale) (a : LengthScale)
    (hdisc : kerrHorizonDiscriminant consts M a = 0) :
    (kerrInnerHorizon consts M a).value = (kerrOuterHorizon consts M a).value :=
  kerrHorizons_coincide_of_zero_discriminant consts M a hdisc

example (m1 m2 : InvariantMass) (hm1 : m1 > 0) (hm2 : m2 > 0) :
    binaryChirpMass m1 m2 > 0 :=
  binaryChirpMass_pos m1 m2 hm1 hm2

example (amplitude : ℝ) (x : PhysicsLogic.SpaceTime.SpaceTimePoint) :
    detectorTensorResponse (plusPolarizationTensor amplitude) plusDetectorOrientation x =
      amplitude :=
  detectorTensorResponse_plusPolarization amplitude x

example (amplitude : ℝ) (x : PhysicsLogic.SpaceTime.SpaceTimePoint) :
    detectorTensorResponse (crossPolarizationTensor amplitude) crossDetectorOrientation x =
      amplitude :=
  detectorTensorResponse_crossPolarization amplitude x

example (amplitude : ℝ) (x : PhysicsLogic.SpaceTime.SpaceTimePoint) (μ ν : Fin 4) :
    plusPolarizationTensor amplitude x μ ν =
      plusPolarizationTensor amplitude x ν μ :=
  plusPolarizationTensor_symmetric amplitude x μ ν

example (amplitude : ℝ) (x : PhysicsLogic.SpaceTime.SpaceTimePoint) (μ ν : Fin 4) :
    crossPolarizationTensor amplitude x μ ν =
      crossPolarizationTensor amplitude x ν μ :=
  crossPolarizationTensor_symmetric amplitude x μ ν

example : elevenDGravitonDof = 44 :=
  elevenD_graviton_physicalDof

example : elevenDThreeFormDof = 84 :=
  elevenD_threeForm_physicalDof

example : elevenDBosonicDof = elevenDFermionicDof :=
  elevenD_supergravity_bose_fermi_balance

example : elevenDTotalPhysicalDof = 256 :=
  elevenD_supergravity_total_physicalDof

example {n : ℕ} (sys : PhysicsLogic.ClassicalMechanics.HamiltonianSystem n)
    (support : PhysicsLogic.ClassicalMechanics.LiouvilleTheoremSupport sys) :
    PhysicsLogic.ClassicalMechanics.LiouvilleVolumePreservationStatement sys :=
  PhysicsLogic.ClassicalMechanics.liouville_theorem_via_support support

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
    data.importedConclusion.statement =
      (∃ mode : Mode, data.generatedByBrokenCurrent mode ∧ data.energyGap mode = 0) :=
  data.importedConclusion_statement

example {F Mode : Type*} {S : ActionFunctional F}
    (data : GoldstoneModeConclusion F Mode S) :
    ∃ mode : Mode, data.generatedByBrokenCurrent mode ∧ data.energyGap mode = 0 :=
  goldstone_mode_conclusion data

example (r : LengthScale) (hr : 0 ≤ r.value) :
    spatialRadius (schwarzschildAxisPoint r) = r :=
  spatialRadius_schwarzschildAxisPoint_of_nonneg r hr

example {consts : GRConstants} {M : MassScale} {hM : M > 0} :
    schwarzschildAxisPointAtTwiceGravLength consts M ∈ SchwarzschildHorizon consts M :=
  schwarzschildAxisPointAtTwiceGravLength_mem consts M hM

example {consts : GRConstants} {M : MassScale} {hM : M > 0} :
    (PhysicsLogic.Examples.SchwarzschildBlackHole.schwarzschildHorizonAxisWitness
      (consts := consts) (M := M) (hM := hM)).1 ∈
        SchwarzschildHorizon consts M :=
  (PhysicsLogic.Examples.SchwarzschildBlackHole.schwarzschildHorizonAxisWitness
    (consts := consts) (M := M) (hM := hM)).2

example (R ΔP μ L : ℝ) :
    poiseuilleAxialVelocity R ΔP μ L R = 0 :=
  poiseuille_noSlip_at_wall R ΔP μ L

example (R ΔP μ L r : ℝ) (hr : r ≠ 0) :
    PhysicsLogic.FluidMechanics.cylindricalRadialLaplacian
        (poiseuilleAxialVelocity R ΔP μ L) r =
      -ΔP / (μ * L) :=
  poiseuilleCylindricalLaplacian R ΔP μ L r hr

example (R ΔP μ L r : ℝ) :
    deriv (poiseuilleVolumetricFluxPrimitive R ΔP μ L) r =
      2 * Real.pi * r * poiseuilleAxialVelocity R ΔP μ L r :=
  poiseuilleVolumetricFluxPrimitive_deriv R ΔP μ L r

example (R ΔP μ L : ℝ) :
    poiseuilleVolumetricFluxPrimitive R ΔP μ L R -
        poiseuilleVolumetricFluxPrimitive R ΔP μ L 0 =
      Real.pi * ΔP * R ^ 4 / (8 * μ * L) :=
  poiseuilleVolumetricFlux_wall_value R ΔP μ L

example (U h y : ℝ) :
    PhysicsLogic.FluidMechanics.planarShearLaplacian
        (couetteVelocity U h) y = 0 :=
  couetteVelocity_planarShearLaplacian_zero U h y

example (U h : ℝ) (hh : h ≠ 0) :
    couetteVelocity U h 0 = 0 ∧ couetteVelocity U h h = U :=
  couetteVelocity_plate_values U h hh

example (U h μ : ℝ) (hh : 0 < h) :
    PhysicsLogic.FluidMechanics.SatisfiesSteadyPlanarShearNavierStokes
      0 μ 0 (couetteVelocity U h) 0 h :=
  couette_satisfies_steady_planar_shear_navier_stokes U h μ hh

example (a x y : ℝ) :
    PhysicsLogic.FluidMechanics.planarDivergence
        (stagnationU a) (stagnationV a) x y = 0 :=
  stagnation_divergence_zero a x y

example (a x y : ℝ) :
    PhysicsLogic.FluidMechanics.steadyPlanarConvectiveX
        (stagnationU a) (stagnationV a) x y = a ^ 2 * x :=
  stagnation_convective_x a x y

example (ρ ν a x y : ℝ) (hρ : ρ ≠ 0) :
    PhysicsLogic.FluidMechanics.steadyPlanarNSXResidual ρ ν
        (fun _ _ => 0)
        (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 :=
  stagnation_ns_x_residual_zero ρ ν a x y hρ

example (ρ ν a x y : ℝ) (hρ : ρ ≠ 0) :
    PhysicsLogic.FluidMechanics.steadyPlanarNSYResidual ρ ν
        (fun _ _ => 0)
        (stagnationU a) (stagnationV a) (stagnationPressure ρ a) x y = 0 :=
  stagnation_ns_y_residual_zero ρ ν a x y hρ

example (ρ ν a : ℝ) (hρ : 0 < ρ) :
    PhysicsLogic.FluidMechanics.SatisfiesSteadyPlanarIncompressibleNavierStokes
      ρ ν (fun _ _ => 0) (fun _ _ => 0)
      (stagnationU a) (stagnationV a) (stagnationPressure ρ a) :=
  stagnation_satisfies_steady_planar_incompressible_navier_stokes ρ ν a hρ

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
  cmbTemperatureFromScaleFactor_value a T₀ t₀ t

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

#check PhysicsLogic.Papers.Coleman2D.coleman_no_goldstone_2d
#check PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem

end PhysicsLogicTest
