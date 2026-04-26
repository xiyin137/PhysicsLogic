import PhysicsLogic.Assumptions
import PhysicsLogic.Examples
import PhysicsLogic.Philosophy.Relations
import PhysicsLogic.PaperLogic.Frontier
import PhysicsLogic.ParticlePhysics.StandardModel
import PhysicsLogic.ClassicalMechanics.Hamiltonian
import PhysicsLogic.QFT.AQFT
import PhysicsLogic.QFT.EFT
import PhysicsLogic.QFT.FrameworkTaxonomy
import PhysicsLogic.QFT.Frameworks
import PhysicsLogic.QFT.GaugeTheory.QCD
import PhysicsLogic.QFT.Renormalization
import PhysicsLogic.QFT.CFT.TwoDimensional.CurrentAlgebras
import PhysicsLogic.QFT.RG.WilsonianEffectiveAction
import PhysicsLogic.Papers.AMPS
import PhysicsLogic.Papers.BenchmarkStacks
import PhysicsLogic.Papers.Bell
import PhysicsLogic.Papers.Coleman2D
import PhysicsLogic.Papers.cTheorem
import PhysicsLogic.Papers.WeinbergWitten
import PhysicsLogic.Papers.WittenConstraints
import PhysicsLogic.StringTheory.HeteroticStringTheory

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
open PhysicsLogic.QFT.AQFT
open PhysicsLogic.GeneralRelativity
open PhysicsLogic.Examples.IntegratedOneModeWightman
open PhysicsLogic.Examples.WightmanZero
open PhysicsLogic.Examples.SUSYQuantumMechanics
open PhysicsLogic.PaperLogic
open PhysicsLogic.ParticlePhysics.StandardModel
open PhysicsLogic.QFT
open PhysicsLogic.QFT.EFT
open PhysicsLogic.QFT.PathIntegral
open PhysicsLogic.StringTheory

universe u v w x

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
      some `PhysicsLogic.Symmetries.lorentzGroup := by
  native_decide

example :
    noCloningEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.no_universal_cloner_from_cross_terms := by
  native_decide

example : noDeletingEntry.classification.kind = AssumptionKind.importedMathematics := by
  native_decide

example :
    noDeletingEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.no_deleting_via_assumption := by
  native_decide

example : noBroadcastingEntry.classification.kind = AssumptionKind.importedMathematics := by
  native_decide

example :
    noBroadcastingEntry.classification.replacementTarget =
      some `PhysicsLogic.QuantumInformation.no_broadcasting_via_assumption := by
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
    PhysicsLogic.PaperLogic.Catalog.Misconceptions.allCorrectedClaimsAudited :=
  PhysicsLogic.PaperLogic.Catalog.Misconceptions.all_correctedClaims_audited

example (record : MisconceptionRecord) :
    record.FormalAnchorNamed :=
  MisconceptionRecord.formalAnchor_named record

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
  NumericalBound.lower_le_upper frontierUnitBound

example {P : Prop} {conjecture : Conjecture P}
    (promotion : ConjecturePromotion conjecture) :
    promotion.replacedConjecture = conjecture :=
  promotion.replacedConjecture_eq

example {P : Prop} {conjecture : Conjecture P}
    (promotion : ConjecturePromotion conjecture) :
    ConjectureProofMethod :=
  promotion.proofMethod

example :
    su3SquaredU1Anomaly minimalHypercharges = 0 :=
  minimal_su3SquaredU1Anomaly_cancel

example :
    su2SquaredU1Anomaly minimalHypercharges = 0 :=
  minimal_su2SquaredU1Anomaly_cancel

example :
    gravitationalU1Anomaly minimalHypercharges = 0 :=
  minimal_gravitationalU1Anomaly_cancel

example :
    u1CubedAnomaly minimalHypercharges = 0 :=
  minimal_u1CubedAnomaly_cancel

example : minimalFermionContent.generations = 3 :=
  rfl

example :
    StandardModelBareTermKind.counterterm ∈ allStandardModelBareTermKinds :=
  counterterm_mem_allStandardModelBareTermKinds

example :
    QFTDefinitionMode.perturbativeDerivativeEFT ≠
      QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction :=
  perturbativeDerivativeEFT_ne_nonperturbativeWilsonianEffectiveAction

example :
    QFTDefinitionMode.perturbativeDerivativeEFT ≠
      QFTDefinitionMode.sectorUVCompleteInsideLargerEFT :=
  perturbativeDerivativeEFT_ne_sectorUVCompleteInsideLargerEFT

example {Theory : Type u}
    (qft : UVCompleteLocalQFT.{u, v, w, x} Theory) :
    qft.definitionMode = QFTDefinitionMode.uvCompleteLocal :=
  qft.mode_eq_uvCompleteLocal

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
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticWorldsheetChiralSupersymmetry
      (HeteroticWorldsheetPackage data)) :
    HeteroticWorldsheetPackage data :=
  heterotic_worldsheet_package_via_assumption data h_phys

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
      PaperMaturity.argumentMap :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.declaredUniverseCount = 7 :=
  rfl

example :
    PhysicsLogic.Papers.WittenConstraints.manifest.WithinUniverseBudget :=
  PhysicsLogic.Papers.WittenConstraints.manifest.declaredUniverseCount_within_maturity

example : PhysicsLogic.Papers.WittenConstraints.notesAudit.length = 11 :=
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

example {consts : GRConstants} (bh : BlackHole consts) :
    ∃ x, x ∈ bh.eventHorizon :=
  bh.eventHorizon_nonempty

example {consts : GRConstants} (bh : BlackHole consts) :
    bh.eventHorizon = EventHorizon consts bh bh.asymptoticStructure :=
  bh.eventHorizon_eq_EventHorizon

example {n : ℕ} (sys : PhysicsLogic.ClassicalMechanics.HamiltonianSystem n)
    (support : PhysicsLogic.ClassicalMechanics.LiouvilleTheoremSupport sys) :
    PhysicsLogic.ClassicalMechanics.LiouvilleVolumePreservationStatement sys :=
  PhysicsLogic.ClassicalMechanics.liouville_theorem_via_support support

example {consts : GRConstants} {M : MassScale} {hM : M > 0}
    (st : SchwarzschildTheory consts M hM)
    (asymp :
      PhysicsLogic.SpaceTime.AsymptoticStructure
        (schwarzschildMetric consts M hM st.metric_well_formed))
    (h_horizon_nonempty : ∃ x, x ∈ CausalEventHorizon st.connection asymp) :
    (PhysicsLogic.Examples.SchwarzschildBlackHole.SchwarzschildTheory.toBlackHole
      st asymp h_horizon_nonempty).mass = M :=
  PhysicsLogic.Examples.SchwarzschildBlackHole.SchwarzschildTheory.toBlackHole_mass
    st asymp h_horizon_nonempty

#check PhysicsLogic.Papers.Coleman2D.coleman_no_goldstone_2d
#check PhysicsLogic.Papers.Zamolodchikov1986.irreversibility_theorem

end PhysicsLogicTest
