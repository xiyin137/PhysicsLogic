import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.Supersymmetry
import PhysicsLogic.QFT.GaugeTheory

/-!
# Witten, "Constraints on Supersymmetry Breaking" (1982)

Metadata-first paper test for the Witten-index argument. This file does not
prove the spectral or gauge-theoretic mathematics. It records the paper-level
claim graph and the hidden supports that a faithful formalization must expose.

Universe note: this is an argument-map benchmark file. The high-universe input
surface keeps the source theory, regulator, gauge data, spectra, trace
expression, and bridge carriers independent so hidden paper assumptions remain
visible. Reusable library interfaces should not copy this pattern by default.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.Supersymmetry
open PhysicsLogic.QFT.GaugeTheory
open PhysicsLogic.ClassicalFieldTheory.GaugeTheory

universe u v w x a b c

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
    notes := "The spectral hypotheses must remain explicit; they are not theorem-proved here." }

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
    notes := "This is the main hidden bridge; it must not be collapsed into a slogan." }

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

/-- Source-reviewed regulated quantum-mechanics input for the Witten-index
benchmark. The paper file no longer supplies a two-state toy Hilbert space or a
constant index value. A benchmark instantiation must provide the actual graded
Hilbert space, superalgebra, spectral trace expression, and beta-dependence
claims it wants to test. -/
structure WittenRegulatedSystemInput where
  stateSpace : Z2GradedStateSpace.{u}
  algebra : SupersymmetryAlgebraData.{u, v} stateSpace
  vacuumCriterion : SupersymmetricVacuumCriterion stateSpace
  positiveEnergyPairingData : PositiveEnergyPairingData stateSpace
  Beta : Type a
  TraceExpression : Type b
  RegulatorParameter : Type c
  positiveBeta : Beta -> Prop
  positiveBeta_nonempty : ∃ beta, positiveBeta beta
  indexValue : Beta -> Int
  traceExpressionAt : Beta -> TraceExpression
  traceValue : TraceExpression -> Int
  traceFormula :
    (b : Beta) -> (h : positiveBeta b) ->
      traceValue (traceExpressionAt b) = indexValue b
  regulatorParameter : RegulatorParameter
  traceClassSupport : SupportId
  discreteSpectrumSupport : SupportId
  notes : String := ""

def susyQM (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    SUSYQuantumMechanics :=
  { id := "witten1982.regulated_susy_qm"
    stateSpace := regulated.stateSpace
    algebra := regulated.algebra
    traceClassSupport := regulated.traceClassSupport
    discreteSpectrumSupport := regulated.discreteSpectrumSupport
    vacuumCriterion := regulated.vacuumCriterion
    notes :=
      "Regulated quantum mechanics supplied by source-reviewed benchmark input, not by a built-in toy model." }

def indexData (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    WittenIndexData :=
  { id := "witten1982.index"
    system := susyQM regulated
    Beta := regulated.Beta
    TraceExpression := regulated.TraceExpression
    RegulatorParameter := regulated.RegulatorParameter
    positiveBeta := regulated.positiveBeta
    positiveBeta_nonempty := regulated.positiveBeta_nonempty
    indexValue := regulated.indexValue
    traceExpressionAt := regulated.traceExpressionAt
    traceValue := regulated.traceValue
    traceFormula := regulated.traceFormula
    regulatorParameter := regulated.regulatorParameter
    definitionSupport := indexDefinitionSupport.id
    traceSupport := betaIndependenceSupport.id
    betaIndependenceSupport := betaIndependenceSupport.id
    positiveEnergyPairingSupport := positiveEnergyPairingSupport.id
    notes := regulated.notes }

def indexSupport (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    WittenIndexSupport :=
  { index := indexData regulated
    definitionSupport := indexDefinitionSupport.id
    spectralSupport := betaIndependenceSupport.id
    pairingSupport := positiveEnergyPairingSupport.id
    deformationSupport := finiteVolumeRegulatorSupport.id }

def indexPairingSupport (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    WittenIndexPairingSupport (indexData regulated) :=
  { pairingSupport := positiveEnergyPairingSupport.id
    zeroEnergyUnpairedSupport := obstructionSupport.id
    noContinuumEscapeSupport := regulatorToSYMSupport.id
    notes :=
      "Separates positive-energy cancellation from the zero-energy/vacuum interpretation." }

inductive CompactManifold where
  | threeTorus
deriving DecidableEq, Repr

inductive BoundaryConditionChoice where
  | supersymmetryPreservingTorus
deriving DecidableEq, Repr

inductive BoundarySpinStructure where
  | supersymmetryPreserving
deriving DecidableEq, Repr

inductive BoundaryGaugeTwist where
  | flatBundleTwist
deriving DecidableEq, Repr

inductive PreservedSupercharge where
  | q
deriving DecidableEq, Repr

inductive FiniteVolumeRegulator where
  | compactSpatialTorus
deriving DecidableEq, Repr

inductive SourceTheoryLabel where
  | fourDimensionalN1SYM
deriving DecidableEq, Repr

def boundaryCondition : SUSYBoundaryConditionData :=
  { id := "witten1982.t3_boundary_condition"
    SpacetimeOrManifold := CompactManifold
    BoundaryCondition := BoundaryConditionChoice
    SuperchargeLabel := PreservedSupercharge
    SpinStructure := BoundarySpinStructure
    GaugeTwist := BoundaryGaugeTwist
    spacetimeOrManifold := CompactManifold.threeTorus
    spacetimeOrManifoldLabel := "spatial T^3 regulator"
    condition := BoundaryConditionChoice.supersymmetryPreservingTorus
    spinStructure := BoundarySpinStructure.supersymmetryPreserving
    gaugeTwist := BoundaryGaugeTwist.flatBundleTwist
    boundaryActionOnSupercharge := fun _ supercharge => supercharge
    preservedSupercharges := [PreservedSupercharge.q]
    preservesSomeSupercharge := by decide
    preservedSupercharges_sound := by
      intro supercharge _hmem
      rfl
    preservedSupercharges_complete := by
      intro supercharge _hpreserved
      cases supercharge
      simp
    preservationSupport := boundaryConditionSupport.id
    caveats := ["Exact source location and global-form data need manual review."] }

def compactification : SupersymmetricCompactification :=
  { id := "witten1982.t3_compactification"
    SourceTheory := SourceTheoryLabel
    CompactManifold := CompactManifold
    Regulator := FiniteVolumeRegulator
    sourceTheory := SourceTheoryLabel.fourDimensionalN1SYM
    compactManifold := CompactManifold.threeTorus
    sourceTheoryLabel := "4d N=1 supersymmetric Yang-Mills"
    compactManifoldLabel := "T^3"
    boundaryCondition := boundaryCondition
    boundaryManifoldToCompactManifold := fun manifold => manifold
    boundaryConditionTargetsCompactManifold := rfl
    boundaryConditionPreservesSupersymmetry :=
      boundaryCondition.preservesSomeSupercharge
    finiteVolumeRegulator := FiniteVolumeRegulator.compactSpatialTorus
    regulatorSupport := finiteVolumeRegulatorSupport.id }

structure SYMSourceTheoryInput where
  Carrier : Type u
  groupStructure : Group Carrier
  LieAlgebra : Type v
  [lieAddCommGroup : AddCommGroup LieAlgebra]
  [lieModule : Module ℝ LieAlgebra]
  [lieRing : LieRing LieAlgebra]
  [lieAlgebraStructure : _root_.LieAlgebra ℝ LieAlgebra]
  GlobalForm : Type w
  [globalFormGroupStructure : Group GlobalForm]
  globalFormToCarrier : GlobalForm -> Carrier
  globalFormToCarrier_one :
    letI := groupStructure
    letI := globalFormGroupStructure
    globalFormToCarrier 1 = 1
  globalFormToCarrier_mul :
    letI := groupStructure
    letI := globalFormGroupStructure
    ∀ g h : GlobalForm,
      globalFormToCarrier (g * h) = globalFormToCarrier g * globalFormToCarrier h
  globalFormToCarrier_bijective : Function.Bijective globalFormToCarrier
  Center : Type x
  [centerGroupStructure : Group Center]
  lieBracket : LieAlgebra -> LieAlgebra -> LieAlgebra
  lieBracket_eq_mathlib :
    letI := lieAddCommGroup
    letI := lieRing
    ∀ X Y : LieAlgebra, lieBracket X Y = ⁅X, Y⁆
  centerEmbedding : Center -> Carrier
  centerEmbedding_one :
    letI := groupStructure
    letI := centerGroupStructure
    centerEmbedding 1 = 1
  centerEmbedding_mul :
    letI := groupStructure
    letI := centerGroupStructure
    ∀ z₁ z₂ : Center,
      centerEmbedding (z₁ * z₂) = centerEmbedding z₁ * centerEmbedding z₂
  centerEmbedding_injective : Function.Injective centerEmbedding
  centerEmbeddingCentral :
    letI := groupStructure
    ∀ z : Center, ∀ g : Carrier, centerEmbedding z * g = g * centerEmbedding z
  lieAlgebraLabel : String
  globalFormLabel : String
  centerLabel : String
  SimplyConnectedCover : Type u
  [coverGroupStructure : Group SimplyConnectedCover]
  QuotientCenter : Type x
  [quotientCenterGroupStructure : Group QuotientCenter]
  kernelEmbedding : QuotientCenter -> SimplyConnectedCover
  kernelEmbedding_one :
    letI := coverGroupStructure
    letI := quotientCenterGroupStructure
    kernelEmbedding 1 = 1
  kernelEmbedding_mul :
    letI := coverGroupStructure
    letI := quotientCenterGroupStructure
    ∀ z₁ z₂ : QuotientCenter,
      kernelEmbedding (z₁ * z₂) = kernelEmbedding z₁ * kernelEmbedding z₂
  kernelEmbedding_central :
    letI := coverGroupStructure
    ∀ z : QuotientCenter, ∀ g : SimplyConnectedCover,
      kernelEmbedding z * g = g * kernelEmbedding z
  coverProjection : SimplyConnectedCover -> Carrier
  coverProjection_one :
    letI := groupStructure
    letI := coverGroupStructure
    coverProjection 1 = 1
  coverProjection_mul :
    letI := groupStructure
    letI := coverGroupStructure
    ∀ g h : SimplyConnectedCover,
      coverProjection (g * h) = coverProjection g * coverProjection h
  coverProjection_surjective :
    ∀ g : Carrier, ∃ lift : SimplyConnectedCover, coverProjection lift = g
  coverProjection_kernel_exact :
    letI := groupStructure
    letI := coverGroupStructure
    ∀ g : SimplyConnectedCover,
      coverProjection g = 1 ↔ ∃ z : QuotientCenter, kernelEmbedding z = g
  quotientCenterEmbedding : QuotientCenter -> Center
  quotientCenterEmbedding_one :
    letI := centerGroupStructure
    letI := quotientCenterGroupStructure
    quotientCenterEmbedding 1 = 1
  quotientCenterEmbedding_mul :
    letI := centerGroupStructure
    letI := quotientCenterGroupStructure
    ∀ z₁ z₂ : QuotientCenter,
      quotientCenterEmbedding (z₁ * z₂) =
        quotientCenterEmbedding z₁ * quotientCenterEmbedding z₂
  quotientCenterKernelSupport : SupportId
  simplyConnectedCoverLabel : String
  quotientCenterLabel : String
  supports : List SupportId
  supportsNonempty : supports ≠ []
  FieldConfiguration : Type u
  Curvature : Type u
  ActionDensity : Type v
  ActionValue : Type w
  curvatureOf : FieldConfiguration -> Curvature
  curvatureQuadraticDensity : Curvature -> ActionDensity
  integrateActionDensity : ActionDensity -> ActionValue
  actionFunctional : FieldConfiguration -> ActionValue
  yangMillsActionFormula :
    ∀ cfg : FieldConfiguration,
      actionFunctional cfg =
        integrateActionDensity (curvatureQuadraticDensity (curvatureOf cfg))
  gaugeEquivalence : FieldConfiguration -> FieldConfiguration -> Prop
  actionGaugeInvariant :
    ∀ cfg cfg' : FieldConfiguration,
      gaugeEquivalence cfg cfg' -> actionFunctional cfg = actionFunctional cfg'
  actionGaugeInvariantSupport : SupportId
  Spacetime : Type u
  Vacuum : Type x
  isSupersymmetricVacuum : Vacuum -> Prop
  vacuumCriterionSubstantive : ∃ vacuum, isSupersymmetricVacuum vacuum
  notes : String := ""

inductive SYMGaugeSector where
  | ordinaryFlatBundle
  | twistedFlatBundle
deriving DecidableEq, Repr

def symGaugeGroup (input : SYMSourceTheoryInput.{u, v, w, x}) :
    GaugeGroupData.{u, v, w, x} :=
  { Carrier := input.Carrier
    groupStructure := input.groupStructure
    LieAlgebra := input.LieAlgebra
    lieAddCommGroup := input.lieAddCommGroup
    lieModule := input.lieModule
    lieRing := input.lieRing
    lieAlgebraStructure := input.lieAlgebraStructure
    GlobalForm := input.GlobalForm
    globalFormGroupStructure := input.globalFormGroupStructure
    globalFormToCarrier := input.globalFormToCarrier
    globalFormToCarrier_one := input.globalFormToCarrier_one
    globalFormToCarrier_mul := input.globalFormToCarrier_mul
    globalFormToCarrier_bijective := input.globalFormToCarrier_bijective
    Center := input.Center
    centerGroupStructure := input.centerGroupStructure
    lieBracket := input.lieBracket
    lieBracket_eq_mathlib := input.lieBracket_eq_mathlib
    centerEmbedding := input.centerEmbedding
    centerEmbedding_one := input.centerEmbedding_one
    centerEmbedding_mul := input.centerEmbedding_mul
    centerEmbedding_injective := input.centerEmbedding_injective
    centerEmbeddingCentral := input.centerEmbeddingCentral
    lieAlgebraLabel := input.lieAlgebraLabel
    globalFormLabel := input.globalFormLabel
    centerLabel := input.centerLabel
    supports := input.supports
    supportsNonempty := input.supportsNonempty
    notes :=
      "The Witten benchmark is parameterized by source-reviewed gauge data so the file does not fake a concrete gauge group." }

def symYangMillsTheory (input : SYMSourceTheoryInput.{u, v, w, x}) :
    YangMillsTheoryData.{u, v, w, x} :=
  { id := "witten1982.yang_mills.core"
    gaugeGroup := symGaugeGroup input
    FieldConfiguration := input.FieldConfiguration
    Curvature := input.Curvature
    ActionDensity := input.ActionDensity
    ActionValue := input.ActionValue
    curvatureOf := input.curvatureOf
    curvatureQuadraticDensity := input.curvatureQuadraticDensity
    integrateActionDensity := input.integrateActionDensity
    actionFunctional := input.actionFunctional
    yangMillsActionFormula := input.yangMillsActionFormula
    gaugeEquivalence := input.gaugeEquivalence
    actionGaugeInvariant := input.actionGaugeInvariant
    actionGaugeInvariantSupport := input.actionGaugeInvariantSupport
    spacetimeDimension := 4
    supports :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        regulatorToSYMSupport.id ]
    supportsNonempty := by decide
    notes :=
      "Typed Yang-Mills shell for the Witten benchmark; detailed field content and global form remain source-review tasks." }

def symGlobalForm (input : SYMSourceTheoryInput.{u, v, w, x}) :
    GaugeGlobalFormData.{u, v, w, x} :=
  { id := "witten1982.global_form"
    gaugeGroup := symGaugeGroup input
    SimplyConnectedCover := input.SimplyConnectedCover
    coverGroupStructure := input.coverGroupStructure
    QuotientCenter := input.QuotientCenter
    quotientCenterGroupStructure := input.quotientCenterGroupStructure
    kernelEmbedding := input.kernelEmbedding
    kernelEmbedding_one := input.kernelEmbedding_one
    kernelEmbedding_mul := input.kernelEmbedding_mul
    kernelEmbedding_central := input.kernelEmbedding_central
    coverProjection := input.coverProjection
    coverProjection_one := input.coverProjection_one
    coverProjection_mul := input.coverProjection_mul
    coverProjection_surjective := input.coverProjection_surjective
    coverProjection_kernel_exact := input.coverProjection_kernel_exact
    quotientCenterEmbedding := input.quotientCenterEmbedding
    quotientCenterEmbedding_one := input.quotientCenterEmbedding_one
    quotientCenterEmbedding_mul := input.quotientCenterEmbedding_mul
    quotientCenterKernelSupport := input.quotientCenterKernelSupport
    simplyConnectedCoverLabel := input.simplyConnectedCoverLabel
    quotientCenterLabel := input.quotientCenterLabel
    globalFormSupport := boundaryConditionSupport.id
    lineOperatorCaveats :=
      [ "Line-operator and flux-sector distinctions are not yet source-reviewed." ]
    notes :=
      "Keeps the global-form dependence explicit instead of burying it in the phrase 'the gauge group'." }

def symGaugeSectors (input : SYMSourceTheoryInput.{u, v, w, x}) :
    GaugeSectorFamily :=
  { id := "witten1982.t3_gauge_sectors"
    globalForm := symGlobalForm input
    Sector := SYMGaugeSector
    sectorSupport := fun
      | SYMGaugeSector.ordinaryFlatBundle => finiteVolumeRegulatorSupport.id
      | SYMGaugeSector.twistedFlatBundle => boundaryConditionSupport.id
    twistedSectorSupport :=
      { status := TwistedSectorStatus.included
        support := boundaryConditionSupport.id
        notes := "The benchmark keeps twisted sectors explicit for the T^3 argument." }
    classificationSupport := boundaryConditionSupport.id
    notes :=
      "Separates ordinary flat-bundle sectors from twisted sectors; the classification itself remains support data." }

def fourDimensionalSYM
    (input : SYMSourceTheoryInput.{u, v, w, x})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    FourDimensionalN1SYMData :=
  { id := "witten1982.4d_n1_sym"
    yangMills := symYangMillsTheory input
    Spacetime := input.Spacetime
    spacetimeDimension := 4
    isFourDimensional := rfl
    Vacuum := input.Vacuum
    isSupersymmetricVacuum := input.isSupersymmetricVacuum
    vacuumCriterionSubstantive := input.vacuumCriterionSubstantive
    globalForm := symGlobalForm input
    algebraStateSpace := regulated.stateSpace
    supersymmetryAlgebra := regulated.algebra
    supports :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        (symGlobalForm input).globalFormSupport ]
    supportsNonempty := by simp
    notes :=
      "The SYM record now points to typed Yang-Mills and global-form data; detailed gauge-sector mathematics is explicit support debt." }

def compactifiedRegulator
    (input : SYMSourceTheoryInput.{u, v, w, x})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    CompactifiedSYMRegulator :=
  { id := "witten1982.compactified_regulator"
    theory := fourDimensionalSYM input regulated
    compactification := compactification
    effectiveQuantumMechanics := susyQM regulated
    regulatorBridge :=
      { effectiveStateSpaceMatches := rfl
        preservedSuperchargesNonempty :=
          compactification.boundaryCondition.preservesSomeSupercharge
        finiteVolumeSupport := finiteVolumeRegulatorSupport.id
        boundaryConditionSupport := boundaryConditionSupport.id
        bridgeSupport := regulatorToSYMSupport.id
        notes :=
          "The bridge stores only structural compatibility; the detailed T^3/twist/global-form calculation remains explicit support debt." }
    bridgeSupport := regulatorToSYMSupport.id
    caveats :=
      [ "Finite-volume-to-physical-theory extrapolation is support data.",
        "T^3 twisted-sector details require manual source review." ] }

def indexFramework
    (input : SYMSourceTheoryInput.{u, v, w, x})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    WittenIndexFramework :=
  { id := "witten1982.index_framework"
    theory := fourDimensionalSYM input regulated
    regulator := compactifiedRegulator input regulated
    regulator_theory_matches := rfl
    indexData := indexData regulated
    index_system_matches_effectiveQuantumMechanics := rfl
    support := indexSupport regulated
    support_index_matches := rfl }

def obstructionData
    (input : SYMSourceTheoryInput.{u, v, w, x})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    IndexObstructionData :=
  { id := "witten1982.index_obstruction"
    framework := indexFramework input regulated
    nonzeroIndexSupport := nonzeroIndexSupport.id
    obstructionSupport := obstructionSupport.id
    targetStatement := "nonzero Witten index obstructs spontaneous supersymmetry breaking" }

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

#check_physics_anchor PhysicsLogic.QFT.Supersymmetry.WittenIndexDefined

def indexDefinitionClaim
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    FormalClaim (WittenIndexDefined (indexData regulated)) :=
  { header := indexDefinitionHeader
    statementAnchor :=
      ⟨`PhysicsLogic.QFT.Supersymmetry.WittenIndexDefined, by decide⟩ }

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
    summary := "The index is treated as independent of β under explicit spectral and pairing supports." }

#check_physics_anchor PhysicsLogic.QFT.Supersymmetry.WittenIndexBetaIndependent

def betaIndependenceClaim
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    FormalClaim (WittenIndexBetaIndependent (indexData regulated)) :=
  { header := betaIndependenceHeader
    statementAnchor :=
      ⟨`PhysicsLogic.QFT.Supersymmetry.WittenIndexBetaIndependent, by decide⟩ }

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

#check_physics_anchor PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.hasRegulatorBridge

def regulatorBridgeClaim :
    (input : SYMSourceTheoryInput.{u, v, w, x}) ->
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) ->
    BridgeClaim (indexFramework input regulated).hasRegulatorBridge :=
  fun _input _regulated =>
  { header := regulatorBridgeHeader
    dependencies :=
      { nodes :=
          [ DependencyEndpoint.support finiteVolumeRegulatorSupport.id,
            DependencyEndpoint.support boundaryConditionSupport.id,
            DependencyEndpoint.support regulatorToSYMSupport.id,
            DependencyEndpoint.framework
              PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics,
            DependencyEndpoint.framework
              PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym ]
        edges :=
          [ { source := DependencyEndpoint.support regulatorToSYMSupport.id
              target := DependencyEndpoint.support finiteVolumeRegulatorSupport.id
              kind := DependencyKind.assumes },
            { source := DependencyEndpoint.support regulatorToSYMSupport.id
              target := DependencyEndpoint.support boundaryConditionSupport.id
              kind := DependencyKind.assumes } ]
        notes := "Bridge dependencies for the first Witten metadata pass." }
    statementAnchor :=
      ⟨`PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.hasRegulatorBridge, by decide⟩ }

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
        regulatorToSYMSupport.id ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.thermodynamic_limit,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.effective_description,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.gauge_redundancy ]
    dependencies := [indexDefinitionHeader.id, betaIndependenceHeader.id]
    summary := "A nonzero Witten index obstructs spontaneous supersymmetry breaking, conditional on the explicit regulator and vacuum supports." }

#check_physics_anchor PhysicsLogic.QFT.Supersymmetry.IndexObstructsSUSYBreaking

def obstructionClaim :
    (input : SYMSourceTheoryInput.{u, v, w, x}) ->
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) ->
    FormalClaim (IndexObstructsSUSYBreaking (obstructionData input regulated)) :=
  fun _input _regulated =>
  { header := obstructionHeader
    statementAnchor :=
      ⟨`PhysicsLogic.QFT.Supersymmetry.IndexObstructsSUSYBreaking, by decide⟩ }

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
          representedSupports := [nonzeroIndexSupport.id, obstructionSupport.id]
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
        obstructionSupport.id ]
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

/-- Semantic audit of Witten benchmark prose notes.

The records below classify notes that would be dangerous if left as free prose:
spectral hypotheses, regulator bridges, source-reviewed gauge data, global-form
dependence, and finite-volume/T^3 support debt. Each non-commentary note points
at a declaration carrying the typed replacement. The final coverage note is
classified as commentary because its physics payload is already in `coverage`.
-/
def notesAudit : List ClosedNotesAuditRecord :=
  [ ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport
      `PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport
      `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.susyQM
      `PhysicsLogic.Papers.WittenConstraints.WittenRegulatedSystemInput
      NoteSemanticClass.validationScope,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.indexPairingSupport
      `PhysicsLogic.QFT.Supersymmetry.WittenIndexPairingSupport
      NoteSemanticClass.frameworkCommitment,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.symGaugeGroup
      `PhysicsLogic.Papers.WittenConstraints.SYMSourceTheoryInput
      NoteSemanticClass.sourceStatus,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.symYangMillsTheory
      `PhysicsLogic.Papers.WittenConstraints.SYMSourceTheoryInput
      NoteSemanticClass.sourceStatus,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.symGlobalForm
      `PhysicsLogic.Papers.WittenConstraints.SYMSourceTheoryInput
      NoteSemanticClass.frameworkCommitment,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.symGaugeSectors
      `PhysicsLogic.Papers.WittenConstraints.SYMGaugeSector
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.fourDimensionalSYM
      `PhysicsLogic.Papers.WittenConstraints.SYMSourceTheoryInput
      NoteSemanticClass.frameworkCommitment,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.compactifiedRegulator
      `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.commentary
      `PhysicsLogic.Papers.WittenConstraints.coverage ]

/-- Typed paper-file manifest for the Witten 1982 benchmark.  The file is an
argument map: it exposes source locators, supports, claims, bridges, and
dependency graph, but deliberately does not claim theorem-carrier maturity. -/
def manifest : PaperFileManifest :=
  { paper := paper
    maturity := PaperMaturity.argumentMap
    declaredUniverseCount := 7
    coverage := coverage
    claims :=
      [ { header := indexDefinitionHeader
          statementAnchor :=
            some `PhysicsLogic.QFT.Supersymmetry.WittenIndexDefined },
        { header := betaIndependenceHeader
          statementAnchor :=
            some `PhysicsLogic.QFT.Supersymmetry.WittenIndexBetaIndependent },
        { header := obstructionHeader
          statementAnchor :=
            some `PhysicsLogic.QFT.Supersymmetry.IndexObstructsSUSYBreaking } ]
    bridges := [regulatorBridgeHeader]
    graph := dependencyGraph
    reusableTypeDebt := []
    theorems := []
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

end PhysicsLogic.Papers.WittenConstraints
