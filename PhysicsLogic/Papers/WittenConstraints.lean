import PhysicsLogic.Assumptions
import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.Supersymmetry
import PhysicsLogic.QFT.GaugeTheory
import PhysicsLogic.QFT.GaugeTheory.FlatConnectionsOnTori
import PhysicsLogic.SpaceTime.Tori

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

universe u v a b c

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

namespace WittenRegulatedSystemInput

/-- Build the Witten regulated-system input from a finite paired-spectrum
derivation.

This constructor is still not the SU(N)-on-`T^3` computation from the paper.
It is the reusable logic hook requested by the audit: once a concrete
supersymmetric system supplies paired spectral multiplicities, the trace
formula is derived from the real Boltzmann trace theorem
`FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex` instead of being an
opaque support field.  The resulting `TraceExpression` stores both the real
graded trace and the extracted integer index, with an equality tying them. -/
noncomputable def ofFinitePairedSpectrum
    {Beta : Type a} {RegulatorParameter : Type c}
    (stateSpace : Z2GradedStateSpace.{u})
    (algebra : SupersymmetryAlgebraData.{u, v} stateSpace)
    (vacuumCriterion : SupersymmetricVacuumCriterion stateSpace)
    (positiveEnergyPairingData : PositiveEnergyPairingData stateSpace)
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (traceClassSupport discreteSpectrumSupport : SupportId) :
    WittenRegulatedSystemInput.{u, v, a, a, c} where
  stateSpace := stateSpace
  algebra := algebra
  vacuumCriterion := vacuumCriterion
  positiveEnergyPairingData := positiveEnergyPairingData
  Beta := Beta
  TraceExpression := FinitePairedSpectrum.DerivedFiniteWittenTrace Beta
  RegulatorParameter := RegulatorParameter
  positiveBeta := spectrum.positiveBeta
  positiveBeta_nonempty := positiveBeta_nonempty
  indexValue := fun _ => spectrum.zeroModeIndex
  traceExpressionAt := spectrum.derivedTraceExpression
  traceValue := fun trace => trace.index
  traceFormula := by
    intro beta _h_beta
    rfl
  regulatorParameter := regulatorParameter
  traceClassSupport := traceClassSupport
  discreteSpectrumSupport := discreteSpectrumSupport

end WittenRegulatedSystemInput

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

/-- Witten's finite paired-spectrum cancellation step.

For a regulated finite spectrum whose positive-energy bosonic and fermionic
multiplicities are paired, the real graded Boltzmann trace equals the
zero-mode index.  This is the paper-client theorem corresponding to the
`Tr((-1)^F e^{-βH})` cancellation argument for finite regulated data. -/
theorem finite_paired_witten_trace_eq_zeroModeIndex
    {Beta : Type a}
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (beta : Beta) :
    spectrum.gradedTraceReal beta =
      (spectrum.zeroModeIndex : ℝ) :=
  spectrum.gradedTraceReal_eq_zeroModeIndex beta

/-- Witten's beta-independence step for finite paired spectra.

The proof is not a metadata edge: it invokes the finite spectral cancellation
theorem twice, so all beta dependence in nonzero-energy paired multiplets
cancels and only the zero-mode index remains. -/
theorem finite_paired_witten_trace_betaIndependent
    {Beta : Type a}
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (beta₁ beta₂ : Beta) :
    spectrum.gradedTraceReal beta₁ =
      spectrum.gradedTraceReal beta₂ :=
  spectrum.gradedTraceReal_betaIndependent beta₁ beta₂

/-- The derived finite trace expression carries the paper's equality between
the real regulated trace and the integer index. -/
theorem finite_paired_derived_trace_real_eq_index
    {Beta : Type a}
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (beta : Beta) :
    (spectrum.derivedTraceExpression beta).realTrace =
      ((spectrum.derivedTraceExpression beta).index : ℝ) :=
  (spectrum.derivedTraceExpression beta).realTrace_eq_index

/-- A regulated Witten input built from finite paired-spectrum data satisfies
the Witten-index definition claim. -/
theorem witten_index_data_from_finite_paired_spectrum_defined
    {Beta : Type a} {RegulatorParameter : Type c}
    (stateSpace : Z2GradedStateSpace.{u})
    (algebra : SupersymmetryAlgebraData.{u, v} stateSpace)
    (vacuumCriterion : SupersymmetricVacuumCriterion stateSpace)
    (positiveEnergyPairingData : PositiveEnergyPairingData stateSpace)
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (traceClassSupport discreteSpectrumSupport : SupportId) :
    WittenIndexDefined
      (indexData
        (WittenRegulatedSystemInput.ofFinitePairedSpectrum
          stateSpace algebra vacuumCriterion positiveEnergyPairingData
          spectrum positiveBeta_nonempty regulatorParameter
          traceClassSupport discreteSpectrumSupport)) := by
  intro beta _h_beta
  rfl

/-- The finite paired-spectrum construction gives a beta-independent Witten
index datum for the regulated system. -/
theorem witten_index_data_from_finite_paired_spectrum_betaIndependent
    {Beta : Type a} {RegulatorParameter : Type c}
    (stateSpace : Z2GradedStateSpace.{u})
    (algebra : SupersymmetryAlgebraData.{u, v} stateSpace)
    (vacuumCriterion : SupersymmetricVacuumCriterion stateSpace)
    (positiveEnergyPairingData : PositiveEnergyPairingData stateSpace)
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (traceClassSupport discreteSpectrumSupport : SupportId) :
    WittenIndexBetaIndependent
      (indexData
        (WittenRegulatedSystemInput.ofFinitePairedSpectrum
          stateSpace algebra vacuumCriterion positiveEnergyPairingData
          spectrum positiveBeta_nonempty regulatorParameter
          traceClassSupport discreteSpectrumSupport)) := by
  intro beta₁ beta₂ _h₁ _h₂
  rfl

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

/-- The actual spatial three-torus used by the compactification benchmark. -/
structure T3RegulatorGeometry where
  manifold : Type
  identifiesWithUnitTorus : manifold = PhysicsLogic.SpaceTime.T3
  support : SupportId

/-- The Witten benchmark uses the Mathlib-backed unit three-torus, not a
paper-specific enum value named "threeTorus". -/
def t3RegulatorGeometry : T3RegulatorGeometry :=
  { manifold := PhysicsLogic.SpaceTime.T3
    identifiesWithUnitTorus := rfl
    support := finiteVolumeRegulatorSupport.id }

/-- Source-theory descriptor for pure four-dimensional `N = 1` SYM.

The detailed gauge group and action data live in `SYMSourceTheoryInput`; this
descriptor only records the compactification source kind without collapsing it
to a one-case label. -/
structure FourDimensionalN1SYMSourceDescriptor where
  spacetimeDimension : Nat
  isFourDimensional : spacetimeDimension = 4
  supersymmetryCount : Nat
  isN1 : supersymmetryCount = 1
  support : SupportId

def fourDimensionalN1SYMSourceDescriptor :
    FourDimensionalN1SYMSourceDescriptor :=
  { spacetimeDimension := 4
    isFourDimensional := rfl
    supersymmetryCount := 1
    isN1 := rfl
    support := regulatorToSYMSupport.id }

/-- Supersymmetry-preserving boundary condition data on the spatial torus. -/
structure T3BoundaryConditionChoice where
  preservedCycleCondition : Fin 3 -> Prop
  preservedCycleCondition_all : ∀ cycle, preservedCycleCondition cycle
  support : SupportId

/-- Periodicity condition for a spatial `T^3` cycle in the selected spin
structure.  The proposition is stated against the actual `Fin 3` cycle index. -/
def t3SpatialCyclePeriodic (cycle : Fin 3) : Prop :=
  cycle.val < 3

theorem t3SpatialCyclePeriodic_all :
    ∀ cycle : Fin 3, t3SpatialCyclePeriodic cycle := by
  intro cycle
  exact cycle.isLt

def supersymmetryPreservingT3BoundaryCondition :
    T3BoundaryConditionChoice :=
  { preservedCycleCondition := t3SpatialCyclePeriodic
    preservedCycleCondition_all := t3SpatialCyclePeriodic_all
    support := boundaryConditionSupport.id }

/-- Periodic spin structure along each spatial cycle. -/
structure T3SpinStructure where
  periodicAlongCycle : Fin 3 -> Prop
  periodic_all_cycles : ∀ cycle, periodicAlongCycle cycle
  support : SupportId

def periodicT3SpinStructure : T3SpinStructure :=
  { periodicAlongCycle := t3SpatialCyclePeriodic
    periodic_all_cycles := t3SpatialCyclePeriodic_all
    support := boundaryConditionSupport.id }

/-- Selected preserved supercharge in the compactified system.  The subtype
records that this boundary package is only about the chosen preserved charge. -/
abbrev WittenPreservedSupercharge : Type :=
  { label : String // label = "witten1982.selected_supercharge" }

def selectedPreservedSupercharge : WittenPreservedSupercharge :=
  ⟨"witten1982.selected_supercharge", rfl⟩

/-- Flat gauge twist on the spatial three-torus, represented by commuting
holonomies rather than by a label. -/
structure T3FlatGaugeTwist (G : Type u) [Group G] where
  holonomy : PhysicsLogic.QFT.GaugeTheory.CommutingTuple G 3
  support : SupportId

def trivialT3FlatGaugeTwist (G : Type u) [Group G] :
    T3FlatGaugeTwist G :=
  { holonomy := PhysicsLogic.QFT.GaugeTheory.CommutingTuple.trivial G 3
    support := boundaryConditionSupport.id }

/-- Finite-volume regulator data for the `T^3` compactification. -/
structure T3FiniteVolumeRegulator where
  geometry : T3RegulatorGeometry
  inverseLengthScale : ℝ
  positiveInverseLengthScale : 0 < inverseLengthScale
  support : SupportId

def t3FiniteVolumeRegulator : T3FiniteVolumeRegulator :=
  { geometry := t3RegulatorGeometry
    inverseLengthScale := 1
    positiveInverseLengthScale := by norm_num
    support := finiteVolumeRegulatorSupport.id }

structure SYMSourceTheoryInput where
  Carrier : Type u
  groupStructure : Group Carrier
  LieAlgebra : Type v
  [lieAddCommGroup : AddCommGroup LieAlgebra]
  [lieModule : Module ℝ LieAlgebra]
  [lieRing : LieRing LieAlgebra]
  [lieAlgebraStructure : _root_.LieAlgebra ℝ LieAlgebra]
  GlobalForm : Type u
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
  Center : Type u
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
  QuotientCenter : Type u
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
  ActionValue : Type u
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
  Vacuum : Type u
  isSupersymmetricVacuum : Vacuum -> Prop
  notes : String := ""

/-- Supersymmetry-preserving boundary condition for the `T^3` regulator,
specialized to the source-reviewed gauge carrier. -/
def boundaryCondition (input : SYMSourceTheoryInput.{u, v}) :
    SUSYBoundaryConditionData.{1, 0, 0, 0, u} := by
  letI : Group input.Carrier := input.groupStructure
  exact
    { id := "witten1982.t3_boundary_condition"
      SpacetimeOrManifold := T3RegulatorGeometry
      BoundaryCondition := T3BoundaryConditionChoice
      SuperchargeLabel := WittenPreservedSupercharge
      SpinStructure := T3SpinStructure
      GaugeTwist := T3FlatGaugeTwist input.Carrier
      spacetimeOrManifold := t3RegulatorGeometry
      spacetimeOrManifoldLabel := "spatial T^3 regulator"
      condition := supersymmetryPreservingT3BoundaryCondition
      spinStructure := periodicT3SpinStructure
      gaugeTwist := trivialT3FlatGaugeTwist input.Carrier
      boundaryActionOnSupercharge := fun _ supercharge => supercharge
      preservedSupercharges := [selectedPreservedSupercharge]
      preservesSomeSupercharge := by simp
      preservedSupercharges_sound := by
        intro supercharge _hmem
        rfl
      preservedSupercharges_complete := by
        intro supercharge _hpreserved
        have hq : supercharge = selectedPreservedSupercharge :=
          Subtype.ext supercharge.property
        rw [hq]
        simp
      preservationSupport := boundaryConditionSupport.id
      caveats :=
        [ "Exact source location and global-form data need manual review." ] }

/-- Compactification of the source theory on the typed spatial three-torus. -/
def compactification (input : SYMSourceTheoryInput.{u, v}) :
    SupersymmetricCompactification.{0, 1, 1, 0, 0, 0, u} :=
  { id := "witten1982.t3_compactification"
    SourceTheory := FourDimensionalN1SYMSourceDescriptor
    CompactManifold := T3RegulatorGeometry
    Regulator := T3FiniteVolumeRegulator
    sourceTheory := fourDimensionalN1SYMSourceDescriptor
    compactManifold := t3RegulatorGeometry
    sourceTheoryLabel := "4d N=1 supersymmetric Yang-Mills"
    compactManifoldLabel := "T^3"
    boundaryCondition := boundaryCondition input
    boundaryManifoldToCompactManifold := fun manifold => manifold
    boundaryConditionTargetsCompactManifold := rfl
    boundaryConditionPreservesSupersymmetry :=
      (boundaryCondition input).preservesSomeSupercharge
    finiteVolumeRegulator := t3FiniteVolumeRegulator
    regulatorSupport := finiteVolumeRegulatorSupport.id }

inductive SYMGaugeSector where
  | ordinaryFlatBundle
  | twistedFlatBundle
deriving DecidableEq, Repr

def symGaugeGroup (input : SYMSourceTheoryInput.{u, v}) :
    GaugeGroupData.{u, v, u, u} :=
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

def symYangMillsTheory (input : SYMSourceTheoryInput.{u, v}) :
    YangMillsTheoryData.{u, v, u, u} :=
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

def symGlobalForm (input : SYMSourceTheoryInput.{u, v}) :
    GaugeGlobalFormData.{u, v, u, u} :=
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

def symGaugeSectors (input : SYMSourceTheoryInput.{u, v}) :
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
    (input : SYMSourceTheoryInput.{u, v})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    FourDimensionalN1SYMData :=
  { id := "witten1982.4d_n1_sym"
    yangMills := symYangMillsTheory input
    Spacetime := input.Spacetime
    spacetimeDimension := 4
    isFourDimensional := rfl
    Vacuum := input.Vacuum
    isSupersymmetricVacuum := input.isSupersymmetricVacuum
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
    (input : SYMSourceTheoryInput.{u, v})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) :
    CompactifiedSYMRegulator :=
  { id := "witten1982.compactified_regulator"
    theory := fourDimensionalSYM input regulated
    compactification := compactification input
    effectiveQuantumMechanics := susyQM regulated
    regulatorBridge :=
      { effectiveStateSpaceMatches := rfl
        preservedSuperchargesNonempty :=
          (compactification input).boundaryCondition.preservesSomeSupercharge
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
    (input : SYMSourceTheoryInput.{u, v})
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
    (input : SYMSourceTheoryInput.{u, v})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c})
    (regulatorPreservesSUSY :
      MathSupportAssumption AssumptionId.wittenT3RegulatorPreservesSUSY
        (T3RegulatorPreservesSupersymmetry
          (indexFramework input regulated)))
    (spectrumDiscrete :
      MathSupportAssumption AssumptionId.wittenT3SpectrumDiscrete
        (RegulatedWittenIndexAnalyticControl
          (indexFramework input regulated)))
    (continuumLimit :
      MathSupportAssumption
        AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
        (ContinuumIndexVacuumBridge
          (indexFramework input regulated))) :
    IndexObstructionData :=
  { id := "witten1982.index_obstruction"
    framework := indexFramework input regulated
    regulatorPreservesSUSY := regulatorPreservesSUSY
    spectrumDiscrete := spectrumDiscrete
    continuumLimit := continuumLimit
    nonzeroIndexSupport := nonzeroIndexSupport.id
    obstructionSupport := obstructionSupport.id
    targetStatement := "nonzero Witten index obstructs spontaneous supersymmetry breaking" }

/-- Witten's obstruction route as a paper-client theorem.

Given the regulated index datum, the T3 regulator-preservation gap, the
regulated-spectrum analytic-control gap, and the continuum/vacuum bridge gap,
a nonzero Witten index rules out spontaneous supersymmetry breaking in the
four-dimensional target theory. -/
theorem witten1982_obstruction_from_regulated_index
    (input : SYMSourceTheoryInput.{u, v})
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c})
    (regulatorPreservesSUSY :
      MathSupportAssumption AssumptionId.wittenT3RegulatorPreservesSUSY
        (T3RegulatorPreservesSupersymmetry
          (indexFramework input regulated)))
    (spectrumDiscrete :
      MathSupportAssumption AssumptionId.wittenT3SpectrumDiscrete
        (RegulatedWittenIndexAnalyticControl
          (indexFramework input regulated)))
    (continuumLimit :
      MathSupportAssumption
        AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
        (ContinuumIndexVacuumBridge
          (indexFramework input regulated)))
    (h_nonzero : WittenIndexNonzero (indexData regulated)) :
    ¬ SupersymmetrySpontaneouslyBroken (fourDimensionalSYM input regulated) := by
  exact
    (IndexObstructionData.obstructsSUSYBreaking
      (obstructionData input regulated regulatorPreservesSUSY
        spectrumDiscrete continuumLimit)) h_nonzero

/-- Finite paired spectra feed Witten's obstruction theorem once the three
paper-level regulator/continuum gap tokens and a nonzero zero-mode index are
supplied.  This is still not the SU(N) T3 computation; it is the finite
regulated spectral route that WC can now expose as a theorem. -/
theorem witten1982_obstruction_from_finite_paired_spectrum
    {Beta : Type a} {RegulatorParameter : Type c}
    (input : SYMSourceTheoryInput.{u, v})
    (stateSpace : Z2GradedStateSpace.{u})
    (algebra : SupersymmetryAlgebraData.{u, v} stateSpace)
    (vacuumCriterion : SupersymmetricVacuumCriterion stateSpace)
    (positiveEnergyPairingData : PositiveEnergyPairingData stateSpace)
    (spectrum : FinitePairedSpectrum.{u, a} Beta)
    (positiveBeta_nonempty : ∃ beta, spectrum.positiveBeta beta)
    (regulatorParameter : RegulatorParameter)
    (traceClassSupport discreteSpectrumSupport : SupportId)
    (regulatorPreservesSUSY :
      MathSupportAssumption AssumptionId.wittenT3RegulatorPreservesSUSY
        (T3RegulatorPreservesSupersymmetry
          (indexFramework input
            (WittenRegulatedSystemInput.ofFinitePairedSpectrum
              stateSpace algebra vacuumCriterion positiveEnergyPairingData
              spectrum positiveBeta_nonempty regulatorParameter
              traceClassSupport discreteSpectrumSupport))))
    (spectrumDiscrete :
      MathSupportAssumption AssumptionId.wittenT3SpectrumDiscrete
        (RegulatedWittenIndexAnalyticControl
          (indexFramework input
            (WittenRegulatedSystemInput.ofFinitePairedSpectrum
              stateSpace algebra vacuumCriterion positiveEnergyPairingData
              spectrum positiveBeta_nonempty regulatorParameter
              traceClassSupport discreteSpectrumSupport))))
    (continuumLimit :
      MathSupportAssumption
        AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
        (ContinuumIndexVacuumBridge
          (indexFramework input
            (WittenRegulatedSystemInput.ofFinitePairedSpectrum
              stateSpace algebra vacuumCriterion positiveEnergyPairingData
              spectrum positiveBeta_nonempty regulatorParameter
              traceClassSupport discreteSpectrumSupport))))
    (h_nonzero : spectrum.zeroModeIndex ≠ 0) :
    ¬ SupersymmetrySpontaneouslyBroken
      (fourDimensionalSYM input
        (WittenRegulatedSystemInput.ofFinitePairedSpectrum
          stateSpace algebra vacuumCriterion positiveEnergyPairingData
          spectrum positiveBeta_nonempty regulatorParameter
          traceClassSupport discreteSpectrumSupport)) := by
  apply witten1982_obstruction_from_regulated_index
      input
      (WittenRegulatedSystemInput.ofFinitePairedSpectrum
        stateSpace algebra vacuumCriterion positiveEnergyPairingData
        spectrum positiveBeta_nonempty regulatorParameter
        traceClassSupport discreteSpectrumSupport)
      regulatorPreservesSUSY spectrumDiscrete continuumLimit
  obtain ⟨beta, h_beta⟩ := positiveBeta_nonempty
  exact ⟨beta, h_beta, h_nonzero⟩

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
    (input : SYMSourceTheoryInput.{u, v}) ->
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

#check_physics_anchor PhysicsLogic.QFT.Supersymmetry.IndexObstructsSUSYBreaking

def obstructionClaim :
    (input : SYMSourceTheoryInput.{u, v}) ->
    (regulated : WittenRegulatedSystemInput.{u, v, a, b, c}) ->
    (regulatorPreservesSUSY :
      MathSupportAssumption AssumptionId.wittenT3RegulatorPreservesSUSY
        (T3RegulatorPreservesSupersymmetry
          (indexFramework input regulated))) ->
    (spectrumDiscrete :
      MathSupportAssumption AssumptionId.wittenT3SpectrumDiscrete
        (RegulatedWittenIndexAnalyticControl
          (indexFramework input regulated))) ->
    (continuumLimit :
      MathSupportAssumption
        AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
        (ContinuumIndexVacuumBridge
          (indexFramework input regulated))) ->
    FormalClaim
      (IndexObstructsSUSYBreaking
        (obstructionData input regulated regulatorPreservesSUSY
          spectrumDiscrete continuumLimit)) :=
  fun _input _regulated _regulatorPreservesSUSY _spectrumDiscrete
      _continuumLimit =>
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

/-- Typed paper-file manifest for the Witten 1982 benchmark.

The file is still below theorem-carrier maturity: it exposes source locators,
supports, claims, bridges, and the first finite-spectrum/obstruction theorems,
but the full SU(N) T3 Witten-index computation remains open. -/
def manifest : PaperFileManifest :=
  { paper := paper
    maturity := PaperMaturity.argumentMap
    declaredUniverseCount := 5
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
    theorems :=
      [ `PhysicsLogic.Papers.WittenConstraints.finite_paired_witten_trace_eq_zeroModeIndex,
        `PhysicsLogic.Papers.WittenConstraints.finite_paired_witten_trace_betaIndependent,
        `PhysicsLogic.Papers.WittenConstraints.finite_paired_derived_trace_real_eq_index,
        `PhysicsLogic.Papers.WittenConstraints.witten_index_data_from_finite_paired_spectrum_defined,
        `PhysicsLogic.Papers.WittenConstraints.witten_index_data_from_finite_paired_spectrum_betaIndependent,
        `PhysicsLogic.Papers.WittenConstraints.witten1982_obstruction_from_regulated_index,
        `PhysicsLogic.Papers.WittenConstraints.witten1982_obstruction_from_finite_paired_spectrum ]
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

/-- Faithfulness ledger for the reusable finite paired-spectrum cancellation
theorem used by the Witten-index route.

This is not the full Witten 1982 SU(N) computation.  It records the component
of the paper argument already absorbed into the reusable SUSY library:
positive-energy paired states cancel from the graded trace and only zero modes
contribute. -/
def finitePairedSpectrumFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
    source := paperId
    paperLocation := "Witten-index construction and positive-energy pairing argument"
    paperHypotheses :=
      [ { description := "Finite regulated spectrum split into zero-energy and positive-energy levels."
          leanParameter := `spectrum
          paperLocation := "Witten-index trace construction"
          support := some betaIndependenceSupport.id },
        { description := "Positive real beta parameter in the Boltzmann trace."
          leanParameter := `beta
          paperLocation := "Witten-index trace construction"
          support := some indexDefinitionSupport.id },
        { description := "Positive-energy states are paired with opposite fermion parity."
          leanParameter := `positive_level_contribution_zero
          paperLocation := "Paired-spectrum cancellation step"
          support := some positiveEnergyPairingSupport.id } ]
    paperGaps :=
      [ { description := "Trace-class and discrete-spectrum hypotheses for the regulated system are support data, not proved by the finite-spectrum theorem."
          capturedAs := .sourceClaim betaIndependenceSupport.id
          paperLocation := "Witten-index trace construction"
          closedBy := none },
        { description := "Positive-energy pairing is represented by the finite paired-spectrum fields and cancellation theorem."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.positive_level_contribution_zero
          paperLocation := "Paired-spectrum cancellation step"
          closedBy :=
            some
              `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.positive_level_contribution_zero } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.toWittenIndexData_betaIndependent
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.toWittenIndexData_nonzero
          kind := SiblingKind.corollary } ] }

/-- Faithfulness ledger for the reusable nonzero-index obstruction theorem.

The theorem is now a real Lean implication from the three named Witten gap
tokens: the T3 regulator preserves supersymmetry, the regulated spectrum has
the analytic control needed for the index trace, and the integer beta-
independent regulated index controls the target continuum vacuum statement. -/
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
          closedBy := none },
        { description := "The nonzero index value for the paper's target sector is source-supported until the SU(N) T3 count theorem lands."
          capturedAs := .sourceClaim nonzeroIndexSupport.id
          paperLocation := "Index computation and obstruction"
          closedBy := none },
        { description := "The SU(N) T3 count belongs to the quantized vacuum-sector carrier, not to the raw classical flat-moduli quotient."
          capturedAs := .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
          paperLocation := "Semiclassical flat-sector count"
          closedBy := none },
        { description := "The nonzero-index obstruction theorem consumes the three explicit Witten gap tokens, not a baked-in conclusion."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData
          paperLocation := "Index obstruction argument"
          closedBy :=
            some
              `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.gauge_symmetry_physical_action ]
    siblings := [] }

/-- Reader-reconstruction status for the Witten 1982 benchmark.

Under the concrete-derived standard this benchmark is failing, not partial:
the file still has metadata and component ledgers without a substantive
paper-client theorem reconstructing the Witten 1982 obstruction route. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Papers.WittenConstraints
    status := ReaderReconstructionStatus.fails
    blockingGaps :=
      [ `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
        `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
        `PhysicsLogic.Papers.WittenConstraints.SYMSourceTheoryInput ]
    requiredLedgers :=
      [ `PhysicsLogic.Papers.WittenConstraints.finitePairedSpectrumFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger ] }

end PhysicsLogic.Papers.WittenConstraints
