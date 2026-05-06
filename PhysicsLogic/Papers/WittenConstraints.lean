import PhysicsLogic.Assumptions
import PhysicsLogic.Examples.SU2T3VacuumSector
import PhysicsLogic.Examples.SUSYHarmonicOscillator
import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.GaugeTheory.FlatConnectionsOnTori
import PhysicsLogic.QFT.Supersymmetry
import PhysicsLogic.QFT.Supersymmetry.WittenIndex
import PhysicsLogic.SpaceTime.Tori

/-!
# Witten, "Constraints on Supersymmetry Breaking" (1982)

This benchmark is the main reconstruction stress test for the project.  The
Lean declarations below expose the paper's index argument as boundary-condition
data, finite paired-spectrum cancellation, quantized-sector reduction,
analytic-control transport, and the vacuum obstruction chain.  Still-open
regulator, SU(N), and continuum steps are kept as explicit gaps rather than
hidden in prose.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic
open PhysicsLogic.Examples.SU2T3VacuumSector
open PhysicsLogic.QFT.GaugeTheory
open PhysicsLogic.Examples.SUSYHarmonicOscillator
open PhysicsLogic.QFT.Supersymmetry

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

/-- Periodic spin structure on the three spatial cycles. -/
abbrev PeriodicT3SpinStructure : Type :=
  PeriodicSpinStructureData (Fin 3) UnitAddCircle

def periodicT3SpinStructure : PeriodicT3SpinStructure :=
  { spinHolonomy := fun _ => 0
    spinHolonomy_periodic := by intro cycle; rfl }

/-- Trivial gauge twist on the three spatial cycles. -/
abbrev TrivialT3GaugeTwist : Type :=
  TrivialGaugeTwistData (Fin 3) UnitAddCircle

def trivialT3GaugeTwist : TrivialT3GaugeTwist :=
  { gaugeHolonomy := fun _ => 0
    gaugeHolonomy_trivial := by intro cycle; rfl }

/-- Periodic spatial boundary data acting on four-dimensional `N = 1`
supercharges.  The action law is the Lean-visible fixed-point equation used by
the paper reconstruction harness. -/
abbrev PeriodicT3SUSYBoundaryAction : Type :=
  PeriodicSpatialSUSYBoundaryActionData
    (Fin 3) UnitAddCircle UnitAddCircle WittenPreservedSupercharge

def periodicT3SUSYBoundaryAction : PeriodicT3SUSYBoundaryAction :=
  { spinStructure := periodicT3SpinStructure
    gaugeTwist := trivialT3GaugeTwist
    actionOnSupercharge := fun supercharge => supercharge
    actionOnSupercharge_fixed := by intro supercharge; rfl }

def periodicT3BoundaryAction
    (boundary : PeriodicT3SUSYBoundaryAction)
    (supercharge : WittenPreservedSupercharge) :
    WittenPreservedSupercharge :=
  boundary.actionOnSupercharge supercharge

/-- The periodic `T^3` supersymmetric boundary condition as a reusable
`SUSYBoundaryConditionData` object. -/
def t3PeriodicSUSYBoundaryCondition : SUSYBoundaryConditionData where
  id := "witten1982.t3.periodic_susy_boundary_condition"
  SpacetimeOrManifold := PhysicsLogic.SpaceTime.T3
  BoundaryCondition := PeriodicT3SUSYBoundaryAction
  SuperchargeLabel := WittenPreservedSupercharge
  SpinStructure := PeriodicT3SpinStructure
  GaugeTwist := TrivialT3GaugeTwist
  spacetimeOrManifold := (0 : PhysicsLogic.SpaceTime.T3)
  spacetimeOrManifoldLabel := "T^3"
  condition := periodicT3SUSYBoundaryAction
  spinStructure := periodicT3SpinStructure
  gaugeTwist := trivialT3GaugeTwist
  boundaryActionOnSupercharge := periodicT3BoundaryAction
  preservedSuperchargeWitness := WittenPreservedSupercharge
  preservedSuperchargeLabel := fun supercharge => supercharge
  preservedSupercharge_fixed := by
    intro supercharge
    exact periodicT3SUSYBoundaryAction.actionOnSupercharge_fixed supercharge
  selectedPreservedSupercharge := FourDimensionalN1Supercharge.q 0
  preservedSupercharges_complete := by
    intro supercharge _h_fixed
    exact ⟨supercharge, rfl⟩
  preservationSupport := boundaryConditionSupport.id

theorem t3PeriodicBoundaryAction_fixed
    (supercharge : WittenPreservedSupercharge) :
    t3PeriodicSUSYBoundaryCondition.boundaryActionOnSupercharge
      t3PeriodicSUSYBoundaryCondition.condition supercharge =
      supercharge :=
  t3PeriodicSUSYBoundaryCondition.preservedSupercharge_fixed supercharge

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

def t3PeriodicSuperchargeEnumeration :
    PreservedSuperchargeEnumeration t3PeriodicSUSYBoundaryCondition :=
  { labels := t3PreservedSupercharges
    listed_fixed := by
      intro supercharge _h_mem
      exact t3PeriodicBoundaryAction_fixed supercharge
    complete := by
      intro supercharge _h_fixed
      exact t3PreservedSupercharges_complete supercharge }

structure T3BoundarySuperchargeStep where
  boundaryCondition : SUSYBoundaryConditionData
  boundaryConditionIsPeriodic :
    boundaryCondition = t3PeriodicSUSYBoundaryCondition
  spinHolonomyPeriodic :
    ∀ cycle,
      t3PeriodicSUSYBoundaryCondition.condition.spinStructure.spinHolonomy
        cycle = 0
  gaugeHolonomyTrivial :
    ∀ cycle,
      t3PeriodicSUSYBoundaryCondition.condition.gaugeTwist.gaugeHolonomy
        cycle = 0
  preservedSupercharges :
    PreservedSuperchargeEnumeration t3PeriodicSUSYBoundaryCondition
  everyCandidateSuperchargeFixed :
    ∀ supercharge : WittenPreservedSupercharge,
      t3PeriodicSUSYBoundaryCondition.boundaryActionOnSupercharge
        t3PeriodicSUSYBoundaryCondition.condition supercharge =
        supercharge
  preservedSuperchargesComplete :
    ∀ supercharge : WittenPreservedSupercharge,
      supercharge ∈ preservedSupercharges.labels

def t3BoundarySuperchargeStep : T3BoundarySuperchargeStep :=
  { boundaryCondition := t3PeriodicSUSYBoundaryCondition
    boundaryConditionIsPeriodic := rfl
    spinHolonomyPeriodic :=
      periodicT3SpinStructure.spinHolonomy_periodic
    gaugeHolonomyTrivial :=
      trivialT3GaugeTwist.gaugeHolonomy_trivial
    preservedSupercharges := t3PeriodicSuperchargeEnumeration
    everyCandidateSuperchargeFixed := t3PeriodicBoundaryAction_fixed
    preservedSuperchargesComplete := t3PreservedSupercharges_complete }

structure FiniteCutoffWittenTraceStep
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) where
  groundStateSpectrum :
    FiniteBlockGroundStateSpectrum PositiveOscillatorBeta
  groundStateSpectrum_eq_cutoff :
    groundStateSpectrum = cutoffGroundStateSpectrum cutoff
  traceEqualsZeroModeIndex :
    (groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta =
      ((groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex : ℝ)
  zeroModeIndex_eq_one :
    (groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex =
      (1 : Int)
  zeroModeIndex_ne_zero :
    (groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0
  trace_ne_zero :
    (groundStateSpectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta ≠ 0
  groundStateFromTrace :
    ∃ state : groundStateSpectrum.State,
      groundStateSpectrum.zeroEnergyCondition state ∧
        groundStateSpectrum.IsZeroModeState state
  traceCancellation :
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
      (1 : ℝ)
  zeroEnergyState :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state)

noncomputable def finiteCutoffWittenTraceStep
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    FiniteCutoffWittenTraceStep beta cutoff :=
  let ground := cutoffGroundStateSpectrum cutoff
  have h_trace_index :
      (ground.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta =
        ((ground.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex : ℝ) :=
    (cutoffBlockPairedSpectrum cutoff).gradedTraceReal_eq_zeroModeIndex_from_blocks beta
  have h_index_one :
      (ground.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex =
        (1 : Int) :=
    cutoffBlockPairedSpectrum_zeroModeIndex_eq_one cutoff
  have h_index_ne :
      (ground.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 := by
    rw [h_index_one]
    norm_num
  have h_trace_ne :
      (ground.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta ≠ 0 := by
    rw [h_trace_index, h_index_one]
    norm_num
  { groundStateSpectrum := ground
    groundStateSpectrum_eq_cutoff := rfl
    traceEqualsZeroModeIndex := h_trace_index
    zeroModeIndex_eq_one := h_index_one
    zeroModeIndex_ne_zero := h_index_ne
    trace_ne_zero := h_trace_ne
    groundStateFromTrace :=
      ground.zeroEnergyState_of_gradedTraceReal_ne_zero beta h_trace_ne
    traceCancellation := cutoffBlockPairedSpectrum_trace_eq_one beta cutoff
    zeroEnergyState := cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState beta cutoff }

structure SU2T3VacuumSectorStep where
  sectorGaugeRankLabeling : GaugeRankSectorLabeling su2QuantizedVacuumSectorT3 2
  sectorRankModel :
    GaugeRankQuantizedVacuumSectorModel su2QuantizedVacuumSectorT3 2
  sectorCount : QuantizedVacuumSectorCount su2QuantizedVacuumSectorT3
  sectorCount_eq_two : sectorCount.count = 2
  classicalProjectionBoundary :
    ∀ sector : su2QuantizedVacuumSectorT3.Sector,
      su2QuantizedVacuumSectorT3.classicalFlatConnection sector =
        trivialSU2FlatConnectionT3

noncomputable def su2T3VacuumSectorStep : SU2T3VacuumSectorStep :=
  { sectorGaugeRankLabeling :=
      su2QuantizedVacuumSectorT3_gaugeRankLabeling
    sectorRankModel :=
      su2QuantizedVacuumSectorT3_rankModel
    sectorCount := su2QuantizedVacuumSectorT3_count
    sectorCount_eq_two := rfl
    classicalProjectionBoundary :=
      su2QuantizedVacuumSectorT3_classical_projection_constant }

structure SUNSectorCountSourceBoundary
    (framework : WittenIndexFramework) where
  gaugeRank : ℕ
  t3Reduction :
    RankedQuantizedVacuumSectorIndexReduction framework 3
  sectorModel :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    GaugeRankQuantizedVacuumSectorModel t3Reduction.quantizedSector gaugeRank
  sectorModelSupportMatches :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    sectorModel.support = sunVacuumSectorCountSupport.id
  t3RepresentativeModel :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    GaugeRankT3ClassicalRepresentativeModel
      t3Reduction.quantizedSector gaugeRank
  t3RepresentativeModelSupportMatches :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    t3RepresentativeModel.support = sunVacuumSectorCountSupport.id
  flatTorusQuantizationBoundary :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
      t3Reduction.quantizedSector gaugeRank
  flatTorusQuantizationModelMatches :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    flatTorusQuantizationBoundary.rankModel = sectorModel
  flatTorusQuantizationSupportDependencies :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    flatTorusQuantizationBoundary.supportDependencies =
      [ t3FlatHolonomyModuliSupport.id,
        t3FlatSectorQuantizationSupport.id,
        sunVacuumSectorCountSupport.id ]
  sectorCountCertificate :
    SUNQuantizedVacuumSectorCountCertificate t3Reduction gaugeRank
  certificateModelMatchesBoundary :
    letI : Group t3Reduction.GaugeGroup := t3Reduction.gaugeGroupStructure
    sectorCountCertificate.sectorModel = sectorModel
  certificateSupportMatches :
    sectorCountCertificate.support = sunVacuumSectorCountSupport.id

namespace SUNSectorCountSourceBoundary

def toIndexReduction
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    SUNQuantizedVacuumSectorIndexReduction framework :=
  { gaugeRank := boundary.gaugeRank
    t3Reduction := boundary.t3Reduction
    sectorCountCertificate := boundary.sectorCountCertificate
    rankSupport := sunVacuumSectorCountSupport.id }

theorem toIndexReduction_rankSupport
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    (boundary.toIndexReduction).rankSupport =
      sunVacuumSectorCountSupport.id :=
  rfl

theorem certificateSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.sectorCountCertificate.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  rw [boundary.certificateSupportMatches]
  rfl

theorem sectorModelSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [boundary.sectorModelSupportMatches]
  rfl

theorem t3RepresentativeModelSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3RepresentativeModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [boundary.t3RepresentativeModelSupportMatches]
  rfl

theorem t3RepresentativeModel_card_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.t3RepresentativeModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.t3RepresentativeModel.card_eq_gaugeRank

theorem classicalProjection_eq_t3Representative
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        FlatModuli.t3TripleQuotientEquiv boundary.t3Reduction.GaugeGroup
          (boundary.t3RepresentativeModel.representative
            (boundary.t3RepresentativeModel.labeling.sectorEquivGaugeLabels sector)) := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  intro sector
  exact
    boundary.t3RepresentativeModel.classicalProjection_eq_tripleRepresentative
      sector

theorem flatTorusQuantizationBoundaryModel_eq_sectorModel
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.rankModel =
      boundary.sectorModel := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.flatTorusQuantizationModelMatches

theorem flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.supportDependencies =
      [ t3FlatHolonomyModuliSupport.id,
        t3FlatSectorQuantizationSupport.id,
        sunVacuumSectorCountSupport.id ] := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.flatTorusQuantizationSupportDependencies

theorem flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.classicalHolonomyCarrier =
      CommutingTuple boundary.t3Reduction.GaugeGroup 3 := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.flatTorusQuantizationBoundary.classicalHolonomyCarrier_eq_commutingTuple

theorem flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.flatTorusQuantizationBoundary.classicalModuliCarrier =
      FlatModuli boundary.t3Reduction.GaugeGroup 3 := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.flatTorusQuantizationBoundary.classicalModuliCarrier_eq_flatModuli

theorem certificateModel_eq_boundaryModel
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel =
      boundary.sectorModel := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.certificateModelMatchesBoundary

theorem certificateModelSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [boundary.certificateModel_eq_boundaryModel]
  exact boundary.sectorModelSupport_eq_assumption

theorem certificateLabeling_eq_model
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
      boundary.sectorCountCertificate =
      boundary.sectorModel.labeling := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness]
  rw [SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness]
  exact congrArg GaugeRankQuantizedVacuumSectorModel.labeling
    boundary.certificateModelMatchesBoundary

theorem certificateModelCount_eq_indexComputationCount
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorCountCertificate.sectorModel.toCount =
      boundary.t3Reduction.indexComputation.sectorCount := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.sectorCountCertificate.sectorModel_toCount_eq_indexComputationCount

theorem sectorModelCount_eq_indexComputationCount
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.sectorModel.toCount =
      boundary.t3Reduction.indexComputation.sectorCount := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  rw [← boundary.certificateModel_eq_boundaryModel]
  exact boundary.certificateModelCount_eq_indexComputationCount

theorem indexComputationSectorCountSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3Reduction.indexComputation.sectorCount.support =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  calc
    boundary.t3Reduction.indexComputation.sectorCount.support =
        boundary.sectorCountCertificate.support :=
      boundary.sectorCountCertificate.indexComputationSectorCountSupport_eq_support
    _ = mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN :=
      boundary.certificateSupport_eq_assumption

theorem sectorModel_card_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.sectorModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.sectorModel.card_eq_gaugeRank

theorem certificateModel_card_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
      boundary.sectorCountCertificate.sectorModel.toCount.sectorFintype
    Fintype.card boundary.t3Reduction.quantizedSector.Sector =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.sectorCountCertificate.sectorModel_card_eq_gaugeRank

theorem sectorModel_classicalProjection_eq_base
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        boundary.sectorModel.classicalBase := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  intro sector
  exact boundary.sectorModel.classicalProjection_eq_base sector

theorem certificateModel_classicalProjection_eq_base
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
      boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
        boundary.sectorCountCertificate.sectorModel.classicalBase := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact
    boundary.sectorCountCertificate.sectorModel_classicalProjection_eq_base

theorem sectorCount_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    letI : Group boundary.t3Reduction.GaugeGroup :=
      boundary.t3Reduction.gaugeGroupStructure
    boundary.t3Reduction.indexComputation.sectorCount.count =
      boundary.gaugeRank := by
  letI : Group boundary.t3Reduction.GaugeGroup :=
    boundary.t3Reduction.gaugeGroupStructure
  exact boundary.sectorCountCertificate.sectorCount_eq_gaugeRank

theorem sectorRank_eq_gaugeRank
    {framework : WittenIndexFramework}
    (boundary : SUNSectorCountSourceBoundary framework) :
    boundary.t3Reduction.rank = boundary.gaugeRank :=
  boundary.sectorCountCertificate.sectorRank_eq_gaugeRank

end SUNSectorCountSourceBoundary

structure T3RegulatorPreservationSourceBoundary
    (framework : WittenIndexFramework) where
  preservation :
    T3RegulatorPreservesSupersymmetry framework
  bridgeSupport : SupportId
  bridgeSupportMatches :
    bridgeSupport = regulatorToSYMSupport.id
  regulatorBridgeSupportMatches :
    framework.regulator.regulatorBridge.bridgeSupport = bridgeSupport
  finiteVolumeSupportMatches :
    framework.regulator.regulatorBridge.finiteVolumeSupport =
      finiteVolumeRegulatorSupport.id
  boundaryConditionSupportMatches :
    framework.regulator.regulatorBridge.boundaryConditionSupport =
      boundaryConditionSupport.id
  assumptionSupport : SupportId
  assumptionSupportMatches :
    assumptionSupport = t3RegulatorPreservationSupport.id

namespace T3RegulatorPreservationSourceBoundary

def fromFrameworkSupport
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    T3RegulatorPreservationSourceBoundary framework :=
  { preservation :=
      WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework
    bridgeSupport := framework.regulator.regulatorBridge.bridgeSupport
    bridgeSupportMatches := bridgeSupportMatches
    regulatorBridgeSupportMatches := rfl
    finiteVolumeSupportMatches := finiteVolumeSupportMatches
    boundaryConditionSupportMatches := boundaryConditionSupportMatches
    assumptionSupport := t3RegulatorPreservationSupport.id
    assumptionSupportMatches := rfl }

def toPreservation
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    T3RegulatorPreservesSupersymmetry framework :=
  boundary.preservation

theorem fromFrameworkSupport_toPreservation
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    (fromFrameworkSupport bridgeSupportMatches finiteVolumeSupportMatches
      boundaryConditionSupportMatches).toPreservation =
      WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework :=
  rfl

theorem bridgeSupport_eq_regulatorToSYM
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    boundary.bridgeSupport = regulatorToSYMSupport.id :=
  boundary.bridgeSupportMatches

theorem regulatorBridgeSupport_eq_boundary
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.bridgeSupport =
      boundary.bridgeSupport :=
  boundary.regulatorBridgeSupportMatches

theorem regulatorBridgeSupport_eq_regulatorToSYM
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.bridgeSupport =
      regulatorToSYMSupport.id := by
  rw [boundary.regulatorBridgeSupport_eq_boundary,
    boundary.bridgeSupport_eq_regulatorToSYM]

theorem finiteVolumeSupport_eq_regulator
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.finiteVolumeSupport =
      finiteVolumeRegulatorSupport.id :=
  boundary.finiteVolumeSupportMatches

theorem boundaryConditionSupport_eq_t3Boundary
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.boundaryConditionSupport =
      boundaryConditionSupport.id :=
  boundary.boundaryConditionSupportMatches

theorem regulatorBridgeSupportDependencies_eq_paperSupports
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.regulatorBridge.supportDependencies =
      [finiteVolumeRegulatorSupport.id, boundaryConditionSupport.id,
        regulatorToSYMSupport.id] := by
  simp [RegulatorBridgeData.supportDependencies,
    boundary.finiteVolumeSupport_eq_regulator,
    boundary.boundaryConditionSupport_eq_t3Boundary,
    boundary.regulatorBridgeSupport_eq_regulatorToSYM]

theorem fromFrameworkSupport_supportDependencies_eq_paperSupports
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    framework.regulator.regulatorBridge.supportDependencies =
      [finiteVolumeRegulatorSupport.id, boundaryConditionSupport.id,
        regulatorToSYMSupport.id] :=
  (fromFrameworkSupport bridgeSupportMatches finiteVolumeSupportMatches
    boundaryConditionSupportMatches).regulatorBridgeSupportDependencies_eq_paperSupports

theorem assumptionSupport_eq_assumption
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    boundary.assumptionSupport =
      mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY := by
  rw [boundary.assumptionSupportMatches]
  rfl

theorem fromFrameworkSupport_assumptionSupport_eq_assumption
    {framework : WittenIndexFramework}
    (bridgeSupportMatches :
      framework.regulator.regulatorBridge.bridgeSupport =
        regulatorToSYMSupport.id)
    (finiteVolumeSupportMatches :
      framework.regulator.regulatorBridge.finiteVolumeSupport =
        finiteVolumeRegulatorSupport.id)
    (boundaryConditionSupportMatches :
      framework.regulator.regulatorBridge.boundaryConditionSupport =
        boundaryConditionSupport.id) :
    (fromFrameworkSupport bridgeSupportMatches finiteVolumeSupportMatches
      boundaryConditionSupportMatches).assumptionSupport =
      mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY :=
  rfl

theorem regulatorTheoryMatches
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.theory = framework.theory :=
  boundary.preservation.regulatorTheoryMatches

theorem indexSystemMatchesEffectiveQuantumMechanics
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.indexData.system =
      framework.regulator.effectiveQuantumMechanics :=
  boundary.preservation.indexSystemMatchesEffectiveQuantumMechanics

theorem effectiveStateSpaceMatches
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.regulator.theory.algebraStateSpace :=
  boundary.preservation.effectiveStateSpaceMatches

theorem indexSystemStateSpaceMatchesTargetTheory
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.indexData.system.stateSpace =
      framework.theory.algebraStateSpace :=
  boundary.preservation.indexSystemStateSpaceMatchesTargetTheory

theorem selectedPreservedSuperchargeFixed
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
      framework.regulator.compactification.boundaryCondition.condition
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge :=
  boundary.preservation.selectedPreservedSuperchargeFixed

theorem selectedBoundarySuperchargeMapsToIndexSupercharge
    {framework : WittenIndexFramework}
    (boundary : T3RegulatorPreservationSourceBoundary framework) :
    framework.boundarySuperchargeToIndexSupercharge
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.indexData.system.algebra.selectedSupercharge :=
  boundary.preservation.selectedBoundarySuperchargeMapsToIndexSupercharge

end T3RegulatorPreservationSourceBoundary

structure T3AnalyticControlSourceBoundary
    (data : IndexObstructionData) where
  analyticData : RegulatedWittenIndexAnalyticData data.framework
  analyticDataMatches : analyticData = data.analyticData
  definitionSupportMatches :
    data.framework.support.definitionSupport = indexDefinitionSupport.id
  spectralSupportMatches :
    data.framework.support.spectralSupport = t3SpectrumDiscreteSupport.id
  deformationSupportMatches :
    data.framework.support.deformationSupport = betaIndependenceSupport.id
  pairingSupportMatches :
    data.framework.support.pairingSupport = positiveEnergyPairingSupport.id
  analyticControlSupportMatches :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id

namespace T3AnalyticControlSourceBoundary

def toAnalyticData
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    RegulatedWittenIndexAnalyticData data.framework :=
  boundary.analyticData

def toAnalyticControl
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    RegulatedWittenIndexAnalyticControl data.framework :=
  boundary.analyticData.toAnalyticControl

theorem analyticData_eq_data
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticData = data.analyticData :=
  boundary.analyticDataMatches

theorem analyticControl_eq_data
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticControl = data.analyticControl := by
  unfold toAnalyticControl IndexObstructionData.analyticControl
  rw [boundary.analyticDataMatches]

theorem analyticSupportBoundary_eq_data
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticData.supportBoundary =
      data.analyticSupportBoundary := by
  unfold IndexObstructionData.analyticSupportBoundary
  rw [boundary.analyticData_eq_data]

theorem analyticSupportBoundary_eq_framework
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    boundary.toAnalyticData.supportBoundary =
      data.framework.analyticSupportBoundary := by
  rw [boundary.analyticData_eq_data]

theorem definitionSupport_eq_indexDefinition
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.definitionSupport = indexDefinitionSupport.id := by
  calc
    data.framework.indexData.definitionSupport =
        data.framework.support.definitionSupport :=
      boundary.analyticData.supportBoundary.definitionSupportMatches
    _ = indexDefinitionSupport.id := boundary.definitionSupportMatches

theorem traceSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.traceSupport = t3SpectrumDiscreteSupport.id := by
  calc
    data.framework.indexData.traceSupport =
        data.framework.support.spectralSupport :=
      boundary.analyticData.supportBoundary.traceSupportMatches
    _ = t3SpectrumDiscreteSupport.id := boundary.spectralSupportMatches

theorem betaSupport_eq_betaIndependence
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.betaIndependenceSupport =
      betaIndependenceSupport.id := by
  calc
    data.framework.indexData.betaIndependenceSupport =
        data.framework.support.deformationSupport :=
      boundary.analyticData.supportBoundary.betaIndependenceSupportMatches
    _ = betaIndependenceSupport.id := boundary.deformationSupportMatches

theorem pairingSupport_eq_positiveEnergyPairing
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.framework.indexData.positiveEnergyPairingSupport =
      positiveEnergyPairingSupport.id := by
  calc
    data.framework.indexData.positiveEnergyPairingSupport =
        data.framework.support.pairingSupport :=
      boundary.analyticData.supportBoundary.positiveEnergyPairingSupportMatches
    _ = positiveEnergyPairingSupport.id := boundary.pairingSupportMatches

theorem analyticControlSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data) :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id :=
  boundary.analyticControlSupportMatches

theorem traceFormula
    {data : IndexObstructionData}
    (boundary : T3AnalyticControlSourceBoundary data)
    (beta : data.framework.indexData.Beta)
    (h_beta : 0 < data.framework.indexData.betaValue beta) :
    data.framework.indexData.traceValue
        (data.framework.indexData.traceExpressionAt beta) =
      data.framework.indexData.indexValue beta :=
  boundary.analyticData.traceFormula beta h_beta

end T3AnalyticControlSourceBoundary

structure IndexObstructionSupportSourceBoundary
    (data : IndexObstructionData) where
  nonzeroIndexSupportMatches :
    data.nonzeroIndexSupport = nonzeroIndexSupport.id
  obstructionSupportMatches :
    data.obstructionSupport = obstructionSupport.id
  regulatorPreservesSupportMatches :
    data.regulatorPreservesSupport = t3RegulatorPreservationSupport.id
  analyticControlSupportMatches :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id
  continuumBridgeSupportMatches :
    data.continuumBridgeSupport = continuumVacuumBridgeSupport.id

namespace IndexObstructionSupportSourceBoundary

theorem nonzeroIndexSupport_eq_source
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.nonzeroIndexSupport = nonzeroIndexSupport.id :=
  boundary.nonzeroIndexSupportMatches

theorem obstructionSupport_eq_source
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.obstructionSupport = obstructionSupport.id :=
  boundary.obstructionSupportMatches

theorem regulatorPreservesSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.regulatorPreservesSupport = t3RegulatorPreservationSupport.id :=
  boundary.regulatorPreservesSupportMatches

theorem analyticControlSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.analyticControlSupport = t3SpectrumDiscreteSupport.id :=
  boundary.analyticControlSupportMatches

theorem continuumBridgeSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.continuumBridgeSupport = continuumVacuumBridgeSupport.id :=
  boundary.continuumBridgeSupportMatches

theorem supportDependencies_eq_paperSupports
    {data : IndexObstructionData}
    (boundary : IndexObstructionSupportSourceBoundary data) :
    data.supportDependencies =
      [ nonzeroIndexSupport.id,
        obstructionSupport.id,
        t3RegulatorPreservationSupport.id,
        t3SpectrumDiscreteSupport.id,
        continuumVacuumBridgeSupport.id ] := by
  simp [IndexObstructionData.supportDependencies,
    boundary.nonzeroIndexSupport_eq_source,
    boundary.obstructionSupport_eq_source,
    boundary.regulatorPreservesSupport_eq_assumption,
    boundary.analyticControlSupport_eq_assumption,
    boundary.continuumBridgeSupport_eq_assumption]

end IndexObstructionSupportSourceBoundary

structure ContinuumVacuumBridgeSourceBoundary
    (data : IndexObstructionData) where
  continuumBridge : ContinuumIndexVacuumBridge data.framework
  continuumBridgeMatches : continuumBridge = data.continuumBridge
  regulatedVacuumTransfer : RegulatedToTargetVacuumTransfer data.framework
  transferMatches :
    regulatedVacuumTransfer = data.continuumBridge.targetVacuumTransfer
  continuumBridgeSupportMatches :
    data.continuumBridgeSupport = continuumVacuumBridgeSupport.id
  transferContinuumSupportMatches :
    regulatedVacuumTransfer.continuumTransferSupport =
      continuumVacuumBridgeSupport.id
  transferRegulatedVacuumSupportMatches :
    regulatedVacuumTransfer.regulatedVacuumSupport = obstructionSupport.id

namespace ContinuumVacuumBridgeSourceBoundary

def toContinuumBridge
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    ContinuumIndexVacuumBridge data.framework :=
  boundary.continuumBridge

def toTargetVacuumTransfer
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    RegulatedToTargetVacuumTransfer data.framework :=
  boundary.regulatedVacuumTransfer

theorem continuumBridge_eq_data
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    boundary.toContinuumBridge = data.continuumBridge :=
  boundary.continuumBridgeMatches

theorem targetVacuumTransfer_eq_data
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    boundary.toTargetVacuumTransfer =
      data.continuumBridge.targetVacuumTransfer :=
  boundary.transferMatches

theorem transferSupportDependencies_eq_data
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    boundary.toTargetVacuumTransfer.supportDependencies =
      data.continuumBridge.targetVacuumTransfer.supportDependencies := by
  rw [boundary.targetVacuumTransfer_eq_data]

theorem continuumBridgeSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridgeSupport =
      mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent := by
  rw [boundary.continuumBridgeSupportMatches]
  rfl

theorem transferContinuumSupport_eq_assumption
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridge.targetVacuumTransfer.continuumTransferSupport =
      continuumVacuumBridgeSupport.id := by
  rw [← boundary.transferMatches]
  exact boundary.transferContinuumSupportMatches

theorem transferRegulatedVacuumSupport_eq_obstruction
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridge.targetVacuumTransfer.regulatedVacuumSupport =
      obstructionSupport.id := by
  rw [← boundary.transferMatches]
  exact boundary.transferRegulatedVacuumSupportMatches

theorem transferSupportDependencies_eq_obstructionContinuum
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data) :
    data.continuumBridge.targetVacuumTransfer.supportDependencies =
      [obstructionSupport.id, continuumVacuumBridgeSupport.id] := by
  simp [RegulatedToTargetVacuumTransfer.supportDependencies,
    boundary.transferRegulatedVacuumSupport_eq_obstruction,
    boundary.transferContinuumSupport_eq_assumption]

def targetVacuumFromRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    HasSupersymmetricVacuum data.framework.theory :=
  boundary.regulatedVacuumTransfer.targetVacuumFromRegulated witness

theorem targetVacuumStateMatchesRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) =
      data.framework.theory.vacuumCriterion.vacuumState
        (boundary.toTargetVacuumTransfer.targetVacuumLabel witness) :=
  boundary.toTargetVacuumTransfer.targetVacuumStateMatchesRegulated witness

def targetVacuumStateWitnessFromRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumStateWitness
      (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  boundary.toTargetVacuumTransfer.targetVacuumStateWitness witness

def targetVacuumIsVacuumFromRegulated
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.isVacuum
      (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  boundary.toTargetVacuumTransfer.targetVacuumIsVacuum witness

theorem vacuumFromNonzeroIndex
    {data : IndexObstructionData}
    (boundary : ContinuumVacuumBridgeSourceBoundary data)
    (witness : NonzeroWittenIndexWitness data.framework.indexData) :
    HasSupersymmetricVacuum data.framework.theory :=
  boundary.continuumBridge.vacuumFromNonzeroIndex
    data.framework.t3RegulatorPreservesSupersymmetry
    data.analyticControl
    witness

end ContinuumVacuumBridgeSourceBoundary

structure WittenIndexPaperLogic where
  t3BoundarySupercharges : T3BoundarySuperchargeStep
  finiteCutoffTrace :
    ∀ beta cutoff, FiniteCutoffWittenTraceStep beta cutoff
  finitePairedSpectrumTraceCancellation :
    ∀ {Beta : Type*} (spectrum : FinitePairedSpectrum Beta) (beta : Beta),
      spectrum.gradedTraceReal beta = (spectrum.zeroModeIndex : ℝ)
  finitePairedSpectrumTraceBetaIndependent :
    ∀ {Beta : Type*} (spectrum : FinitePairedSpectrum Beta) (beta₁ beta₂ : Beta),
      spectrum.gradedTraceReal beta₁ = spectrum.gradedTraceReal beta₂
  finiteZeroModeSectorPresent :
    ∀ {Beta : Type*} (spectrum : FiniteBlockPairedSpectrum Beta),
      (spectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 ->
        0 < spectrum.bosonicZeroModes ∨ 0 < spectrum.fermionicZeroModes
  finiteZeroModeSectorNonempty :
    ∀ {Beta : Type*} (spectrum : FiniteBlockPairedSpectrum Beta),
      (spectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 ->
        Nonempty spectrum.BosonicZeroMode ∨ Nonempty spectrum.FermionicZeroMode
  finiteGroundStateBridge :
    ∀ {Beta : Type*} (spectrum : FiniteBlockGroundStateSpectrum Beta),
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 ->
        ∃ state : spectrum.State,
          spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state
  finiteTraceGroundStateBridge :
    ∀ {Beta : Type*} (spectrum : FiniteBlockGroundStateSpectrum Beta) (beta : Beta),
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).gradedTraceReal beta ≠ 0 ->
        ∃ state : spectrum.State,
          spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state
  su2VacuumSector : SU2T3VacuumSectorStep
  su2VacuumSectorRankModel :
    GaugeRankQuantizedVacuumSectorModel su2QuantizedVacuumSectorT3 2
  rankLabeledSectorModelConstruction :
    ∀ {G : Type*} [Group G] {n gaugeRank : ℕ}
      (classicalBase : FlatModuli G n) (support : SupportId),
        0 < gaugeRank ->
          GaugeRankQuantizedVacuumSectorModel
            (QuantizedVacuumSector.rankLabeledAt
              (G := G) (n := n) classicalBase gaugeRank support)
            gaugeRank
  sectorReductionGaugeRankLabeling :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        GaugeRankSectorLabeling reduction.t3Reduction.quantizedSector reduction.gaugeRank
  sectorReductionSectorModel :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        GaugeRankQuantizedVacuumSectorModel
          reduction.t3Reduction.quantizedSector reduction.gaugeRank
  sectorReductionSectorModelSupport :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        reduction.sectorCountCertificate.sectorModel.support =
          reduction.sectorCountCertificate.support
  sectorReductionSectorModelCountMatchesComputation :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        reduction.sectorCountCertificate.sectorModel.toCount =
          reduction.t3Reduction.indexComputation.sectorCount
  sectorReductionIndexComputationSectorCountSupport :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        reduction.t3Reduction.indexComputation.sectorCount.support =
          reduction.sectorCountCertificate.support
  sectorReductionSectorModelCardEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        letI : Fintype reduction.t3Reduction.quantizedSector.Sector :=
          reduction.sectorCountCertificate.sectorModel.toCount.sectorFintype
        Fintype.card reduction.t3Reduction.quantizedSector.Sector =
          reduction.gaugeRank
  sectorReductionClassicalProjectionBoundary :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        ∀ sector : reduction.t3Reduction.quantizedSector.Sector,
          reduction.t3Reduction.quantizedSector.classicalFlatConnection sector =
            reduction.sectorCountCertificate.sectorModel.classicalBase
  sectorReductionSectorEquivGaugeLabels :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        reduction.t3Reduction.quantizedSector.Sector ≃ Fin reduction.gaugeRank
  sectorReductionCountEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        letI : Group reduction.t3Reduction.GaugeGroup :=
          reduction.t3Reduction.gaugeGroupStructure
        reduction.t3Reduction.indexComputation.sectorCount.count =
          reduction.gaugeRank
  sectorReductionSectorRankEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        reduction.t3Reduction.rank = reduction.gaugeRank
  sectorReductionGaugeRankPositive :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        0 < reduction.gaugeRank
  sectorReductionIndexValueEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.indexValue beta = (reduction.gaugeRank : Int)
  sectorReductionIndexNonzero :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.indexValue beta ≠ 0
  sectorReductionNonzero :
    ∀ {framework : WittenIndexFramework},
      SUNQuantizedVacuumSectorIndexReduction framework ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          NonzeroWittenIndexWitness framework.indexData
  sectorCountSourceBoundaryToReduction :
    ∀ {framework : WittenIndexFramework},
      SUNSectorCountSourceBoundary framework ->
        SUNQuantizedVacuumSectorIndexReduction framework
  sectorCountSourceBoundarySectorModel :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      GaugeRankQuantizedVacuumSectorModel
        boundary.t3Reduction.quantizedSector boundary.gaugeRank
  sectorCountSourceBoundaryModelSupport :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.sectorModel.support = sunVacuumSectorCountSupport.id
  sectorCountSourceBoundaryModelAssumptionSupport :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.sectorModel.support =
        mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
  sectorCountSourceBoundaryFlatTorusBoundaryModel :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.flatTorusQuantizationBoundary.rankModel = boundary.sectorModel
  sectorCountSourceBoundaryFlatTorusBoundarySupports :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.flatTorusQuantizationBoundary.supportDependencies =
        [ t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ]
  sectorCountSourceBoundaryFlatTorusHolonomyCarrier :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.flatTorusQuantizationBoundary.classicalHolonomyCarrier =
        CommutingTuple boundary.t3Reduction.GaugeGroup 3
  sectorCountSourceBoundaryFlatTorusModuliCarrier :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.flatTorusQuantizationBoundary.classicalModuliCarrier =
        FlatModuli boundary.t3Reduction.GaugeGroup 3
  sectorCountSourceBoundaryCertificateModelMatchesBoundary :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.sectorCountCertificate.sectorModel = boundary.sectorModel
  sectorCountSourceBoundaryCertificateModelCountMatchesComputation :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.sectorCountCertificate.sectorModel.toCount =
        boundary.t3Reduction.indexComputation.sectorCount
  sectorCountSourceBoundaryModelCountMatchesComputation :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.sectorModel.toCount =
        boundary.t3Reduction.indexComputation.sectorCount
  sectorCountSourceBoundaryIndexComputationSectorCountSupport :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.t3Reduction.indexComputation.sectorCount.support =
        mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
  sectorCountSourceBoundaryCertificateModelSupport :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.sectorCountCertificate.sectorModel.support =
        mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
  sectorCountSourceBoundaryCertificateLabelingMatchesModel :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
        boundary.sectorCountCertificate =
        boundary.sectorModel.labeling
  sectorCountSourceBoundaryModelCardEqGaugeRank :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
        boundary.sectorModel.toCount.sectorFintype
      Fintype.card boundary.t3Reduction.quantizedSector.Sector =
        boundary.gaugeRank
  sectorCountSourceBoundaryCertificateModelCardEqGaugeRank :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      letI : Fintype boundary.t3Reduction.quantizedSector.Sector :=
        boundary.sectorCountCertificate.sectorModel.toCount.sectorFintype
      Fintype.card boundary.t3Reduction.quantizedSector.Sector =
        boundary.gaugeRank
  sectorCountSourceBoundaryClassicalProjectionBoundary :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
        boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
          boundary.sectorModel.classicalBase
  sectorCountSourceBoundaryCertificateClassicalProjectionBoundary :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      ∀ sector : boundary.t3Reduction.quantizedSector.Sector,
        boundary.t3Reduction.quantizedSector.classicalFlatConnection sector =
          boundary.sectorCountCertificate.sectorModel.classicalBase
  sectorCountSourceBoundaryCertificateSupport :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      boundary.sectorCountCertificate.support = sunVacuumSectorCountSupport.id
  sectorCountSourceBoundaryAssumptionSupport :
    sunVacuumSectorCountSupport.id =
      mkSupportId AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
  computedSectorReductionGaugeRankPositive :
    ∀ step : SUNIndexObstructionStep,
      0 < step.sectorReduction.gaugeRank
  computedSectorReductionMatchesRankedStep :
    ∀ step : SUNIndexObstructionStep,
      step.sectorReduction.t3Reduction = step.rankedStep.sectorReduction
  computedSectorReductionIndexValueEqGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta =
        (step.sectorReduction.gaugeRank : Int)
  computedSectorReductionIndexNonzero :
    ∀ step : SUNIndexObstructionStep,
      step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta ≠ 0
  computedSelectedIndexNonzeroFromGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta ≠ 0
  computedSectorReductionNonzeroWitness :
    ∀ step : SUNIndexObstructionStep,
      NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData
  computedNonzeroWitnessFromGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData
  computedIndexNonzeroAtPositive :
    ∀ step : SUNIndexObstructionStep,
      ∀ beta, 0 < step.rankedStep.data.framework.indexData.betaValue beta ->
        step.rankedStep.data.framework.indexData.indexValue beta ≠ 0
  computedIndexNonzeroAtPositiveFromGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      ∀ beta, 0 < step.rankedStep.data.framework.indexData.betaValue beta ->
        step.rankedStep.data.framework.indexData.indexValue beta ≠ 0
  computedRegulatedVacuumFromGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      RegulatedSupersymmetricVacuumWitness step.rankedStep.data.framework
  computedRegulatedVacuumFromGaugeRankIsVacuum :
    ∀ step : SUNIndexObstructionStep,
      step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
        (SUNIndexObstructionStep.regulatedVacuumFromGaugeRank step).state
  computedRegulatedVacuumFromGaugeRankZeroEnergy :
    ∀ step : SUNIndexObstructionStep,
      step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
        (SUNIndexObstructionStep.regulatedVacuumFromGaugeRank step).state
  computedRegulatedVacuumFromGaugeRankAnnihilated :
    ∀ step : SUNIndexObstructionStep,
      step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
        (SUNIndexObstructionStep.regulatedVacuumFromGaugeRank step).state
  computedTargetVacuumFromRegulatedGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      HasSupersymmetricVacuum step.rankedStep.data.framework.theory
  rankedTargetVacuumFromRegulatedWitnessUsesData :
    ∀ {n : ℕ} (step : RankedIndexObstructionStep n)
      (witness : RegulatedSupersymmetricVacuumWitness step.data.framework),
        step.targetVacuumFromRegulatedWitness witness =
          step.data.targetVacuumFromRegulated witness
  rankedTargetVacuumFromRegulatedUsesData :
    ∀ {n : ℕ} (step : RankedIndexObstructionStep n),
      step.targetVacuumFromRegulated =
        step.data.targetVacuumFromRegulated step.regulatedVacuum
  computedTargetVacuumFromRegulatedGaugeRankUsesData :
    ∀ step : SUNIndexObstructionStep,
      step.targetVacuumFromRegulatedGaugeRank =
        step.rankedStep.data.targetVacuumFromRegulated
          step.regulatedVacuumFromGaugeRank
  computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum :
    ∀ step : SUNIndexObstructionStep,
      step.supersymmetricVacuumFromGaugeRank =
        step.targetVacuumFromRegulatedGaugeRank
  computedSupersymmetricVacuumFromGaugeRankUsesData :
    ∀ step : SUNIndexObstructionStep,
      step.supersymmetricVacuumFromGaugeRank =
        step.rankedStep.data.targetVacuumFromRegulated
          step.regulatedVacuumFromGaugeRank
  regulatorPreservation :
    ∀ framework : WittenIndexFramework,
      T3RegulatorPreservesSupersymmetry framework
  regulatorPreservationSourceBoundaryFromFrameworkSupport :
    ∀ {framework : WittenIndexFramework}
      (_bridgeSupportMatches :
        framework.regulator.regulatorBridge.bridgeSupport =
          regulatorToSYMSupport.id)
      (_finiteVolumeSupportMatches :
        framework.regulator.regulatorBridge.finiteVolumeSupport =
          finiteVolumeRegulatorSupport.id)
      (_boundaryConditionSupportMatches :
        framework.regulator.regulatorBridge.boundaryConditionSupport =
          boundaryConditionSupport.id),
        T3RegulatorPreservationSourceBoundary framework
  regulatorPreservationSourceBoundaryFromFrameworkSupportToPreservation :
    ∀ {framework : WittenIndexFramework}
      (bridgeSupportMatches :
        framework.regulator.regulatorBridge.bridgeSupport =
          regulatorToSYMSupport.id)
      (finiteVolumeSupportMatches :
        framework.regulator.regulatorBridge.finiteVolumeSupport =
          finiteVolumeRegulatorSupport.id)
      (boundaryConditionSupportMatches :
        framework.regulator.regulatorBridge.boundaryConditionSupport =
          boundaryConditionSupport.id),
        (T3RegulatorPreservationSourceBoundary.fromFrameworkSupport
          bridgeSupportMatches finiteVolumeSupportMatches
          boundaryConditionSupportMatches).toPreservation =
          WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework
  regulatorPreservationSourceBoundaryFromFrameworkSupportDependencies :
    ∀ {framework : WittenIndexFramework}
      (_bridgeSupportMatches :
        framework.regulator.regulatorBridge.bridgeSupport =
          regulatorToSYMSupport.id)
      (_finiteVolumeSupportMatches :
        framework.regulator.regulatorBridge.finiteVolumeSupport =
          finiteVolumeRegulatorSupport.id)
      (_boundaryConditionSupportMatches :
        framework.regulator.regulatorBridge.boundaryConditionSupport =
          boundaryConditionSupport.id),
        framework.regulator.regulatorBridge.supportDependencies =
          [finiteVolumeRegulatorSupport.id, boundaryConditionSupport.id,
            regulatorToSYMSupport.id]
  regulatorPreservationSourceBoundaryToPreservation :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        T3RegulatorPreservesSupersymmetry framework
  regulatorPreservationSourceBoundaryBridgeSupport :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        boundary.bridgeSupport = regulatorToSYMSupport.id
  regulatorPreservationSourceBoundaryRegulatorBridgeSupport :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        framework.regulator.regulatorBridge.bridgeSupport =
          regulatorToSYMSupport.id
  regulatorPreservationSourceBoundaryFiniteVolumeSupport :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        framework.regulator.regulatorBridge.finiteVolumeSupport =
          finiteVolumeRegulatorSupport.id
  regulatorPreservationSourceBoundaryBoundaryConditionSupport :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        framework.regulator.regulatorBridge.boundaryConditionSupport =
          boundaryConditionSupport.id
  regulatorPreservationSourceBoundarySupportDependencies :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        framework.regulator.regulatorBridge.supportDependencies =
          [finiteVolumeRegulatorSupport.id, boundaryConditionSupport.id,
            regulatorToSYMSupport.id]
  regulatorPreservationSourceBoundaryAssumptionSupport :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        boundary.assumptionSupport = t3RegulatorPreservationSupport.id
  regulatorPreservationSourceBoundarySelectedSuperchargeFixed :
    ∀ {framework : WittenIndexFramework},
      (boundary : T3RegulatorPreservationSourceBoundary framework) ->
        framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
          framework.regulator.compactification.boundaryCondition.condition
          (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
            framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
          framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
            framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge
  regulatorPreservationSourceBoundaryRegulatorTheoryMatches :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        framework.regulator.theory = framework.theory
  regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        framework.indexData.system =
          framework.regulator.effectiveQuantumMechanics
  regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        framework.regulator.effectiveQuantumMechanics.stateSpace =
          framework.regulator.theory.algebraStateSpace
  regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        framework.indexData.system.stateSpace =
          framework.theory.algebraStateSpace
  regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        framework.boundarySuperchargeToIndexSupercharge
          (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
            framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
          framework.indexData.system.algebra.selectedSupercharge
  regulatorTheoryMatches :
    ∀ framework : WittenIndexFramework,
      framework.regulator.theory = framework.theory
  indexSystemMatchesEffectiveQuantumMechanics :
    ∀ framework : WittenIndexFramework,
      framework.indexData.system =
        framework.regulator.effectiveQuantumMechanics
  effectiveStateSpaceMatches :
    ∀ framework : WittenIndexFramework,
      framework.regulator.effectiveQuantumMechanics.stateSpace =
        framework.regulator.theory.algebraStateSpace
  indexSystemStateSpaceMatchesTargetTheory :
    ∀ framework : WittenIndexFramework,
      framework.indexData.system.stateSpace =
        framework.theory.algebraStateSpace
  regulatorSelectedSuperchargeFixed :
    ∀ framework : WittenIndexFramework,
      framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
        framework.regulator.compactification.boundaryCondition.condition
        (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
        framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge
  preservedBoundarySuperchargeFeedsIndex :
    ∀ framework : WittenIndexFramework,
      framework.boundarySuperchargeToIndexSupercharge
        (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
        framework.indexData.system.algebra.selectedSupercharge
  analyticControlFromBetaIndependence :
    ∀ framework : WittenIndexFramework,
      WittenIndexBetaIndependent framework.indexData ->
        RegulatedWittenIndexAnalyticControl framework
  analyticSupportBoundaryFromFramework :
    ∀ framework : WittenIndexFramework,
      WittenIndexAnalyticSupportBoundary framework
  analyticDataFromBetaIndependence :
    ∀ framework : WittenIndexFramework,
      WittenIndexBetaIndependent framework.indexData ->
        RegulatedWittenIndexAnalyticData framework
  analyticControlFromAnalyticData :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticData framework ->
        RegulatedWittenIndexAnalyticControl framework
  analyticDataSupportBoundaryMatchesFramework :
    ∀ {framework : WittenIndexFramework},
      (data : RegulatedWittenIndexAnalyticData framework) ->
        data.supportBoundary = framework.analyticSupportBoundary
  obstructionAnalyticData :
    ∀ data : IndexObstructionData,
      RegulatedWittenIndexAnalyticData data.framework
  obstructionAnalyticSupportBoundary :
    ∀ data : IndexObstructionData,
      WittenIndexAnalyticSupportBoundary data.framework
  obstructionAnalyticSupportBoundaryMatchesFramework :
    ∀ data : IndexObstructionData,
      data.analyticSupportBoundary =
        data.framework.analyticSupportBoundary
  obstructionAnalyticControl :
    ∀ data : IndexObstructionData,
      RegulatedWittenIndexAnalyticControl data.framework
  obstructionAnalyticDefinitionSupportMatches :
    ∀ data : IndexObstructionData,
      data.framework.indexData.definitionSupport =
        data.framework.support.definitionSupport
  obstructionAnalyticTraceSupportMatches :
    ∀ data : IndexObstructionData,
      data.framework.indexData.traceSupport =
        data.framework.support.spectralSupport
  obstructionAnalyticBetaIndependenceSupportMatches :
    ∀ data : IndexObstructionData,
      data.framework.indexData.betaIndependenceSupport =
        data.framework.support.deformationSupport
  obstructionAnalyticPositiveEnergyPairingSupportMatches :
    ∀ data : IndexObstructionData,
      data.framework.indexData.positiveEnergyPairingSupport =
        data.framework.support.pairingSupport
  obstructionAnalyticTraceFormula :
    ∀ data : IndexObstructionData,
      ∀ beta, 0 < data.framework.indexData.betaValue beta ->
        data.framework.indexData.traceValue
            (data.framework.indexData.traceExpressionAt beta) =
          data.framework.indexData.indexValue beta
  analyticControlSourceBoundaryToAnalyticData :
    ∀ {data : IndexObstructionData},
      T3AnalyticControlSourceBoundary data ->
        RegulatedWittenIndexAnalyticData data.framework
  analyticControlSourceBoundaryToControl :
    ∀ {data : IndexObstructionData},
      T3AnalyticControlSourceBoundary data ->
        RegulatedWittenIndexAnalyticControl data.framework
  analyticControlSourceBoundaryAnalyticDataMatchesData :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        boundary.toAnalyticData = data.analyticData
  analyticControlSourceBoundaryAnalyticControlMatchesData :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        boundary.toAnalyticControl = data.analyticControl
  analyticControlSourceBoundarySupportBoundaryMatchesData :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        boundary.toAnalyticData.supportBoundary = data.analyticSupportBoundary
  analyticControlSourceBoundarySupportBoundaryMatchesFramework :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        boundary.toAnalyticData.supportBoundary =
          data.framework.analyticSupportBoundary
  analyticControlSourceBoundaryDefinitionSupport :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        data.framework.indexData.definitionSupport = indexDefinitionSupport.id
  analyticControlSourceBoundaryBetaSupport :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        data.framework.indexData.betaIndependenceSupport =
          betaIndependenceSupport.id
  analyticControlSourceBoundaryPairingSupport :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        data.framework.indexData.positiveEnergyPairingSupport =
          positiveEnergyPairingSupport.id
  analyticControlSourceBoundaryTraceSupport :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        data.framework.indexData.traceSupport = t3SpectrumDiscreteSupport.id
  analyticControlSourceBoundarySupport :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        data.analyticControlSupport = t3SpectrumDiscreteSupport.id
  analyticControlSourceBoundaryTraceFormula :
    ∀ {data : IndexObstructionData},
      (boundary : T3AnalyticControlSourceBoundary data) ->
        ∀ beta, 0 < data.framework.indexData.betaValue beta ->
          data.framework.indexData.traceValue
              (data.framework.indexData.traceExpressionAt beta) =
            data.framework.indexData.indexValue beta
  analyticDataTraceFormula :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticData framework ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.traceValue
              (framework.indexData.traceExpressionAt beta) =
            framework.indexData.indexValue beta
  analyticControlTraceFormula :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticControl framework ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.traceValue
              (framework.indexData.traceExpressionAt beta) =
            framework.indexData.indexValue beta
  analyticDataNonzeroWitnessFromTraceValue :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticData framework ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.traceValue
              (framework.indexData.traceExpressionAt beta) ≠ 0 ->
            NonzeroWittenIndexWitness framework.indexData
  analyticControlNonzeroWitnessFromTraceValue :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticControl framework ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.traceValue
              (framework.indexData.traceExpressionAt beta) ≠ 0 ->
            NonzeroWittenIndexWitness framework.indexData
  nonzeroIndexPersistsByAnalyticControl :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticControl framework ->
        NonzeroWittenIndexWitness framework.indexData ->
          ∀ beta, 0 < framework.indexData.betaValue beta ->
            framework.indexData.indexValue beta ≠ 0
  nonzeroIndexPersistsByAnalyticData :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticData framework ->
        NonzeroWittenIndexWitness framework.indexData ->
          ∀ beta, 0 < framework.indexData.betaValue beta ->
            framework.indexData.indexValue beta ≠ 0
  obstructionSupportSourceBoundaryNonzeroIndexSupport :
    ∀ {data : IndexObstructionData},
      IndexObstructionSupportSourceBoundary data ->
        data.nonzeroIndexSupport = nonzeroIndexSupport.id
  obstructionSupportSourceBoundaryObstructionSupport :
    ∀ {data : IndexObstructionData},
      IndexObstructionSupportSourceBoundary data ->
        data.obstructionSupport = obstructionSupport.id
  obstructionSupportSourceBoundaryRegulatorSupport :
    ∀ {data : IndexObstructionData},
      IndexObstructionSupportSourceBoundary data ->
        data.regulatorPreservesSupport = t3RegulatorPreservationSupport.id
  obstructionSupportSourceBoundaryAnalyticSupport :
    ∀ {data : IndexObstructionData},
      IndexObstructionSupportSourceBoundary data ->
        data.analyticControlSupport = t3SpectrumDiscreteSupport.id
  obstructionSupportSourceBoundaryContinuumSupport :
    ∀ {data : IndexObstructionData},
      IndexObstructionSupportSourceBoundary data ->
        data.continuumBridgeSupport = continuumVacuumBridgeSupport.id
  obstructionSupportSourceBoundarySupportDependencies :
    ∀ {data : IndexObstructionData},
      IndexObstructionSupportSourceBoundary data ->
        data.supportDependencies =
          [ nonzeroIndexSupport.id,
            obstructionSupport.id,
            t3RegulatorPreservationSupport.id,
            t3SpectrumDiscreteSupport.id,
            continuumVacuumBridgeSupport.id ]
  regulatedVacuumFromNonzero :
    ∀ data : IndexObstructionData,
      NonzeroWittenIndexWitness data.framework.indexData ->
        RegulatedSupersymmetricVacuumWitness data.framework
  regulatedVacuumIsVacuum :
    ∀ {framework : WittenIndexFramework},
      (witness : RegulatedSupersymmetricVacuumWitness framework) ->
        framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
          witness.state
  regulatedVacuumZeroEnergy :
    ∀ {framework : WittenIndexFramework},
      (witness : RegulatedSupersymmetricVacuumWitness framework) ->
        framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
          witness.state
  regulatedVacuumAnnihilatedBySupercharges :
    ∀ {framework : WittenIndexFramework},
      (witness : RegulatedSupersymmetricVacuumWitness framework) ->
        framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
          witness.state
  continuumTransfer :
    ∀ data : IndexObstructionData,
      RegulatedToTargetVacuumTransfer data.framework
  continuumTransferStateSpaceMatchesFramework :
    ∀ data : IndexObstructionData,
      data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory =
        data.framework.effectiveStateSpaceMatchesTargetTheory
  continuumVacuumBridgeSourceBoundaryToBridge :
    ∀ {data : IndexObstructionData},
      ContinuumVacuumBridgeSourceBoundary data ->
        ContinuumIndexVacuumBridge data.framework
  continuumVacuumBridgeSourceBoundaryToTransfer :
    ∀ {data : IndexObstructionData},
      ContinuumVacuumBridgeSourceBoundary data ->
        RegulatedToTargetVacuumTransfer data.framework
  continuumVacuumBridgeSourceBoundaryBridgeMatchesData :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        boundary.toContinuumBridge = data.continuumBridge
  continuumVacuumBridgeSourceBoundaryTransferMatchesData :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        boundary.toTargetVacuumTransfer =
          data.continuumBridge.targetVacuumTransfer
  continuumVacuumBridgeSourceBoundarySupport :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        data.continuumBridgeSupport = continuumVacuumBridgeSupport.id
  continuumVacuumBridgeSourceBoundaryTransferSupport :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        data.continuumBridge.targetVacuumTransfer.continuumTransferSupport =
          continuumVacuumBridgeSupport.id
  continuumVacuumBridgeSourceBoundaryTransferSupportDependencies :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        data.continuumBridge.targetVacuumTransfer.supportDependencies =
          [obstructionSupport.id, continuumVacuumBridgeSupport.id]
  continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        (witness : RegulatedSupersymmetricVacuumWitness data.framework) ->
          (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
              witness.state) =
            data.framework.theory.vacuumCriterion.vacuumState
              (boundary.toTargetVacuumTransfer.targetVacuumLabel witness)
  continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        (witness : RegulatedSupersymmetricVacuumWitness data.framework) ->
          data.framework.theory.vacuumCriterion.VacuumStateWitness
            (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
              witness.state)
  continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum :
    ∀ {data : IndexObstructionData},
      (boundary : ContinuumVacuumBridgeSourceBoundary data) ->
        (witness : RegulatedSupersymmetricVacuumWitness data.framework) ->
          data.framework.theory.vacuumCriterion.isVacuum
            (boundary.toTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
              witness.state)
  continuumVacuumBridgeSourceBoundaryVacuumFromNonzero :
    ∀ {data : IndexObstructionData},
      ContinuumVacuumBridgeSourceBoundary data ->
        NonzeroWittenIndexWitness data.framework.indexData ->
          HasSupersymmetricVacuum data.framework.theory
  targetVacuumLabelFromRegulated :
    ∀ data : IndexObstructionData,
      RegulatedSupersymmetricVacuumWitness data.framework ->
        data.framework.theory.vacuumCriterion.VacuumLabel
  targetVacuumStateMatchesRegulated :
    ∀ (data : IndexObstructionData)
      (witness : RegulatedSupersymmetricVacuumWitness data.framework),
      (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
          witness.state) =
        data.framework.theory.vacuumCriterion.vacuumState
          (data.targetVacuumLabelFromRegulated witness)
  targetVacuumStateWitnessFromRegulated :
    ∀ (data : IndexObstructionData)
      (witness : RegulatedSupersymmetricVacuumWitness data.framework),
      data.framework.theory.vacuumCriterion.VacuumStateWitness
        (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
          witness.state)
  targetVacuumIsVacuumFromRegulated :
    ∀ (data : IndexObstructionData)
      (witness : RegulatedSupersymmetricVacuumWitness data.framework),
      data.framework.theory.vacuumCriterion.isVacuum
        (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
          witness.state)
  targetVacuumFromRegulated :
    ∀ data : IndexObstructionData,
      RegulatedSupersymmetricVacuumWitness data.framework ->
        HasSupersymmetricVacuum data.framework.theory
  indexVacuumFromNonzero :
    ∀ data : IndexObstructionData,
      NonzeroWittenIndexWitness data.framework.indexData ->
        HasSupersymmetricVacuum data.framework.theory
  indexObstruction :
    ∀ data : IndexObstructionData, IndexObstructsSUSYBreaking data
  indexObstructionFromNonzero :
    ∀ data : IndexObstructionData,
      NonzeroWittenIndexWitness data.framework.indexData ->
        ¬ SupersymmetrySpontaneouslyBroken data.framework.theory
  computedSupersymmetricVacuum :
    ∀ step : SUNIndexObstructionStep,
      HasSupersymmetricVacuum step.rankedStep.data.framework.theory
  computedSupersymmetricVacuumFromGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      HasSupersymmetricVacuum step.rankedStep.data.framework.theory
  computedIndexObstruction :
    ∀ step : SUNIndexObstructionStep,
      ¬ SupersymmetrySpontaneouslyBroken step.rankedStep.data.framework.theory
  computedIndexObstructionFromGaugeRank :
    ∀ step : SUNIndexObstructionStep,
      ¬ SupersymmetrySpontaneouslyBroken step.rankedStep.data.framework.theory

noncomputable def wittenIndexPaperLogic : WittenIndexPaperLogic :=
  { t3BoundarySupercharges := t3BoundarySuperchargeStep
    finiteCutoffTrace := finiteCutoffWittenTraceStep
    finitePairedSpectrumTraceCancellation := by
      intro Beta spectrum beta
      exact spectrum.gradedTraceReal_eq_zeroModeIndex beta
    finitePairedSpectrumTraceBetaIndependent := by
      intro Beta spectrum beta₁ beta₂
      exact spectrum.gradedTraceReal_betaIndependent beta₁ beta₂
    finiteZeroModeSectorPresent := by
      intro Beta spectrum h_nonzero
      exact spectrum.zeroModeIndex_nonzero_implies_zeroMode_present h_nonzero
    finiteZeroModeSectorNonempty := by
      intro Beta spectrum h_nonzero
      exact spectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty h_nonzero
    finiteGroundStateBridge := by
      intro Beta spectrum h_nonzero
      exact spectrum.zeroModeIndex_nonzero_implies_zeroEnergyState h_nonzero
    finiteTraceGroundStateBridge := by
      intro Beta spectrum beta h_trace
      exact spectrum.zeroEnergyState_of_gradedTraceReal_ne_zero beta h_trace
    su2VacuumSector := su2T3VacuumSectorStep
    su2VacuumSectorRankModel := su2QuantizedVacuumSectorT3_rankModel
    rankLabeledSectorModelConstruction := by
      intro G inst n gaugeRank classicalBase support h_rank
      exact GaugeRankQuantizedVacuumSectorModel.rankLabeledAt
        classicalBase support h_rank
    sectorReductionGaugeRankLabeling := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
          reduction.sectorCountCertificate
    sectorReductionSectorModel := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness
          reduction.sectorCountCertificate
    sectorReductionSectorModelSupport := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support
          reduction.sectorCountCertificate
    sectorReductionSectorModelCountMatchesComputation := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount
          reduction.sectorCountCertificate
    sectorReductionIndexComputationSectorCountSupport := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support
          reduction.sectorCountCertificate
    sectorReductionSectorModelCardEqGaugeRank := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank
          reduction.sectorCountCertificate
    sectorReductionClassicalProjectionBoundary := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base
          reduction.sectorCountCertificate
    sectorReductionSectorEquivGaugeLabels := by
      intro framework reduction
      exact
        SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness
          reduction.sectorCountCertificate
    sectorReductionCountEqGaugeRank := by
      intro framework reduction
      exact reduction.sectorCount_eq_gaugeRank
    sectorReductionSectorRankEqGaugeRank := by
      intro framework reduction
      exact reduction.sectorRank_eq_gaugeRank
    sectorReductionGaugeRankPositive := by
      intro framework reduction
      exact reduction.gaugeRank_positive
    sectorReductionIndexValueEqGaugeRank := by
      intro framework reduction beta h_beta
      exact reduction.indexValue_eq_gaugeRank beta h_beta
    sectorReductionIndexNonzero := by
      intro framework reduction beta h_beta
      exact reduction.index_ne_zero_at beta h_beta
    sectorReductionNonzero := by
      intro framework reduction beta h_beta
      exact reduction.nonzeroIndexWitness beta h_beta
    sectorCountSourceBoundaryToReduction :=
      SUNSectorCountSourceBoundary.toIndexReduction
    sectorCountSourceBoundarySectorModel := by
      intro framework boundary
      exact boundary.sectorModel
    sectorCountSourceBoundaryModelSupport := by
      intro framework boundary
      exact boundary.sectorModelSupportMatches
    sectorCountSourceBoundaryModelAssumptionSupport := by
      intro framework boundary
      exact boundary.sectorModelSupport_eq_assumption
    sectorCountSourceBoundaryFlatTorusBoundaryModel := by
      intro framework boundary
      exact boundary.flatTorusQuantizationBoundaryModel_eq_sectorModel
    sectorCountSourceBoundaryFlatTorusBoundarySupports := by
      intro framework boundary
      exact boundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports
    sectorCountSourceBoundaryFlatTorusHolonomyCarrier := by
      intro framework boundary
      exact
        boundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple
    sectorCountSourceBoundaryFlatTorusModuliCarrier := by
      intro framework boundary
      exact
        boundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli
    sectorCountSourceBoundaryCertificateModelMatchesBoundary := by
      intro framework boundary
      exact boundary.certificateModel_eq_boundaryModel
    sectorCountSourceBoundaryCertificateModelCountMatchesComputation := by
      intro framework boundary
      exact boundary.certificateModelCount_eq_indexComputationCount
    sectorCountSourceBoundaryModelCountMatchesComputation := by
      intro framework boundary
      exact boundary.sectorModelCount_eq_indexComputationCount
    sectorCountSourceBoundaryIndexComputationSectorCountSupport := by
      intro framework boundary
      exact boundary.indexComputationSectorCountSupport_eq_assumption
    sectorCountSourceBoundaryCertificateModelSupport := by
      intro framework boundary
      exact boundary.certificateModelSupport_eq_assumption
    sectorCountSourceBoundaryCertificateLabelingMatchesModel := by
      intro framework boundary
      exact boundary.certificateLabeling_eq_model
    sectorCountSourceBoundaryModelCardEqGaugeRank := by
      intro framework boundary
      exact boundary.sectorModel_card_eq_gaugeRank
    sectorCountSourceBoundaryCertificateModelCardEqGaugeRank := by
      intro framework boundary
      exact boundary.certificateModel_card_eq_gaugeRank
    sectorCountSourceBoundaryClassicalProjectionBoundary := by
      intro framework boundary
      exact boundary.sectorModel_classicalProjection_eq_base
    sectorCountSourceBoundaryCertificateClassicalProjectionBoundary := by
      intro framework boundary
      exact boundary.certificateModel_classicalProjection_eq_base
    sectorCountSourceBoundaryCertificateSupport := by
      intro framework boundary
      exact boundary.certificateSupportMatches
    sectorCountSourceBoundaryAssumptionSupport := rfl
    computedSectorReductionGaugeRankPositive := by
      intro step
      exact step.sectorReduction.gaugeRank_positive
    computedSectorReductionMatchesRankedStep := by
      intro step
      exact step.sectorReduction_matches_rankedStep
    computedSectorReductionIndexValueEqGaugeRank :=
      SUNIndexObstructionStep.indexValue_eq_gaugeRank
    computedSectorReductionIndexNonzero := by
      intro step
      exact step.rankedStep.sectorReduction.index_ne_zero_at
        step.rankedStep.beta step.rankedStep.betaPositive
    computedSelectedIndexNonzeroFromGaugeRank :=
      SUNIndexObstructionStep.selectedIndex_ne_zero
    computedSectorReductionNonzeroWitness :=
      SUNIndexObstructionStep.nonzeroIndex
    computedNonzeroWitnessFromGaugeRank :=
      SUNIndexObstructionStep.nonzeroIndexFromGaugeRank
    computedIndexNonzeroAtPositive := by
      intro step beta h_beta
      exact step.indexNonzeroAtPositive beta h_beta
    computedIndexNonzeroAtPositiveFromGaugeRank := by
      intro step beta h_beta
      exact step.indexNonzeroAtPositiveFromGaugeRank beta h_beta
    computedRegulatedVacuumFromGaugeRank :=
      SUNIndexObstructionStep.regulatedVacuumFromGaugeRank
    computedRegulatedVacuumFromGaugeRankIsVacuum :=
      SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum
    computedRegulatedVacuumFromGaugeRankZeroEnergy :=
      SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy
    computedRegulatedVacuumFromGaugeRankAnnihilated :=
      SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges
    computedTargetVacuumFromRegulatedGaugeRank :=
      SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank
    rankedTargetVacuumFromRegulatedWitnessUsesData :=
      RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data
    rankedTargetVacuumFromRegulatedUsesData :=
      RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data
    computedTargetVacuumFromRegulatedGaugeRankUsesData :=
      SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data
    computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum :=
      SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum
    computedSupersymmetricVacuumFromGaugeRankUsesData :=
      SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data
    regulatorPreservation :=
      WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    regulatorPreservationSourceBoundaryFromFrameworkSupport :=
      T3RegulatorPreservationSourceBoundary.fromFrameworkSupport
    regulatorPreservationSourceBoundaryFromFrameworkSupportToPreservation :=
      T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_toPreservation
    regulatorPreservationSourceBoundaryFromFrameworkSupportDependencies :=
      T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_supportDependencies_eq_paperSupports
    regulatorPreservationSourceBoundaryToPreservation :=
      T3RegulatorPreservationSourceBoundary.toPreservation
    regulatorPreservationSourceBoundaryBridgeSupport :=
      T3RegulatorPreservationSourceBoundary.bridgeSupport_eq_regulatorToSYM
    regulatorPreservationSourceBoundaryRegulatorBridgeSupport :=
      T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_regulatorToSYM
    regulatorPreservationSourceBoundaryFiniteVolumeSupport :=
      T3RegulatorPreservationSourceBoundary.finiteVolumeSupport_eq_regulator
    regulatorPreservationSourceBoundaryBoundaryConditionSupport :=
      T3RegulatorPreservationSourceBoundary.boundaryConditionSupport_eq_t3Boundary
    regulatorPreservationSourceBoundarySupportDependencies :=
      T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports
    regulatorPreservationSourceBoundaryAssumptionSupport := by
      intro framework boundary
      exact boundary.assumptionSupportMatches
    regulatorPreservationSourceBoundarySelectedSuperchargeFixed :=
      T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed
    regulatorPreservationSourceBoundaryRegulatorTheoryMatches :=
      T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches
    regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics :=
      T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics
    regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches :=
      T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches
    regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory :=
      T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory
    regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex :=
      T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge
    regulatorTheoryMatches := by
      intro framework
      exact
        (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
          framework).regulatorTheoryMatches
    indexSystemMatchesEffectiveQuantumMechanics := by
      intro framework
      exact
        (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
          framework).indexSystemMatchesEffectiveQuantumMechanics
    effectiveStateSpaceMatches := by
      intro framework
      exact
        (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
          framework).effectiveStateSpaceMatches
    indexSystemStateSpaceMatchesTargetTheory := by
      intro framework
      exact
        (WittenIndexFramework.t3RegulatorPreservesSupersymmetry
          framework).indexSystemStateSpaceMatchesTargetTheory
    regulatorSelectedSuperchargeFixed := by
      intro framework
      exact
        (WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework).selectedPreservedSuperchargeFixed
    preservedBoundarySuperchargeFeedsIndex := by
      intro framework
      exact
        (WittenIndexFramework.t3RegulatorPreservesSupersymmetry framework).selectedBoundarySuperchargeMapsToIndexSupercharge
    analyticControlFromBetaIndependence :=
      WittenIndexFramework.regulatedAnalyticControl
    analyticSupportBoundaryFromFramework :=
      WittenIndexFramework.analyticSupportBoundary
    analyticDataFromBetaIndependence :=
      WittenIndexFramework.regulatedAnalyticData
    analyticControlFromAnalyticData :=
      RegulatedWittenIndexAnalyticData.toAnalyticControl
    analyticDataSupportBoundaryMatchesFramework :=
      RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework
    obstructionAnalyticData := IndexObstructionData.analyticData
    obstructionAnalyticSupportBoundary :=
      IndexObstructionData.analyticSupportBoundary
    obstructionAnalyticSupportBoundaryMatchesFramework :=
      IndexObstructionData.analyticSupportBoundary_eq_framework
    obstructionAnalyticControl :=
      IndexObstructionData.analyticControl
    obstructionAnalyticDefinitionSupportMatches :=
      IndexObstructionData.analyticDefinitionSupportMatches
    obstructionAnalyticTraceSupportMatches :=
      IndexObstructionData.analyticTraceSupportMatches
    obstructionAnalyticBetaIndependenceSupportMatches :=
      IndexObstructionData.analyticBetaIndependenceSupportMatches
    obstructionAnalyticPositiveEnergyPairingSupportMatches :=
      IndexObstructionData.analyticPositiveEnergyPairingSupportMatches
    obstructionAnalyticTraceFormula :=
      IndexObstructionData.analyticTraceFormula
    analyticControlSourceBoundaryToAnalyticData :=
      T3AnalyticControlSourceBoundary.toAnalyticData
    analyticControlSourceBoundaryToControl :=
      T3AnalyticControlSourceBoundary.toAnalyticControl
    analyticControlSourceBoundaryAnalyticDataMatchesData :=
      T3AnalyticControlSourceBoundary.analyticData_eq_data
    analyticControlSourceBoundaryAnalyticControlMatchesData :=
      T3AnalyticControlSourceBoundary.analyticControl_eq_data
    analyticControlSourceBoundarySupportBoundaryMatchesData :=
      T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data
    analyticControlSourceBoundarySupportBoundaryMatchesFramework :=
      T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework
    analyticControlSourceBoundaryDefinitionSupport :=
      T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition
    analyticControlSourceBoundaryBetaSupport :=
      T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence
    analyticControlSourceBoundaryPairingSupport :=
      T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing
    analyticControlSourceBoundaryTraceSupport :=
      T3AnalyticControlSourceBoundary.traceSupport_eq_assumption
    analyticControlSourceBoundarySupport :=
      T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption
    analyticControlSourceBoundaryTraceFormula :=
      T3AnalyticControlSourceBoundary.traceFormula
    analyticDataTraceFormula := by
      intro framework data beta h_beta
      exact data.traceFormula beta h_beta
    analyticControlTraceFormula := by
      intro framework control beta h_beta
      exact control.traceFormula beta h_beta
    analyticDataNonzeroWitnessFromTraceValue := by
      intro framework data beta h_beta h_trace
      exact data.nonzeroWitnessFromTraceValue beta h_beta h_trace
    analyticControlNonzeroWitnessFromTraceValue := by
      intro framework control beta h_beta h_trace
      exact control.nonzeroWitnessFromTraceValue beta h_beta h_trace
    nonzeroIndexPersistsByAnalyticControl := by
      intro framework control witness beta h_beta
      exact control.nonzero_at_positive witness beta h_beta
    nonzeroIndexPersistsByAnalyticData := by
      intro framework data witness beta h_beta
      exact data.nonzero_at_positive witness beta h_beta
    obstructionSupportSourceBoundaryNonzeroIndexSupport :=
      IndexObstructionSupportSourceBoundary.nonzeroIndexSupport_eq_source
    obstructionSupportSourceBoundaryObstructionSupport :=
      IndexObstructionSupportSourceBoundary.obstructionSupport_eq_source
    obstructionSupportSourceBoundaryRegulatorSupport :=
      IndexObstructionSupportSourceBoundary.regulatorPreservesSupport_eq_assumption
    obstructionSupportSourceBoundaryAnalyticSupport :=
      IndexObstructionSupportSourceBoundary.analyticControlSupport_eq_assumption
    obstructionSupportSourceBoundaryContinuumSupport :=
      IndexObstructionSupportSourceBoundary.continuumBridgeSupport_eq_assumption
    obstructionSupportSourceBoundarySupportDependencies :=
      IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports
    regulatedVacuumFromNonzero := by
      intro data witness
      exact data.regulatedVacuumFromNonzeroIndex witness
    regulatedVacuumIsVacuum :=
      RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum
    regulatedVacuumZeroEnergy :=
      RegulatedSupersymmetricVacuumWitness.zeroEnergy
    regulatedVacuumAnnihilatedBySupercharges :=
      RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges
    continuumTransfer := by
      intro data
      exact data.targetVacuumTransfer
    continuumTransferStateSpaceMatchesFramework := by
      intro data
      rfl
    continuumVacuumBridgeSourceBoundaryToBridge :=
      ContinuumVacuumBridgeSourceBoundary.toContinuumBridge
    continuumVacuumBridgeSourceBoundaryToTransfer :=
      ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer
    continuumVacuumBridgeSourceBoundaryBridgeMatchesData :=
      ContinuumVacuumBridgeSourceBoundary.continuumBridge_eq_data
    continuumVacuumBridgeSourceBoundaryTransferMatchesData :=
      ContinuumVacuumBridgeSourceBoundary.targetVacuumTransfer_eq_data
    continuumVacuumBridgeSourceBoundarySupport := by
      intro data boundary
      exact boundary.continuumBridgeSupportMatches
    continuumVacuumBridgeSourceBoundaryTransferSupport :=
      ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption
    continuumVacuumBridgeSourceBoundaryTransferSupportDependencies :=
      ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum
    continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches :=
      ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated
    continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness :=
      ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated
    continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum :=
      ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated
    continuumVacuumBridgeSourceBoundaryVacuumFromNonzero :=
      ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex
    targetVacuumLabelFromRegulated := by
      intro data witness
      exact data.targetVacuumLabelFromRegulated witness
    targetVacuumStateMatchesRegulated := by
      intro data witness
      exact data.targetVacuumStateMatchesRegulated witness
    targetVacuumStateWitnessFromRegulated := by
      intro data witness
      exact data.targetVacuumStateWitnessFromRegulated witness
    targetVacuumIsVacuumFromRegulated := by
      intro data witness
      exact data.targetVacuumIsVacuumFromRegulated witness
    targetVacuumFromRegulated := by
      intro data witness
      exact data.targetVacuumFromRegulated witness
    indexVacuumFromNonzero :=
      IndexObstructionData.vacuumFromNonzeroIndex
    indexObstruction := IndexObstructionData.obstructsSUSYBreaking
    indexObstructionFromNonzero := by
      intro data witness
      exact (IndexObstructionData.obstructsSUSYBreaking data).obstruction witness
    computedSupersymmetricVacuum :=
      SUNIndexObstructionStep.supersymmetricVacuum
    computedSupersymmetricVacuumFromGaugeRank :=
      SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
    computedIndexObstruction :=
      SUNIndexObstructionStep.notSpontaneouslyBroken
    computedIndexObstructionFromGaugeRank :=
      SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank }

/-- Conditional Lean-visible reconstruction of Witten's four-dimensional
`SU(N)` index obstruction argument.

The theorem deliberately keeps the source-boundary inputs explicit because the
paper benchmark still has open reconstruction gaps.  The named proof steps
show the intended argument order: `T^3` boundary setup, finite paired-spectrum
trace cancellation, `SU(2)`/`SU(N)` sector reduction, regulator preservation,
analytic trace control, continuum vacuum transfer, and the final nonzero-index
obstruction to spontaneous supersymmetry breaking. -/
theorem witten1982SUNIndexObstructionDerivation
    (step : SUNIndexObstructionStep)
    (sectorBoundary :
      SUNSectorCountSourceBoundary step.rankedStep.data.framework)
    (regulatorBoundary :
      T3RegulatorPreservationSourceBoundary step.rankedStep.data.framework)
    (analyticBoundary :
      T3AnalyticControlSourceBoundary step.rankedStep.data)
    (continuumBoundary :
      ContinuumVacuumBridgeSourceBoundary step.rankedStep.data)
    (supportBoundary :
      IndexObstructionSupportSourceBoundary step.rankedStep.data) :
    ¬ SupersymmetrySpontaneouslyBroken
      step.rankedStep.data.framework.theory := by
  let data := step.rankedStep.data
  let framework := data.framework
  have t3BoundarySetup : T3BoundarySuperchargeStep :=
    t3BoundarySuperchargeStep
  have boundarySuperchargeFixed :
      framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
          framework.regulator.compactification.boundaryCondition.condition
          (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
            framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
        framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
          framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge :=
    T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed
      regulatorBoundary
  have boundarySuperchargeFeedsIndex :
      framework.boundarySuperchargeToIndexSupercharge
          (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
            framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
        framework.indexData.system.algebra.selectedSupercharge :=
    T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge
      regulatorBoundary
  have oscillatorBeta : PositiveOscillatorBeta := ⟨1, by norm_num⟩
  have finiteCutoffTraceStep :
      FiniteCutoffWittenTraceStep oscillatorBeta 1 :=
    finiteCutoffWittenTraceStep oscillatorBeta 1
  have pairedSpectrumTraceCancellation :
      ((cutoffBlockPairedSpectrum 1).toFinitePairedSpectrum).gradedTraceReal
          oscillatorBeta =
        (1 : ℝ) :=
    finiteCutoffTraceStep.traceCancellation
  have finiteZeroModeBridge :
      ∃ state : CutoffOscillatorState 1,
        cutoffStateEnergy state = 0 ∧
          (CutoffBosonicSector state ∨ CutoffFermionicSector state) :=
    finiteCutoffTraceStep.zeroEnergyState
  have su2VacuumSectors : SU2T3VacuumSectorStep :=
    su2T3VacuumSectorStep
  have su2RankModel :
      GaugeRankQuantizedVacuumSectorModel su2QuantizedVacuumSectorT3 2 :=
    su2QuantizedVacuumSectorT3_rankModel
  have sunSectorReduction :
      SUNQuantizedVacuumSectorIndexReduction framework :=
    SUNSectorCountSourceBoundary.toIndexReduction sectorBoundary
  have sunSectorCardinality :
      letI : Group sectorBoundary.t3Reduction.GaugeGroup :=
        sectorBoundary.t3Reduction.gaugeGroupStructure
      letI : Fintype sectorBoundary.t3Reduction.quantizedSector.Sector :=
        sectorBoundary.sectorModel.toCount.sectorFintype
      Fintype.card sectorBoundary.t3Reduction.quantizedSector.Sector =
        sectorBoundary.gaugeRank :=
    SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank sectorBoundary
  have sunIndexValue :
      framework.indexData.indexValue step.rankedStep.beta =
        (step.sectorReduction.gaugeRank : Int) :=
    SUNIndexObstructionStep.indexValue_eq_gaugeRank step
  have nonzeroIndex :
      NonzeroWittenIndexWitness framework.indexData :=
    SUNIndexObstructionStep.nonzeroIndexFromGaugeRank step
  have regulatorPreserves :
      T3RegulatorPreservesSupersymmetry framework :=
    T3RegulatorPreservationSourceBoundary.toPreservation regulatorBoundary
  have regulatorIdentifiesTarget :
      framework.indexData.system.stateSpace =
        framework.theory.algebraStateSpace :=
    T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory
      regulatorBoundary
  have analyticTraceFormula :
      framework.indexData.traceValue
          (framework.indexData.traceExpressionAt step.rankedStep.beta) =
        framework.indexData.indexValue step.rankedStep.beta :=
    T3AnalyticControlSourceBoundary.traceFormula
      analyticBoundary step.rankedStep.beta step.rankedStep.betaPositive
  have analyticNonzeroPersistence :
      framework.indexData.indexValue step.rankedStep.beta ≠ 0 :=
    SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank
      step step.rankedStep.beta step.rankedStep.betaPositive
  have supportDependenciesClose :
      data.supportDependencies =
        [ nonzeroIndexSupport.id,
          obstructionSupport.id,
          t3RegulatorPreservationSupport.id,
          t3SpectrumDiscreteSupport.id,
          continuumVacuumBridgeSupport.id ] :=
    IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports
      supportBoundary
  have regulatedVacuum :
      RegulatedSupersymmetricVacuumWitness framework :=
    SUNIndexObstructionStep.regulatedVacuumFromGaugeRank step
  have regulatedVacuumIsVacuum :
      framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
        (SUNIndexObstructionStep.regulatedVacuumFromGaugeRank step).state :=
    SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum step
  have analyticControlFromBoundary :
      RegulatedWittenIndexAnalyticControl framework :=
    T3AnalyticControlSourceBoundary.toAnalyticControl analyticBoundary
  have continuumBridgeFromBoundary :
      ContinuumIndexVacuumBridge framework :=
    ContinuumVacuumBridgeSourceBoundary.toContinuumBridge continuumBoundary
  have targetVacuumFromContinuum :
      HasSupersymmetricVacuum framework.theory :=
    ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex
      continuumBridgeFromBoundary
      regulatorPreserves
      analyticControlFromBoundary
      nonzeroIndex
  have targetVacuumFromRegulatedGaugeRank :
      HasSupersymmetricVacuum framework.theory :=
    SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank step
  have obstructionFromContinuumVacuum :
      ¬ SupersymmetrySpontaneouslyBroken framework.theory :=
    fun h_broken =>
      h_broken.noSupersymmetricVacuum targetVacuumFromContinuum
  exact obstructionFromContinuumVacuum

def argumentChainRecords : List Lean.Name :=
  [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition,
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration,
    `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
    `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum_eq_cutoff,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceBetaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorPresent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorNonempty,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteGroundStateBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteTraceGroundStateBridge,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel,
    `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
    `PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport,
    `PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport,
    `PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple.ofCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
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
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorRank_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.su2VacuumSectorRankModel,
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
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.sector_nonempty,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.toCount,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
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
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionMatchesRankedStep,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSelectedIndexNonzeroFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionNonzeroWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedNonzeroWitnessFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.t3RegulatorPreservesSupersymmetry,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.finiteVolumeSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.boundaryConditionSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.bridgeSupport_mem_supportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex,
    `PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.spectralSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.deformationSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.pairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticSupportBoundaryFromFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataFromBetaIndependence,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlFromAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundarySupportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_annihilatedBySupercharges,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankZeroEnergy,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankAnnihilated,
    `PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport,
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
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.continuumTransferSupport_mem_supportDependencies,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstruction,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstructionFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperLogic,
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ]

def argumentLedger : List PaperArgumentStep :=
  [ { step := `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition
      kind := .setup
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition ]
      supports := [boundaryConditionSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration
      kind := .setup
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration ]
      supports := [boundaryConditionSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition,
          `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration ]
      produces := [`PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep]
      supports := [boundaryConditionSupport.id, finiteVolumeRegulatorSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
      kind := .setup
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
      supports := [indexDefinitionSupport.id, positiveEnergyPairingSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceCancellation ]
      supports := [positiveEnergyPairingSupport.id, indexDefinitionSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
          `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceBetaIndependent ]
      supports := [betaIndependenceSupport.id, positiveEnergyPairingSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState
      kind := .bridge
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
      supports := [positiveEnergyPairingSupport.id, indexDefinitionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState ] },
    { step := `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling
      kind := .setup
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
      supports := [nonzeroIndexSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
          `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
          `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.su2VacuumSectorRankModel ]
      supports := [nonzeroIndexSupport.id] },
    { step :=
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
      kind := .theorem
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
      supports := [t3FlatHolonomyModuliSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ] },
    { step :=
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv
      kind := .bridge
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
      supports := [t3FlatHolonomyModuliSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff ] },
    { step :=
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative
      kind := .bridge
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
        [ t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ] },
    { step := `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
      kind := .hypothesis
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
        [ t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank
      kind := .bridge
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
        [ nonzeroIndexSupport.id,
          t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
          `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank ]
      supports := [nonzeroIndexSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ] },
    { step := `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSelectedIndexNonzeroFromGaugeRank ]
      supports := [nonzeroIndexSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedNonzeroWitnessFromGaugeRank ]
      supports := [nonzeroIndexSupport.id] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
      kind := .hypothesis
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
        [ finiteVolumeRegulatorSupport.id,
          boundaryConditionSupport.id,
          regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches ]
      supports :=
        [ regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ]
      supports :=
        [ regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ]
      supports :=
        [ regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory ]
      supports := [regulatorToSYMSupport.id, t3RegulatorPreservationSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge
      kind := .bridge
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
        [ boundaryConditionSupport.id,
          regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
          .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
      kind := .hypothesis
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
        [ indexDefinitionSupport.id,
          t3SpectrumDiscreteSupport.id,
          betaIndependenceSupport.id,
          positiveEnergyPairingSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl
      kind := .bridge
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
        [ indexDefinitionSupport.id,
          betaIndependenceSupport.id,
          positiveEnergyPairingSupport.id,
          t3SpectrumDiscreteSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
          .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
          .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
          .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive
      kind := .bridge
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
        [ indexDefinitionSupport.id,
          betaIndependenceSupport.id,
          positiveEnergyPairingSupport.id,
          nonzeroIndexSupport.id,
          t3SpectrumDiscreteSupport.id ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary
      kind := .hypothesis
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
        [ nonzeroIndexSupport.id,
          obstructionSupport.id,
          t3RegulatorPreservationSupport.id,
          t3SpectrumDiscreteSupport.id,
          continuumVacuumBridgeSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank
      kind := .bridge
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
      supports := [regulatorToSYMSupport.id, obstructionSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum
      kind := .theorem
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
      supports := [obstructionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_annihilatedBySupercharges,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankZeroEnergy,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankAnnihilated ]
      supports := [obstructionSupport.id] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
      kind := .hypothesis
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
        [ continuumVacuumBridgeSupport.id,
          obstructionSupport.id,
          regulatorToSYMSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank
      kind := .bridge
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
        [ regulatorToSYMSupport.id,
          obstructionSupport.id,
          continuumVacuumBridgeSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
      kind := .theorem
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
      supports := [obstructionSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
      kind := .obstruction
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ]
      supports := [obstructionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank
      kind := .obstruction
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstructionFromGaugeRank ]
      supports := [nonzeroIndexSupport.id, obstructionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
      kind := .theorem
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
        [ boundaryConditionSupport.id,
          nonzeroIndexSupport.id,
          regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id,
          t3SpectrumDiscreteSupport.id,
          continuumVacuumBridgeSupport.id,
          obstructionSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ] } ]

def indexDefinitionHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982IndexDefinition
    paper := paperId
    source := indexDefinitionLocator
    role := ClaimRole.definition
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework]
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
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
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    supports := [betaIndependenceSupport.id, positiveEnergyPairingSupport.id]
    dependencies := [indexDefinitionHeader.id]
    summary := "The index is independent of β once the paired-spectrum cancellation and analytic hypotheses are available." }

def regulatorBridgeHeader : BridgeHeader :=
  { id := mkCanonicalBridgeId .witten1982RegulatorToSym
    sourceFrameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    targetFrameworks := [mkCanonicalFrameworkId .qftFourDN1SYM]
    source := some compactificationLocator
    supports :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        regulatorToSYMSupport.id,
        t3RegulatorPreservationSupport.id ]
    validityConditions :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        t3RegulatorPreservationSupport.id ]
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
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    supports :=
      [ nonzeroIndexSupport.id,
        sunVacuumSectorCountSupport.id,
        obstructionSupport.id,
        regulatorToSYMSupport.id,
        t3RegulatorPreservationSupport.id,
        t3SpectrumDiscreteSupport.id,
        continuumVacuumBridgeSupport.id ]
    paradigms :=
      [ mkCanonicalParadigmId .observablesOperator,
        mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .gaugeRedundancy ]
    dependencies := [indexDefinitionHeader.id, betaIndependenceHeader.id]
    summary := "A nonzero Witten index obstructs spontaneous supersymmetry breaking, conditional on the explicit regulator and vacuum supports." }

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
      NoteSemanticClass.frameworkCommitment ]

def claimHeaders : List ClaimHeader :=
  [indexDefinitionHeader, betaIndependenceHeader, obstructionHeader]

def bridgeHeaders : List BridgeHeader :=
  [regulatorBridgeHeader]

def theoremNames : List Lean.Name :=
  [ `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffZeroEnergy_unique,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.toWittenIndexData_betaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorPresent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorNonempty,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteGroundStateBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteTraceGroundStateBridge,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple.ofCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalHolonomyCarrier_eq_commutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalModuliCarrier_eq_flatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_classicalProjection_eq_base,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction_rankSupport,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption,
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
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorRank_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.su2VacuumSectorRankModel,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.sector_nonempty,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSectorCount.card_pos,
    `PhysicsLogic.QFT.Supersymmetry.SUSYBoundaryConditionData.selectedPreservedSupercharge_fixed,
    `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation.nonzeroWitnessAt,
    `PhysicsLogic.QFT.Supersymmetry.SupersymmetricVacuumCriterion.exists_vacuum_of_label,
    `PhysicsLogic.QFT.Supersymmetry.FourDimensionalN1SYMData.hasSupersymmetricVacuum_of_label,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.t3RegulatorPreservesSupersymmetry,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.finiteVolumeSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.boundaryConditionSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.bridgeSupport_mem_supportDependencies,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.spectralSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.deformationSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.pairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticSupportBoundaryFromFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataFromBetaIndependence,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundarySupportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_annihilatedBySupercharges,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum,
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
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.continuumTransferSupport_mem_supportDependencies,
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
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryBridgeMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundarySupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryVacuumFromNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.toCount,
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
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation,
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed,
    `PhysicsLogic.Papers.WittenConstraints.t3PreservedSupercharges_complete ]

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
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero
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
      [ { description := "The SU(2) quantized vacuum-sector carrier is explicitly gauge-rank-labeled by the two-element label set."
          leanParameter := `su2QuantizedVacuumSectorT3_gaugeRankLabeling
          paperLocation := "SU(2) T^3 vacuum-sector boundary"
          support := some nonzeroIndexSupport.id },
        { description := "The SU(2) rank-indexed sector model records both the Fin 2 quantum labeling and the constant projection to the classical flat connection."
          leanParameter := `su2QuantizedVacuumSectorT3_rankModel
          paperLocation := "SU(2) T^3 quantized/classical boundary"
          support := some nonzeroIndexSupport.id },
        { description := "The arbitrary-rank flat-torus source boundary must name the commuting-holonomy carrier, the conjugacy-quotient moduli carrier, the quantization boundary, and the imported rank-count support before the gauge-rank count can be used."
          leanParameter :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
          paperLocation := "SU(N) T^3 flat-holonomy/quantization boundary"
          support := some t3FlatSectorQuantizationSupport.id },
        { description := "The arbitrary-rank SU(N) sector count is represented as a source boundary carrying a rank-indexed quantum-sector model, certificate alignment, and the imported card-equals-rank support."
          leanParameter := `SUNSectorCountSourceBoundary
          paperLocation := "SU(N) T^3 vacuum-sector count"
          support := some sunVacuumSectorCountSupport.id } ]
    paperGaps :=
      [ { description := "The concrete SU(2) sector labeling is explicit, and the SU(N) rank-labeling interface is reusable, but the repo still lacks the full arbitrary-rank gauge-theoretic construction of the corresponding certificate."
          capturedAs := .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
          paperLocation := "Semiclassical flat-sector count"
          closedBy := none },
        { description := "The boundary now exposes the raw commuting-holonomy quotient and quantization support, but the Lean library still does not derive the SU(N) dual-Coxeter sector count from that moduli problem."
          capturedAs := .sourceClaim t3FlatSectorQuantizationSupport.id
          paperLocation := "SU(N) T^3 flat-sector quantization"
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
          kind := SiblingKind.gapClosure },
        { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction
          kind := SiblingKind.strengthening } ] }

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
        { description := "A nonzero regulated index witness, preferably produced from a typed SU(N) quantized-vacuum-sector reduction rather than supplied as a bare premise."
          leanParameter := `sectorReduction
          paperLocation := "Index obstruction and sector-count argument"
          support := some nonzeroIndexSupport.id },
        { description := "T3 regulator preserves the boundary supercharge that maps to the selected index-system supercharge."
          leanParameter := `regulatorPreservesSUSY
          paperLocation := "Compactification and regulator bridge"
          support := some t3RegulatorPreservationSupport.id },
        { description := "Regulated spectrum and trace have the analytic control needed for a beta-independent Witten index."
          leanParameter := `spectrumDiscrete
          paperLocation := "Witten-index trace construction"
          support := some t3SpectrumDiscreteSupport.id },
        { description := "Continuum/vacuum bridge from the regulated integer beta-independent index to a supersymmetric vacuum of the target four-dimensional theory."
          leanParameter := `continuumLimit
          paperLocation := "Index obstruction argument"
          support := some continuumVacuumBridgeSupport.id } ]
    paperGaps :=
      [ { description := "The periodic T3 boundary condition selects a preserved four-dimensional supercharge and maps it to the selected index-system supercharge used in the trace algebra."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex
          paperLocation := "Compactification and regulator bridge"
          closedBy :=
            some
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex },
        { description := "The compactified regulator's four-dimensional theory and effective quantum-mechanics system are identified with the Witten-index framework used in the trace calculation."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory
          paperLocation := "Regulator-to-SYM bridge"
          closedBy :=
            some
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory },
        { description := "The full T3 regulator preserves the relevant supersymmetry of the compactified four-dimensional theory beyond the displayed boundary-supercharge fixed-point equation."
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
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory
          kind := SiblingKind.gapClosure },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank
          kind := SiblingKind.strengthening
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate) } ] }

def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperLogic
    status := ReaderReconstructionStatus.fails
    argumentChain := argumentChainRecords
    argumentLedger := argumentLedger
    mainConclusionTheorem :=
      some
        `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
    derivationTheorems :=
      [ `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ]
    contentBoundaries :=
      [ { item :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
          kind := .derivedInLean
          supports := [indexDefinitionSupport.id, positiveEnergyPairingSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt
          kind := .suppliedParameter
          supports := [nonzeroIndexSupport.id, sunVacuumSectorCountSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli
          kind := .suppliedParameter
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id,
              .theoremBoundary
                `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.abelianTupleEquiv,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.simultaneouslyConjugate_eq_of_commGroup ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.fin3FunctionEquivTriple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv_ofGenerators ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
              `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id,
              .theoremBoundary
                `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
              .theoremBoundary
                `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.classicalProjection_eq_base ]
          supports :=
            [ t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank ]
          supports := [sunVacuumSectorCountSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank ]
          supports := [sunVacuumSectorCountSupport.id, nonzeroIndexSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep,
              `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank ]
          supports := [sunVacuumSectorCountSupport.id, nonzeroIndexSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep
          kind := .suppliedParameter
          dependsOn :=
            [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ]
          supports := [nonzeroIndexSupport.id, obstructionSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
          kind := .physicsAssumption
          supports :=
            [ finiteVolumeRegulatorSupport.id,
              boundaryConditionSupport.id,
              regulatorToSYMSupport.id,
              t3RegulatorPreservationSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenT3RegulatorPreservesSUSY,
              .sourceClaim t3RegulatorPreservationSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
          kind := .physicsAssumption
          supports :=
            [ indexDefinitionSupport.id,
              t3SpectrumDiscreteSupport.id,
              betaIndependenceSupport.id,
              positiveEnergyPairingSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenT3SpectrumDiscrete,
              .sourceClaim t3SpectrumDiscreteSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
          kind := .physicsAssumption
          supports :=
            [ continuumVacuumBridgeSupport.id,
              obstructionSupport.id,
              regulatorToSYMSupport.id ]
          captures :=
            [ .assumption
                AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent,
              .sourceClaim continuumVacuumBridgeSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex ]
          supports := [obstructionSupport.id] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep,
              `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ]
          supports :=
            [ boundaryConditionSupport.id,
              nonzeroIndexSupport.id,
              regulatorToSYMSupport.id,
              t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              t3RegulatorPreservationSupport.id,
              t3SpectrumDiscreteSupport.id,
              continuumVacuumBridgeSupport.id,
              obstructionSupport.id ] } ]
    theoremInventory := theoremNames
    blockingGaps :=
      [ `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
        `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ]
    blockingGapCaptures :=
      [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
        .sourceClaim t3FlatSectorQuantizationSupport.id,
        .sourceClaim sunVacuumSectorCountSupport.id,
        .theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        .theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
        .theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate,
        .theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        .assumption AssumptionId.wittenT3RegulatorPreservesSUSY,
        .sourceClaim t3RegulatorPreservationSupport.id,
        .assumption AssumptionId.wittenT3SpectrumDiscrete,
        .sourceClaim t3SpectrumDiscreteSupport.id,
        .assumption AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent,
        .sourceClaim continuumVacuumBridgeSupport.id,
        .sourceClaim regulatorToSYMSupport.id,
        .sourceClaim betaIndependenceSupport.id,
        .sourceClaim nonzeroIndexSupport.id ]
    requiredLedgers :=
      [ `PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger ] }

end PhysicsLogic.Papers.WittenConstraints
