import PhysicsLogic.Assumptions
import PhysicsLogic.Examples.SU2T3VacuumSector
import PhysicsLogic.Examples.SUSYHarmonicOscillator
import PhysicsLogic.PaperLogic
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

def nonzeroIndexSupport : SupportHeader :=
  { id := mkSupportId "support.witten1982.nonzero_index_input"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some obstructionLocator
    frameworks := [mkCanonicalFrameworkId .qftFourDN1SYM]
    summary := "The relevant sector has a nonzero supersymmetric index in the paper's argument." }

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
  traceCancellation :
    ((cutoffBlockPairedSpectrum cutoff).toFinitePairedSpectrum).gradedTraceReal beta =
      (1 : ℝ)
  zeroEnergyState :
    ∃ state : CutoffOscillatorState cutoff,
      cutoffStateEnergy state = 0 ∧
        (CutoffBosonicSector state ∨ CutoffFermionicSector state)

def finiteCutoffWittenTraceStep
    (beta : PositiveOscillatorBeta) (cutoff : ℕ) :
    FiniteCutoffWittenTraceStep beta cutoff :=
  { traceCancellation := cutoffBlockPairedSpectrum_trace_eq_one beta cutoff
    zeroEnergyState := cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState beta cutoff }

structure SU2T3VacuumSectorStep where
  sectorCount : QuantizedVacuumSectorCount su2QuantizedVacuumSectorT3
  sectorCount_eq_two : sectorCount.count = 2
  classicalProjectionBoundary :
    ∀ sector : su2QuantizedVacuumSectorT3.Sector,
      su2QuantizedVacuumSectorT3.classicalFlatConnection sector =
        trivialSU2FlatConnectionT3

noncomputable def su2T3VacuumSectorStep : SU2T3VacuumSectorStep :=
  { sectorCount := su2QuantizedVacuumSectorT3_count
    sectorCount_eq_two := rfl
    classicalProjectionBoundary :=
      su2QuantizedVacuumSectorT3_classical_projection_constant }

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
  su2VacuumSector : SU2T3VacuumSectorStep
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
  computedSectorReductionNonzeroWitness :
    ∀ step : SUNIndexObstructionStep,
      NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData
  computedIndexNonzeroAtPositive :
    ∀ step : SUNIndexObstructionStep,
      ∀ beta, 0 < step.rankedStep.data.framework.indexData.betaValue beta ->
        step.rankedStep.data.framework.indexData.indexValue beta ≠ 0
  regulatorPreservation :
    ∀ framework : WittenIndexFramework,
      T3RegulatorPreservesSupersymmetry framework
  regulatorTheoryMatches :
    ∀ framework : WittenIndexFramework,
      framework.regulator.theory = framework.theory
  indexSystemMatchesEffectiveQuantumMechanics :
    ∀ framework : WittenIndexFramework,
      framework.indexData.system =
        framework.regulator.effectiveQuantumMechanics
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
  nonzeroIndexPersistsByAnalyticControl :
    ∀ {framework : WittenIndexFramework},
      RegulatedWittenIndexAnalyticControl framework ->
        NonzeroWittenIndexWitness framework.indexData ->
          ∀ beta, 0 < framework.indexData.betaValue beta ->
            framework.indexData.indexValue beta ≠ 0
  regulatedVacuumFromNonzero :
    ∀ data : IndexObstructionData,
      NonzeroWittenIndexWitness data.framework.indexData ->
        RegulatedSupersymmetricVacuumWitness data.framework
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
  computedIndexObstruction :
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
    su2VacuumSector := su2T3VacuumSectorStep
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
    computedSectorReductionNonzeroWitness :=
      SUNIndexObstructionStep.nonzeroIndex
    computedIndexNonzeroAtPositive := by
      intro step beta h_beta
      exact step.indexNonzeroAtPositive beta h_beta
    regulatorPreservation :=
      WittenIndexFramework.t3RegulatorPreservesSupersymmetry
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
    nonzeroIndexPersistsByAnalyticControl := by
      intro framework control witness beta h_beta
      exact control.nonzero_at_positive witness beta h_beta
    regulatedVacuumFromNonzero := by
      intro data witness
      exact data.continuumBridge.regulatedVacuumFromNonzeroIndex
        data.framework.t3RegulatorPreservesSupersymmetry
        data.analyticControl
        witness
    regulatedVacuumZeroEnergy :=
      RegulatedSupersymmetricVacuumWitness.zeroEnergy
    regulatedVacuumAnnihilatedBySupercharges :=
      RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges
    targetVacuumFromRegulated := by
      intro data witness
      exact data.continuumBridge.targetVacuumFromRegulated witness
    indexVacuumFromNonzero :=
      IndexObstructionData.vacuumFromNonzeroIndex
    indexObstruction := IndexObstructionData.obstructsSUSYBreaking
    indexObstructionFromNonzero := by
      intro data witness
      exact (IndexObstructionData.obstructsSUSYBreaking data).obstruction witness
    computedSupersymmetricVacuum :=
      SUNIndexObstructionStep.supersymmetricVacuum
    computedIndexObstruction :=
      SUNIndexObstructionStep.notSpontaneouslyBroken }

def argumentChainRecords : List Lean.Name :=
  [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition,
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration,
    `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
    `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceBetaIndependent,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
    `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionMatchesRankedStep,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionNonzeroWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticControl,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken,
    `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperLogic ]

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
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    supports :=
      [ nonzeroIndexSupport.id,
        obstructionSupport.id,
        regulatorToSYMSupport.id,
        mkSupportId AssumptionId.wittenT3RegulatorPreservesSUSY,
        mkSupportId AssumptionId.wittenT3SpectrumDiscrete,
        mkSupportId AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent ]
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
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.toWittenIndexData_betaIndependent,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSectorCount.card_pos,
    `PhysicsLogic.QFT.Supersymmetry.SUSYBoundaryConditionData.selectedPreservedSupercharge_fixed,
    `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation.nonzeroWitnessAt,
    `PhysicsLogic.QFT.Supersymmetry.SupersymmetricVacuumCriterion.exists_vacuum_of_label,
    `PhysicsLogic.QFT.Supersymmetry.FourDimensionalN1SYMData.hasSupersymmetricVacuum_of_label,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken,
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
      [ { description := "The SU(N) quantized vacuum-sector count-equals-rank theorem is not yet derived; the repo only has the SU(2) finite carrier boundary."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction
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
          kind := SiblingKind.gapClosure },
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
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at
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
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken
          kind := SiblingKind.strengthening
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction) } ] }

def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperLogic
    status := ReaderReconstructionStatus.fails
    argumentChain := argumentChainRecords
    theoremInventory := theoremNames
    blockingGaps :=
      [ `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
        `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ]
    requiredLedgers :=
      [ `PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger ] }

end PhysicsLogic.Papers.WittenConstraints
