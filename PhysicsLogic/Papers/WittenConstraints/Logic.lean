import PhysicsLogic.Assumptions
import PhysicsLogic.Examples.SU2T3VacuumSector
import PhysicsLogic.Examples.SUSYHarmonicOscillator
import PhysicsLogic.PaperLogic
import PhysicsLogic.Papers.WittenConstraints.Supports
import PhysicsLogic.Papers.WittenConstraints.SourceBoundaries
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

/-- Reader-facing spine of Witten's index obstruction argument.

The large `WittenIndexPaperLogic` record below still exposes detailed ledger
and source-boundary projections for audits.  This compact record is the paper
argument a reader should inspect first: paired-spectrum cancellation,
β-independence, zero-mode survival, the SU(N) source boundary, regulator and
analytic source boundaries, continuum transfer, and the final obstruction. -/
structure WittenIndexPaperArgument where
  t3BoundarySetup : T3BoundarySuperchargeStep
  finiteCutoffTrace :
    ∀ beta cutoff, FiniteCutoffWittenTraceStep beta cutoff
  traceExpressionSupertraceLaw :
    ∀ (index : WittenIndexData) (beta : index.Beta),
      0 < index.betaValue beta ->
        GradedSupertraceExpressionLaw index.system index.TraceExpression
          (index.traceExpressionAt beta)
  positiveEnergyTracePairingLaw :
    WittenIndexData -> PositiveEnergyTracePairingLaw
  positiveEnergyTracePairingSupport :
    ∀ index : WittenIndexData,
      index.positiveEnergyPairingLaw.support =
        index.positiveEnergyPairingSupport
  pairedSpectrumTraceCancellation :
    ∀ {Beta : Type*} (spectrum : FinitePairedSpectrum Beta) (beta : Beta),
      spectrum.gradedTraceReal beta = (spectrum.zeroModeIndex : ℝ)
  betaIndependence :
    ∀ {Beta : Type*} (spectrum : FinitePairedSpectrum Beta) (beta₁ beta₂ : Beta),
      spectrum.gradedTraceReal beta₁ = spectrum.gradedTraceReal beta₂
  zeroEnergyFromNonzeroIndex :
    ∀ {Beta : Type*} (spectrum : FiniteBlockGroundStateSpectrum Beta),
      (spectrum.toFiniteBlockPairedSpectrum.toFinitePairedSpectrum).zeroModeIndex ≠ 0 ->
        ∃ state : spectrum.State,
          spectrum.zeroEnergyCondition state ∧ spectrum.IsZeroModeState state
  suNSectorReductionFromSource :
    ∀ {framework : WittenIndexFramework},
      SUNSectorCountSourceBoundary framework ->
        SUNQuantizedVacuumSectorIndexReduction framework
  suNIndexNonzeroFromReduction :
    ∀ {framework : WittenIndexFramework},
      SUNQuantizedVacuumSectorIndexReduction framework ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          NonzeroWittenIndexWitness framework.indexData
  regulatorPreservationFromSource :
    ∀ {framework : WittenIndexFramework},
      T3RegulatorPreservationSourceBoundary framework ->
        T3RegulatorPreservesSupersymmetry framework
  analyticControlFromSource :
    ∀ {data : IndexObstructionData},
      T3AnalyticControlSourceBoundary data ->
        RegulatedWittenIndexAnalyticControl data.framework
  regulatedVacuumFromNonzero :
    ∀ data : IndexObstructionData,
      NonzeroWittenIndexWitness data.framework.indexData ->
        RegulatedSupersymmetricVacuumWitness data.framework
  targetVacuumFromContinuum :
    ∀ {data : IndexObstructionData},
      ContinuumVacuumBridgeSourceBoundary data ->
        NonzeroWittenIndexWitness data.framework.indexData ->
          HasSupersymmetricVacuum data.framework.theory
  obstructionFromNonzero :
    ∀ data : IndexObstructionData,
      NonzeroWittenIndexWitness data.framework.indexData ->
        ¬ SupersymmetrySpontaneouslyBroken data.framework.theory

noncomputable def wittenIndexPaperArgument : WittenIndexPaperArgument :=
  { t3BoundarySetup := t3BoundarySuperchargeStep
    finiteCutoffTrace := finiteCutoffWittenTraceStep
    traceExpressionSupertraceLaw := by
      intro index beta h_beta
      exact index.supertraceLawAt beta h_beta
    positiveEnergyTracePairingLaw := by
      intro index
      exact index.positiveEnergyPairingLaw
    positiveEnergyTracePairingSupport := by
      intro index
      exact index.positiveEnergyPairingLaw_support_eq
    pairedSpectrumTraceCancellation := by
      intro Beta spectrum beta
      exact spectrum.gradedTraceReal_eq_zeroModeIndex beta
    betaIndependence := by
      intro Beta spectrum beta₁ beta₂
      exact spectrum.gradedTraceReal_betaIndependent beta₁ beta₂
    zeroEnergyFromNonzeroIndex := by
      intro Beta spectrum h_nonzero
      exact spectrum.zeroModeIndex_nonzero_implies_zeroEnergyState h_nonzero
    suNSectorReductionFromSource :=
      SUNSectorCountSourceBoundary.toIndexReduction
    suNIndexNonzeroFromReduction := by
      intro framework reduction beta h_beta
      exact reduction.nonzeroIndexWitness beta h_beta
    regulatorPreservationFromSource :=
      T3RegulatorPreservationSourceBoundary.toPreservation
    analyticControlFromSource :=
      T3AnalyticControlSourceBoundary.toAnalyticControl
    regulatedVacuumFromNonzero := by
      intro data witness
      exact data.regulatedVacuumFromNonzeroIndex witness
    targetVacuumFromContinuum :=
      ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex
    obstructionFromNonzero := by
      intro data witness
      exact (IndexObstructionData.obstructsSUSYBreaking data).obstruction witness }


structure WittenIndexPaperLogic where
  paperArgument : WittenIndexPaperArgument
  t3BoundarySupercharges : T3BoundarySuperchargeStep
  finiteCutoffTrace :
    ∀ beta cutoff, FiniteCutoffWittenTraceStep beta cutoff
  indexDataTraceExpressionSupertraceLaw :
    ∀ (index : WittenIndexData) (beta : index.Beta),
      0 < index.betaValue beta ->
        GradedSupertraceExpressionLaw index.system index.TraceExpression
          (index.traceExpressionAt beta)
  indexDataPositiveEnergyTracePairingLaw :
    WittenIndexData -> PositiveEnergyTracePairingLaw
  indexDataPositiveEnergyTracePairingSupport :
    ∀ index : WittenIndexData,
      index.positiveEnergyPairingLaw.support =
        index.positiveEnergyPairingSupport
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
  sectorReductionDualCoxeterNumberEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        reduction.sectorCountCertificate.dualCoxeterNumber =
          reduction.gaugeRank
  sectorReductionCountEqDualCoxeterNumber :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
      letI : Group reduction.t3Reduction.GaugeGroup :=
        reduction.t3Reduction.gaugeGroupStructure
      reduction.t3Reduction.indexComputation.sectorCount.count =
        reduction.sectorCountCertificate.dualCoxeterNumber
  sectorReductionSectorRankEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        reduction.t3Reduction.rank = reduction.gaugeRank
  sectorReductionSectorRankEqDualCoxeterNumber :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        reduction.t3Reduction.rank =
          reduction.sectorCountCertificate.dualCoxeterNumber
  sectorReductionGaugeRankPositive :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        0 < reduction.gaugeRank
  sectorReductionIndexValueEqGaugeRank :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.indexValue beta = (reduction.gaugeRank : Int)
  sectorReductionIndexValueEqDualCoxeterNumber :
    ∀ {framework : WittenIndexFramework},
      (reduction : SUNQuantizedVacuumSectorIndexReduction framework) ->
        ∀ beta, 0 < framework.indexData.betaValue beta ->
          framework.indexData.indexValue beta =
            (reduction.sectorCountCertificate.dualCoxeterNumber : Int)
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
  sectorCountSourceBoundaryDualCoxeterNumberEqGaugeRank :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      boundary.dualCoxeterNumber = boundary.gaugeRank
  sectorCountSourceBoundaryCertificateDualCoxeterNumberMatchesBoundary :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      boundary.sectorCountCertificate.dualCoxeterNumber =
        boundary.dualCoxeterNumber
  sectorCountSourceBoundaryCertificateDualCoxeterNumberEqGaugeRank :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      boundary.sectorCountCertificate.dualCoxeterNumber =
        boundary.gaugeRank
  sectorCountSourceBoundarySectorCountEqDualCoxeterNumber :
    ∀ {framework : WittenIndexFramework}
      (boundary : SUNSectorCountSourceBoundary framework),
      letI : Group boundary.t3Reduction.GaugeGroup :=
        boundary.t3Reduction.gaugeGroupStructure
      boundary.t3Reduction.indexComputation.sectorCount.count =
        boundary.dualCoxeterNumber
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
  { paperArgument := wittenIndexPaperArgument
    t3BoundarySupercharges := t3BoundarySuperchargeStep
    finiteCutoffTrace := finiteCutoffWittenTraceStep
    indexDataTraceExpressionSupertraceLaw := by
      intro index beta h_beta
      exact index.supertraceLawAt beta h_beta
    indexDataPositiveEnergyTracePairingLaw := by
      intro index
      exact index.positiveEnergyPairingLaw
    indexDataPositiveEnergyTracePairingSupport := by
      intro index
      exact index.positiveEnergyPairingLaw_support_eq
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
    sectorReductionDualCoxeterNumberEqGaugeRank := by
      intro framework reduction
      exact reduction.dualCoxeterNumber_eq_gaugeRank
    sectorReductionCountEqDualCoxeterNumber := by
      intro framework reduction
      exact reduction.sectorCount_eq_dualCoxeterNumber
    sectorReductionSectorRankEqGaugeRank := by
      intro framework reduction
      exact reduction.sectorRank_eq_gaugeRank
    sectorReductionSectorRankEqDualCoxeterNumber := by
      intro framework reduction
      exact reduction.sectorRank_eq_dualCoxeterNumber
    sectorReductionGaugeRankPositive := by
      intro framework reduction
      exact reduction.gaugeRank_positive
    sectorReductionIndexValueEqGaugeRank := by
      intro framework reduction beta h_beta
      exact reduction.indexValue_eq_gaugeRank beta h_beta
    sectorReductionIndexValueEqDualCoxeterNumber := by
      intro framework reduction beta h_beta
      exact reduction.indexValue_eq_dualCoxeterNumber beta h_beta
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
    sectorCountSourceBoundaryDualCoxeterNumberEqGaugeRank := by
      intro framework boundary
      exact boundary.dualCoxeterNumber_eq_gaugeRank
    sectorCountSourceBoundaryCertificateDualCoxeterNumberMatchesBoundary := by
      intro framework boundary
      exact boundary.certificateDualCoxeterNumber_eq_boundary
    sectorCountSourceBoundaryCertificateDualCoxeterNumberEqGaugeRank := by
      intro framework boundary
      exact boundary.certificateDualCoxeterNumber_eq_gaugeRank
    sectorCountSourceBoundarySectorCountEqDualCoxeterNumber := by
      intro framework boundary
      exact boundary.sectorCount_eq_dualCoxeterNumber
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

end PhysicsLogic.Papers.WittenConstraints
