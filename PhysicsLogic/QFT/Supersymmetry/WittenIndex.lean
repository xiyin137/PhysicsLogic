import PhysicsLogic.QFT.Supersymmetry.Index
import PhysicsLogic.QFT.Supersymmetry.SYM4d
import PhysicsLogic.QFT.GaugeTheory.FlatConnectionsOnTori

/-!
# Reusable Witten-Index Claim Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.GaugeTheory

universe u v w x

structure WittenIndexFramework where
  id : String
  theory : FourDimensionalN1SYMData
  regulator : CompactifiedSYMRegulator
  /-- The finite-volume regulator is the regulator for this exact 4d theory,
      not an unrelated compactified system. -/
  regulator_theory_matches : regulator.theory = theory
  indexData : WittenIndexData
  /-- The Witten index is computed for the effective supersymmetric quantum
      mechanics produced by the regulator bridge. -/
  index_system_matches_effectiveQuantumMechanics :
    indexData.system = regulator.effectiveQuantumMechanics
  /-- Preserved four-dimensional boundary supercharge labels are interpreted as
      actual supercharge operators of the regulated index system. -/
  boundarySuperchargeToIndexSupercharge :
    regulator.compactification.boundaryCondition.SuperchargeLabel ->
      SuperchargeData indexData.system.stateSpace
  /-- The selected boundary-preserved supercharge is the selected supercharge
      whose algebra enters the Witten-index trace. -/
  selectedBoundarySuperchargeMapsToSelectedIndexSupercharge :
    boundarySuperchargeToIndexSupercharge
      (regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      indexData.system.algebra.selectedSupercharge
  support : WittenIndexSupport
  /-- The support package refers to this exact index datum. -/
  support_index_matches : support.index = indexData

/-- The compact spatial regulator used for the Witten-index computation
preserves the supersymmetry needed by the target four-dimensional theory. -/
structure T3RegulatorPreservesSupersymmetry
    (framework : WittenIndexFramework) where
  regulatorTheoryMatches :
    framework.regulator.theory = framework.theory
  indexSystemMatchesEffectiveQuantumMechanics :
    framework.indexData.system =
      framework.regulator.effectiveQuantumMechanics
  effectiveStateSpaceMatches :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.regulator.theory.algebraStateSpace
  indexSystemStateSpaceMatchesTargetTheory :
    framework.indexData.system.stateSpace =
      framework.theory.algebraStateSpace
  selectedPreservedSuperchargeFixed :
    framework.regulator.compactification.boundaryCondition.boundaryActionOnSupercharge
      framework.regulator.compactification.boundaryCondition.condition
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge
  selectedBoundarySuperchargeMapsToIndexSupercharge :
    framework.boundarySuperchargeToIndexSupercharge
      (framework.regulator.compactification.boundaryCondition.preservedSuperchargeLabel
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge) =
      framework.indexData.system.algebra.selectedSupercharge

/-- The selected compactified regulator preserves the relevant supersymmetry
whenever its bridge data identifies the effective state space and supplies a
selected preserved supercharge fixed by the boundary action. -/
def WittenIndexFramework.t3RegulatorPreservesSupersymmetry
    (framework : WittenIndexFramework) :
    T3RegulatorPreservesSupersymmetry framework := by
  exact
    { regulatorTheoryMatches := framework.regulator_theory_matches
      indexSystemMatchesEffectiveQuantumMechanics :=
        framework.index_system_matches_effectiveQuantumMechanics
      effectiveStateSpaceMatches :=
        framework.regulator.regulatorBridge.effectiveStateSpaceMatches
      indexSystemStateSpaceMatchesTargetTheory := by
        calc
          framework.indexData.system.stateSpace =
              framework.regulator.effectiveQuantumMechanics.stateSpace :=
            congrArg SUSYQuantumMechanics.stateSpace
              framework.index_system_matches_effectiveQuantumMechanics
          _ = framework.regulator.theory.algebraStateSpace :=
            framework.regulator.regulatorBridge.effectiveStateSpaceMatches
          _ = framework.theory.algebraStateSpace := by
            rw [framework.regulator_theory_matches]
      selectedPreservedSuperchargeFixed :=
        framework.regulator.compactification.boundaryCondition.selectedPreservedSupercharge_fixed
      selectedBoundarySuperchargeMapsToIndexSupercharge :=
        framework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge }

/-- Witten 1982 gap 2: the regulated theory has the discrete/trace-class
analytic control needed for a well-defined, beta-independent integer index.
The trace-class and discrete-spectrum support ids live in the regulated
quantum-mechanics datum that this proposition ranges over. -/
structure RegulatedWittenIndexAnalyticControl
    (framework : WittenIndexFramework) : Prop where
  indexDefined : WittenIndexDefined framework.indexData
  betaIndependent : WittenIndexBetaIndependent framework.indexData

/-- Trace-definition plus beta-independence data give the analytic-control
predicate used by the obstruction theorem. -/
theorem WittenIndexFramework.regulatedAnalyticControl
    (framework : WittenIndexFramework)
    (h_beta : WittenIndexBetaIndependent framework.indexData) :
    RegulatedWittenIndexAnalyticControl framework := by
  exact
    { indexDefined :=
        { traceFormula := by
            intro beta h_beta_pos
            exact framework.indexData.traceFormula beta h_beta_pos }
      betaIndependent := h_beta }

namespace RegulatedWittenIndexAnalyticControl

/-- Analytic control includes the β-independence needed to move a nonzero
index witness from one positive trace parameter to any other positive trace
parameter. -/
theorem nonzero_at_positive
    {framework : WittenIndexFramework}
    (control : RegulatedWittenIndexAnalyticControl framework)
    (h_nonzero : NonzeroWittenIndexWitness framework.indexData)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 :=
  control.betaIndependent.nonzero_at_positive
    framework.indexData h_nonzero beta h_beta

end RegulatedWittenIndexAnalyticControl

/-- A theorem boundary for the finite sector-count part of Witten's index
calculation.

The sector carrier is the quantized low-energy vacuum sector associated to flat
torus data, not the raw classical flat-moduli quotient.  The displayed equation
requires the regulated Witten index to equal the cardinality of that carrier at
each positive trace parameter. -/
structure QuantizedVacuumSectorIndexComputation
    (framework : WittenIndexFramework.{u, v, w, x})
    {G : Type u} [Group G] (n : ℕ)
    (sector : QuantizedVacuumSector.{u, v} G n) where
  sectorCount : QuantizedVacuumSectorCount sector
  indexValue_eq_sectorCount :
    letI : Fintype sector.Sector := sectorCount.sectorFintype
    ∀ beta, 0 < framework.indexData.betaValue beta ->
      framework.indexData.indexValue beta = (Fintype.card sector.Sector : Int)
  traceReductionSupport : SupportId

namespace QuantizedVacuumSectorIndexComputation

theorem sector_card_pos
    {framework : WittenIndexFramework.{u, v, w, x}}
    {G : Type u} [Group G] {n : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (computation :
      QuantizedVacuumSectorIndexComputation framework n sector) :
    letI : Fintype sector.Sector := computation.sectorCount.sectorFintype
    0 < Fintype.card sector.Sector := by
  exact computation.sectorCount.card_pos

theorem index_ne_zero_at
    {framework : WittenIndexFramework.{u, v, w, x}}
    {G : Type u} [Group G] {n : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (computation :
      QuantizedVacuumSectorIndexComputation framework n sector)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 := by
  letI : Fintype sector.Sector := computation.sectorCount.sectorFintype
  have h_card_pos : 0 < Fintype.card sector.Sector :=
    computation.sector_card_pos
  have h_card_ne_zero : Fintype.card sector.Sector ≠ 0 :=
    Nat.ne_of_gt h_card_pos
  have h_card_cast_ne_zero : ((Fintype.card sector.Sector : Nat) : Int) ≠ 0 := by
    exact_mod_cast h_card_ne_zero
  rw [computation.indexValue_eq_sectorCount beta h_beta]
  exact h_card_cast_ne_zero

def nonzeroWitnessAt
    {framework : WittenIndexFramework.{u, v, w, x}}
    {G : Type u} [Group G] {n : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (computation :
      QuantizedVacuumSectorIndexComputation framework n sector)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    NonzeroWittenIndexWitness framework.indexData :=
  { beta := beta
    beta_positive := h_beta
    index_ne_zero := computation.index_ne_zero_at beta h_beta }

end QuantizedVacuumSectorIndexComputation

/-- A reusable ranked finite vacuum-sector reduction for Witten-index
computations.

The rank is tied to the finite quantized-sector carrier by the displayed count
equation.  This is the reusable library shape behind paper-specific SU(N)
sector-count steps: it proves rank positivity and nonzero Witten index from the
sector-count certificate instead of accepting either as a separate premise. -/
structure RankedQuantizedVacuumSectorIndexReduction
    (framework : WittenIndexFramework.{u, v, w, x}) (n : ℕ) where
  rank : ℕ
  GaugeGroup : Type u
  [gaugeGroupStructure : Group GaugeGroup]
  quantizedSector : QuantizedVacuumSector.{u, v} GaugeGroup n
  indexComputation :
    QuantizedVacuumSectorIndexComputation framework n quantizedSector
  sectorCount_eq_rank :
    indexComputation.sectorCount.count = rank
  rankSupport : SupportId
  sectorReductionSupport : SupportId

namespace RankedQuantizedVacuumSectorIndexReduction

theorem rank_positive
    {framework : WittenIndexFramework.{u, v, w, x}} {n : ℕ}
    (reduction : RankedQuantizedVacuumSectorIndexReduction framework n) :
    0 < reduction.rank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  rw [← reduction.sectorCount_eq_rank]
  exact reduction.indexComputation.sectorCount.count_positive

theorem indexValue_eq_rank
    {framework : WittenIndexFramework.{u, v, w, x}} {n : ℕ}
    (reduction : RankedQuantizedVacuumSectorIndexReduction framework n)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta = (reduction.rank : Int) := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  letI : Fintype reduction.quantizedSector.Sector :=
    reduction.indexComputation.sectorCount.sectorFintype
  calc
    framework.indexData.indexValue beta =
        (Fintype.card reduction.quantizedSector.Sector : Int) :=
      reduction.indexComputation.indexValue_eq_sectorCount beta h_beta
    _ = (reduction.indexComputation.sectorCount.count : Int) := by
      exact_mod_cast reduction.indexComputation.sectorCount.card_eq_count
    _ = (reduction.rank : Int) := by
      exact_mod_cast reduction.sectorCount_eq_rank

theorem index_ne_zero_at
    {framework : WittenIndexFramework.{u, v, w, x}} {n : ℕ}
    (reduction : RankedQuantizedVacuumSectorIndexReduction framework n)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 := by
  have h_rank_ne_zero : reduction.rank ≠ 0 :=
    Nat.ne_of_gt reduction.rank_positive
  have h_rank_cast_ne_zero : ((reduction.rank : ℤ) ≠ 0) := by
    exact_mod_cast h_rank_ne_zero
  rw [reduction.indexValue_eq_rank beta h_beta]
  exact h_rank_cast_ne_zero

def nonzeroIndexWitness
    {framework : WittenIndexFramework.{u, v, w, x}} {n : ℕ}
    (reduction : RankedQuantizedVacuumSectorIndexReduction framework n)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    NonzeroWittenIndexWitness framework.indexData :=
  by
    exact
      { beta := beta
        beta_positive := h_beta
        index_ne_zero := reduction.index_ne_zero_at beta h_beta }

end RankedQuantizedVacuumSectorIndexReduction

/-- SU(N)-specific ranked sector reduction for Witten-index computations on
the spatial three-torus.

The `gaugeRank` field is the paper's `N`: the law
`sectorRank_eq_gaugeRank` states that the finite quantized vacuum-sector
reduction has exactly that rank.  This keeps the SU(N) sector-count boundary
separate from the generic fact that a positive finite sector count gives a
nonzero index. -/
structure SUNQuantizedVacuumSectorIndexReduction
    (framework : WittenIndexFramework.{u, v, w, x}) where
  gaugeRank : ℕ
  t3Reduction : RankedQuantizedVacuumSectorIndexReduction framework 3
  sectorRank_eq_gaugeRank : t3Reduction.rank = gaugeRank
  rankSupport : SupportId

namespace SUNQuantizedVacuumSectorIndexReduction

theorem gaugeRank_positive
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    0 < reduction.gaugeRank := by
  rw [← reduction.sectorRank_eq_gaugeRank]
  exact reduction.t3Reduction.rank_positive

theorem indexValue_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta = (reduction.gaugeRank : Int) := by
  rw [reduction.t3Reduction.indexValue_eq_rank beta h_beta]
  exact_mod_cast reduction.sectorRank_eq_gaugeRank

theorem index_ne_zero_at
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 := by
  have h_rank_ne_zero : reduction.gaugeRank ≠ 0 :=
    Nat.ne_of_gt reduction.gaugeRank_positive
  have h_rank_cast_ne_zero : ((reduction.gaugeRank : ℤ) ≠ 0) := by
    exact_mod_cast h_rank_ne_zero
  rw [reduction.indexValue_eq_gaugeRank beta h_beta]
  exact h_rank_cast_ne_zero

def nonzeroIndexWitness
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    NonzeroWittenIndexWitness framework.indexData :=
  { beta := beta
    beta_positive := h_beta
    index_ne_zero := reduction.index_ne_zero_at beta h_beta }

end SUNQuantizedVacuumSectorIndexReduction

/-- A typed regulated-vacuum witness produced on the compactified effective
supersymmetric quantum mechanics side of the Witten-index argument. -/
structure RegulatedSupersymmetricVacuumWitness
    (framework : WittenIndexFramework) where
  label :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.VacuumLabel

namespace RegulatedSupersymmetricVacuumWitness

def state
    {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace.State :=
  framework.regulator.effectiveQuantumMechanics.vacuumCriterion.vacuumState
    witness.label

def stateWitness
    {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.VacuumStateWitness
      witness.state :=
  { label := witness.label
    state_eq := rfl }

def isRegulatedVacuum
    {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      witness.state :=
  ⟨witness.stateWitness⟩

theorem zeroEnergy
    {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      witness.state :=
  framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum_zeroEnergy
    witness.isRegulatedVacuum

theorem annihilatedBySupercharges
    {framework : WittenIndexFramework}
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      witness.state :=
  framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum_annihilatedBySupercharges
    witness.isRegulatedVacuum

end RegulatedSupersymmetricVacuumWitness

/-- Witten 1982 gap 3: continuum/vacuum bridge used by the obstruction
argument.

This bridge is intentionally split into two Lean-visible obligations.  The
nonzero regulated index first produces a regulated supersymmetric-vacuum
witness for the compactified effective quantum mechanics, and a separate
transfer law turns that witness into a vacuum of the target four-dimensional
theory. -/
structure ContinuumIndexVacuumBridge
    (framework : WittenIndexFramework) where
  regulatedVacuumFromNonzeroIndex :
    T3RegulatorPreservesSupersymmetry framework ->
    RegulatedWittenIndexAnalyticControl framework ->
      NonzeroWittenIndexWitness framework.indexData ->
        RegulatedSupersymmetricVacuumWitness framework
  targetVacuumFromRegulated :
    RegulatedSupersymmetricVacuumWitness framework ->
      HasSupersymmetricVacuum framework.theory

namespace ContinuumIndexVacuumBridge

theorem vacuumFromNonzeroIndex
    {framework : WittenIndexFramework}
    (bridge : ContinuumIndexVacuumBridge framework)
    (h_regulator : T3RegulatorPreservesSupersymmetry framework)
    (h_analytic : RegulatedWittenIndexAnalyticControl framework)
    (h_nonzero : NonzeroWittenIndexWitness framework.indexData) :
    HasSupersymmetricVacuum framework.theory :=
  bridge.targetVacuumFromRegulated
    (bridge.regulatedVacuumFromNonzeroIndex
      h_regulator h_analytic h_nonzero)

end ContinuumIndexVacuumBridge

structure IndexObstructionData where
  id : String
  framework : WittenIndexFramework
  /-- The regulated trace has the analytic control needed for an integer
      beta-independent Witten index. -/
  analyticControl : RegulatedWittenIndexAnalyticControl framework
  /-- The nonzero regulated index implies a supersymmetric vacuum only through
      the explicit continuum/vacuum bridge, conditional on the regulator and
      analytic-control obligations. -/
  continuumBridge : ContinuumIndexVacuumBridge framework
  nonzeroIndexSupport : SupportId
  obstructionSupport : SupportId
  regulatorPreservesSupport : SupportId
  analyticControlSupport : SupportId
  continuumBridgeSupport : SupportId
  /-- The paper/library claim whose supersymmetry-breaking branch is obstructed.
      This must be a typed claim id, not a prose-only target statement. -/
  targetClaim : ClaimId

def IndexObstructionData.supportDependencies
    (data : IndexObstructionData) :
    List SupportId :=
  [ data.nonzeroIndexSupport,
    data.obstructionSupport,
    data.regulatorPreservesSupport,
    data.analyticControlSupport,
    data.continuumBridgeSupport ]

/-- The Lean-visible intermediate in Witten's obstruction argument: once the
regulator preservation, analytic control, and continuum/vacuum bridge are part
of the obstruction datum, a nonzero regulated index produces a supersymmetric
vacuum of the target four-dimensional theory. -/
theorem IndexObstructionData.vacuumFromNonzeroIndex
    (data : IndexObstructionData)
    (h_nonzero : NonzeroWittenIndexWitness data.framework.indexData) :
    HasSupersymmetricVacuum data.framework.theory :=
  data.continuumBridge.vacuumFromNonzeroIndex
    data.framework.t3RegulatorPreservesSupersymmetry
    data.analyticControl
    h_nonzero

structure IndexObstructsSUSYBreaking
    (data : IndexObstructionData) : Prop where
  obstruction :
    NonzeroWittenIndexWitness data.framework.indexData ->
      ¬ SupersymmetrySpontaneouslyBroken data.framework.theory

theorem IndexObstructionData.obstructsSUSYBreaking
    (data : IndexObstructionData) :
    IndexObstructsSUSYBreaking data := by
  exact
    { obstruction := by
        intro h_nonzero h_broken
        exact h_broken.noSupersymmetricVacuum
          (data.vacuumFromNonzeroIndex h_nonzero) }

/-- A reusable computed Witten-index obstruction step.

The finite/ranked vacuum-sector calculation supplies the selected positive-β
nonzero index.  Analytic control transports that nonzero index to every
positive β, and the continuum bridge turns the nonzero regulated index into a
supersymmetric vacuum of the target four-dimensional theory. -/
structure RankedIndexObstructionStep (n : ℕ) where
  data : IndexObstructionData
  sectorReduction : RankedQuantizedVacuumSectorIndexReduction data.framework n
  beta : data.framework.indexData.Beta
  betaPositive : 0 < data.framework.indexData.betaValue beta

namespace RankedIndexObstructionStep

theorem indexValue_eq_rank {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    step.data.framework.indexData.indexValue step.beta =
      (step.sectorReduction.rank : Int) :=
  step.sectorReduction.indexValue_eq_rank step.beta step.betaPositive

def nonzeroIndex {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    NonzeroWittenIndexWitness step.data.framework.indexData :=
  { beta := step.beta
    beta_positive := step.betaPositive
    index_ne_zero :=
      step.sectorReduction.index_ne_zero_at step.beta step.betaPositive }

theorem indexNonzeroAtPositive {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (beta : step.data.framework.indexData.Beta)
    (h_beta : 0 < step.data.framework.indexData.betaValue beta) :
    step.data.framework.indexData.indexValue beta ≠ 0 :=
  step.data.analyticControl.nonzero_at_positive step.nonzeroIndex beta h_beta

def supersymmetricVacuum {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    HasSupersymmetricVacuum step.data.framework.theory :=
  IndexObstructionData.vacuumFromNonzeroIndex step.data step.nonzeroIndex

def notSpontaneouslyBroken {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    ¬ SupersymmetrySpontaneouslyBroken step.data.framework.theory :=
  fun h_broken =>
    h_broken.noSupersymmetricVacuum step.supersymmetricVacuum

end RankedIndexObstructionStep

/-- A Witten obstruction step whose finite-sector input is explicitly the
SU(N) `T^3` sector-count boundary. -/
structure SUNIndexObstructionStep where
  rankedStep : RankedIndexObstructionStep 3
  sectorReduction :
    SUNQuantizedVacuumSectorIndexReduction rankedStep.data.framework
  sectorReduction_matches_rankedStep :
    sectorReduction.t3Reduction = rankedStep.sectorReduction

namespace SUNIndexObstructionStep

theorem indexValue_eq_gaugeRank
    (step : SUNIndexObstructionStep) :
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta =
      (step.sectorReduction.gaugeRank : Int) := by
  calc
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta =
        (step.rankedStep.sectorReduction.rank : Int) :=
      step.rankedStep.indexValue_eq_rank
    _ = (step.sectorReduction.t3Reduction.rank : Int) := by
      rw [← step.sectorReduction_matches_rankedStep]
    _ = (step.sectorReduction.gaugeRank : Int) := by
      exact_mod_cast step.sectorReduction.sectorRank_eq_gaugeRank

def nonzeroIndex
    (step : SUNIndexObstructionStep) :
    NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData :=
  step.rankedStep.nonzeroIndex

theorem indexNonzeroAtPositive
    (step : SUNIndexObstructionStep)
    (beta : step.rankedStep.data.framework.indexData.Beta)
    (h_beta : 0 < step.rankedStep.data.framework.indexData.betaValue beta) :
    step.rankedStep.data.framework.indexData.indexValue beta ≠ 0 :=
  step.rankedStep.indexNonzeroAtPositive beta h_beta

def supersymmetricVacuum
    (step : SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  step.rankedStep.supersymmetricVacuum

def notSpontaneouslyBroken
    (step : SUNIndexObstructionStep) :
    ¬ SupersymmetrySpontaneouslyBroken step.rankedStep.data.framework.theory :=
  fun h_broken =>
    h_broken.noSupersymmetricVacuum step.supersymmetricVacuum

end SUNIndexObstructionStep

end PhysicsLogic.QFT.Supersymmetry
