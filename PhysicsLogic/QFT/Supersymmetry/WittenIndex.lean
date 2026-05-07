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

/-- Support alignment for the analytic part of a regulated Witten-index
calculation.

The trace-class/discrete-spectrum, beta-deformation, and positive-energy
pairing inputs are distinct paper obligations.  This record prevents the
analytic-control step from silently replacing those obligations by a single
undifferentiated proposition. -/
structure WittenIndexAnalyticSupportBoundary
    (framework : WittenIndexFramework) where
  definitionSupportMatches :
    framework.indexData.definitionSupport =
      framework.support.definitionSupport
  traceSupportMatches :
    framework.indexData.traceSupport =
      framework.support.spectralSupport
  betaIndependenceSupportMatches :
    framework.indexData.betaIndependenceSupport =
      framework.support.deformationSupport
  positiveEnergyPairingSupportMatches :
    framework.indexData.positiveEnergyPairingSupport =
      framework.support.pairingSupport

namespace WittenIndexFramework

theorem effectiveStateSpaceMatchesTargetTheory
    (framework : WittenIndexFramework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.theory.algebraStateSpace := by
  calc
    framework.regulator.effectiveQuantumMechanics.stateSpace =
        framework.regulator.theory.algebraStateSpace :=
      framework.regulator.regulatorBridge.effectiveStateSpaceMatches
    _ = framework.theory.algebraStateSpace := by
      rw [framework.regulator_theory_matches]

def analyticSupportBoundary
    (framework : WittenIndexFramework) :
    WittenIndexAnalyticSupportBoundary framework :=
  { definitionSupportMatches := by
      calc
        framework.indexData.definitionSupport =
            framework.support.index.definitionSupport := by
          rw [framework.support_index_matches]
        _ = framework.support.definitionSupport :=
          framework.support.definitionSupportMatches
    traceSupportMatches := by
      calc
        framework.indexData.traceSupport =
            framework.support.index.traceSupport := by
          rw [framework.support_index_matches]
        _ = framework.support.spectralSupport :=
          framework.support.spectralSupportMatches
    betaIndependenceSupportMatches := by
      calc
        framework.indexData.betaIndependenceSupport =
            framework.support.index.betaIndependenceSupport := by
          rw [framework.support_index_matches]
        _ = framework.support.deformationSupport :=
          framework.support.deformationSupportMatches
    positiveEnergyPairingSupportMatches := by
      calc
        framework.indexData.positiveEnergyPairingSupport =
            framework.support.index.positiveEnergyPairingSupport := by
          rw [framework.support_index_matches]
        _ = framework.support.pairingSupport :=
          framework.support.pairingSupportMatches }

end WittenIndexFramework

/-- Trace-definition plus beta-independence together with the explicit support
boundary for the regulated analytic step. -/
structure RegulatedWittenIndexAnalyticData
    (framework : WittenIndexFramework) where
  supportBoundary : WittenIndexAnalyticSupportBoundary framework
  supportBoundaryMatchesFramework :
    supportBoundary = framework.analyticSupportBoundary
  indexDefined : WittenIndexDefined framework.indexData
  betaIndependent : WittenIndexBetaIndependent framework.indexData

/-- Witten 1982 gap 2: the regulated theory has the discrete/trace-class
analytic control needed for a well-defined, beta-independent integer index. -/
structure RegulatedWittenIndexAnalyticControl
    (framework : WittenIndexFramework) : Prop where
  indexDefined : WittenIndexDefined framework.indexData
  betaIndependent : WittenIndexBetaIndependent framework.indexData

namespace RegulatedWittenIndexAnalyticData

def toAnalyticControl
    {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework) :
    RegulatedWittenIndexAnalyticControl framework :=
  { indexDefined := data.indexDefined
    betaIndependent := data.betaIndependent }

theorem supportBoundary_eq_framework
    {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework) :
    data.supportBoundary = framework.analyticSupportBoundary :=
  data.supportBoundaryMatchesFramework

theorem traceFormula
    {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.traceValue
        (framework.indexData.traceExpressionAt beta) =
      framework.indexData.indexValue beta :=
  data.indexDefined.traceFormula beta h_beta

def nonzeroWitnessFromTraceValue
    {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta)
    (h_trace :
      framework.indexData.traceValue
          (framework.indexData.traceExpressionAt beta) ≠ 0) :
    NonzeroWittenIndexWitness framework.indexData :=
  WittenIndexDefined.nonzero_of_traceValue_ne_zero
    framework.indexData data.indexDefined beta h_beta h_trace

theorem nonzero_at_positive
    {framework : WittenIndexFramework}
    (data : RegulatedWittenIndexAnalyticData framework)
    (h_nonzero : NonzeroWittenIndexWitness framework.indexData)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta ≠ 0 :=
  data.betaIndependent.nonzero_at_positive
    framework.indexData h_nonzero beta h_beta

end RegulatedWittenIndexAnalyticData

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

def WittenIndexFramework.regulatedAnalyticData
    (framework : WittenIndexFramework)
    (h_beta : WittenIndexBetaIndependent framework.indexData) :
    RegulatedWittenIndexAnalyticData framework :=
  { supportBoundary := framework.analyticSupportBoundary
    supportBoundaryMatchesFramework := rfl
    indexDefined :=
      { traceFormula := by
          intro beta h_beta_pos
          exact framework.indexData.traceFormula beta h_beta_pos }
    betaIndependent := h_beta }

namespace RegulatedWittenIndexAnalyticControl

theorem traceFormula
    {framework : WittenIndexFramework}
    (control : RegulatedWittenIndexAnalyticControl framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.traceValue
        (framework.indexData.traceExpressionAt beta) =
      framework.indexData.indexValue beta :=
  control.indexDefined.traceFormula beta h_beta

def nonzeroWitnessFromTraceValue
    {framework : WittenIndexFramework}
    (control : RegulatedWittenIndexAnalyticControl framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta)
    (h_trace :
      framework.indexData.traceValue
          (framework.indexData.traceExpressionAt beta) ≠ 0) :
    NonzeroWittenIndexWitness framework.indexData :=
  WittenIndexDefined.nonzero_of_traceValue_ne_zero
    framework.indexData control.indexDefined beta h_beta h_trace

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

/-- SU(N)-specific finite sector-count certificate.

This is the source-facing `N`-vacua boundary: the reusable ranked reduction
already ties the Witten index to a finite sector count, while this certificate
uses the reusable gauge-domain model that identifies the finite
quantized-sector carrier with the gauge-rank label set in the SU(N) statement
and records the common classical flat-connection projection boundary.  The
count-equals-rank result is derived from that model rather than stored as a
bare equation. -/
structure SUNQuantizedVacuumSectorCountCertificate
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : RankedQuantizedVacuumSectorIndexReduction framework 3)
    (gaugeRank : ℕ) where
  dualCoxeterNumber : ℕ
  dualCoxeterNumberMatchesGaugeRank : dualCoxeterNumber = gaugeRank
  sectorModel :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    GaugeRankQuantizedVacuumSectorModel reduction.quantizedSector gaugeRank
  support : SupportId
  sectorModelSupportMatches :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    sectorModel.support = support
  sectorModelCountMatchesComputation :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    sectorModel.toCount = reduction.indexComputation.sectorCount

namespace SUNQuantizedVacuumSectorCountCertificate

def sectorModelWitness
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    GaugeRankQuantizedVacuumSectorModel reduction.quantizedSector gaugeRank := by
  exact certificate.sectorModel

def sectorLabelingWitness
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    GaugeRankSectorLabeling reduction.quantizedSector gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  exact (sectorModelWitness certificate).labeling

theorem sectorModelSupport_eq_support
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    (sectorModelWitness certificate).support = certificate.support := by
  exact certificate.sectorModelSupportMatches

theorem sectorModel_toCount_eq_indexComputationCount
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    certificate.sectorModel.toCount =
      reduction.indexComputation.sectorCount := by
  exact certificate.sectorModelCountMatchesComputation

theorem sectorModelWitness_toCount_eq_indexComputationCount
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    (sectorModelWitness certificate).toCount =
      reduction.indexComputation.sectorCount := by
  exact certificate.sectorModelCountMatchesComputation

theorem dualCoxeterNumber_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    certificate.dualCoxeterNumber = gaugeRank :=
  certificate.dualCoxeterNumberMatchesGaugeRank

theorem sectorModelCountSupport_eq_indexComputationSupport
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    (sectorModelWitness certificate).toCount.support =
      reduction.indexComputation.sectorCount.support := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  exact congrArg (fun count => count.support)
    certificate.sectorModelWitness_toCount_eq_indexComputationCount

theorem sectorModelCount_count_eq_indexComputationCount
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    (sectorModelWitness certificate).toCount.count =
      reduction.indexComputation.sectorCount.count := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  exact congrArg (fun count => count.count)
    certificate.sectorModelWitness_toCount_eq_indexComputationCount

theorem indexComputationSectorCountSupport_eq_support
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    reduction.indexComputation.sectorCount.support =
      certificate.support := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  calc
    reduction.indexComputation.sectorCount.support =
        (sectorModelWitness certificate).toCount.support := by
      exact Eq.symm certificate.sectorModelCountSupport_eq_indexComputationSupport
    _ = (sectorModelWitness certificate).support :=
      (sectorModelWitness certificate).count_support_eq_model
    _ = certificate.support :=
      certificate.sectorModelSupport_eq_support

def sectorEquivGaugeLabelsWitness
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    reduction.quantizedSector.Sector ≃ Fin gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  exact (sectorLabelingWitness certificate).sectorEquivGaugeLabels

theorem sectorModel_card_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    letI : Fintype reduction.quantizedSector.Sector :=
      (sectorModelWitness certificate).toCount.sectorFintype
    Fintype.card reduction.quantizedSector.Sector = gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  exact (sectorModelWitness certificate).card_eq_gaugeRank

theorem sectorModel_classicalProjection_eq_base
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    ∀ sector : reduction.quantizedSector.Sector,
      reduction.quantizedSector.classicalFlatConnection sector =
        (sectorModelWitness certificate).classicalBase := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  intro sector
  exact (sectorModelWitness certificate).classicalProjection_eq_base sector

theorem sectorCount_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    reduction.indexComputation.sectorCount.count = gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  letI : Fintype reduction.quantizedSector.Sector :=
    reduction.indexComputation.sectorCount.sectorFintype
  calc
    reduction.indexComputation.sectorCount.count =
        Fintype.card reduction.quantizedSector.Sector := by
      exact Eq.symm reduction.indexComputation.sectorCount.card_eq_count
    _ = Fintype.card (Fin gaugeRank) :=
      Fintype.card_congr (sectorEquivGaugeLabelsWitness certificate)
    _ = gaugeRank := Fintype.card_fin gaugeRank

theorem sectorRank_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    reduction.rank = gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  rw [← reduction.sectorCount_eq_rank]
  exact certificate.sectorCount_eq_gaugeRank

theorem sectorCount_eq_dualCoxeterNumber
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    reduction.indexComputation.sectorCount.count =
      certificate.dualCoxeterNumber := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  calc
    reduction.indexComputation.sectorCount.count = gaugeRank :=
      certificate.sectorCount_eq_gaugeRank
    _ = certificate.dualCoxeterNumber :=
      Eq.symm certificate.dualCoxeterNumber_eq_gaugeRank

theorem sectorRank_eq_dualCoxeterNumber
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    reduction.rank = certificate.dualCoxeterNumber := by
  calc
    reduction.rank = gaugeRank :=
      certificate.sectorRank_eq_gaugeRank
    _ = certificate.dualCoxeterNumber :=
      Eq.symm certificate.dualCoxeterNumber_eq_gaugeRank

theorem sector_card_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
    letI : Fintype reduction.quantizedSector.Sector :=
      reduction.indexComputation.sectorCount.sectorFintype
    Fintype.card reduction.quantizedSector.Sector = gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  letI : Fintype reduction.quantizedSector.Sector :=
    reduction.indexComputation.sectorCount.sectorFintype
  calc
    Fintype.card reduction.quantizedSector.Sector =
        reduction.indexComputation.sectorCount.count :=
      reduction.indexComputation.sectorCount.card_eq_count
    _ = gaugeRank := certificate.sectorCount_eq_gaugeRank

theorem gaugeRank_positive
    {framework : WittenIndexFramework.{u, v, w, x}}
    {reduction : RankedQuantizedVacuumSectorIndexReduction framework 3}
    {gaugeRank : ℕ}
    (certificate :
      SUNQuantizedVacuumSectorCountCertificate reduction gaugeRank) :
    0 < gaugeRank := by
  letI : Group reduction.GaugeGroup := reduction.gaugeGroupStructure
  exact (sectorLabelingWitness certificate).gaugeRank_positive

end SUNQuantizedVacuumSectorCountCertificate

/-- SU(N)-specific ranked sector reduction for Witten-index computations on
the spatial three-torus.

The `gaugeRank` field is the paper's `N`: the law
`sectorCountCertificate` identifies the finite quantized vacuum-sector count
with that rank.  This keeps the SU(N) sector-count boundary separate from the
generic fact that a positive finite sector count gives a nonzero index. -/
structure SUNQuantizedVacuumSectorIndexReduction
    (framework : WittenIndexFramework.{u, v, w, x}) where
  gaugeRank : ℕ
  t3Reduction : RankedQuantizedVacuumSectorIndexReduction framework 3
  sectorCountCertificate :
    SUNQuantizedVacuumSectorCountCertificate t3Reduction gaugeRank
  rankSupport : SupportId

namespace SUNQuantizedVacuumSectorIndexReduction

theorem sectorCount_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    letI : Group reduction.t3Reduction.GaugeGroup :=
      reduction.t3Reduction.gaugeGroupStructure
    reduction.t3Reduction.indexComputation.sectorCount.count =
      reduction.gaugeRank :=
  by
    letI : Group reduction.t3Reduction.GaugeGroup :=
      reduction.t3Reduction.gaugeGroupStructure
    exact reduction.sectorCountCertificate.sectorCount_eq_gaugeRank

theorem sectorRank_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    reduction.t3Reduction.rank = reduction.gaugeRank :=
  reduction.sectorCountCertificate.sectorRank_eq_gaugeRank

theorem sector_card_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    letI : Group reduction.t3Reduction.GaugeGroup :=
      reduction.t3Reduction.gaugeGroupStructure
    letI : Fintype reduction.t3Reduction.quantizedSector.Sector :=
      reduction.t3Reduction.indexComputation.sectorCount.sectorFintype
    Fintype.card reduction.t3Reduction.quantizedSector.Sector =
      reduction.gaugeRank :=
  by
    letI : Group reduction.t3Reduction.GaugeGroup :=
      reduction.t3Reduction.gaugeGroupStructure
    exact reduction.sectorCountCertificate.sector_card_eq_gaugeRank

theorem gaugeRank_positive
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    0 < reduction.gaugeRank := by
  exact reduction.sectorCountCertificate.gaugeRank_positive

theorem dualCoxeterNumber_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    reduction.sectorCountCertificate.dualCoxeterNumber =
      reduction.gaugeRank :=
  reduction.sectorCountCertificate.dualCoxeterNumber_eq_gaugeRank

theorem sectorCount_eq_dualCoxeterNumber
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    letI : Group reduction.t3Reduction.GaugeGroup :=
      reduction.t3Reduction.gaugeGroupStructure
    reduction.t3Reduction.indexComputation.sectorCount.count =
      reduction.sectorCountCertificate.dualCoxeterNumber := by
  letI : Group reduction.t3Reduction.GaugeGroup :=
    reduction.t3Reduction.gaugeGroupStructure
  exact reduction.sectorCountCertificate.sectorCount_eq_dualCoxeterNumber

theorem sectorRank_eq_dualCoxeterNumber
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework) :
    reduction.t3Reduction.rank =
      reduction.sectorCountCertificate.dualCoxeterNumber :=
  reduction.sectorCountCertificate.sectorRank_eq_dualCoxeterNumber

theorem indexValue_eq_gaugeRank
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta = (reduction.gaugeRank : Int) := by
  rw [reduction.t3Reduction.indexValue_eq_rank beta h_beta]
  exact_mod_cast reduction.sectorRank_eq_gaugeRank

theorem indexValue_eq_dualCoxeterNumber
    {framework : WittenIndexFramework.{u, v, w, x}}
    (reduction : SUNQuantizedVacuumSectorIndexReduction framework)
    (beta : framework.indexData.Beta)
    (h_beta : 0 < framework.indexData.betaValue beta) :
    framework.indexData.indexValue beta =
      (reduction.sectorCountCertificate.dualCoxeterNumber : Int) := by
  rw [reduction.indexValue_eq_gaugeRank beta h_beta]
  exact_mod_cast Eq.symm reduction.dualCoxeterNumber_eq_gaugeRank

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

/-- Typed transfer data for the last continuum step in Witten's obstruction
argument.

The regulated compactified system may produce a supersymmetric-vacuum witness,
but the target claim is a vacuum of the four-dimensional theory.  This record
keeps that transfer as a source-supported map into the target theory's own
vacuum-label carrier, with the framework identities that make the transfer
applicable. -/
structure RegulatedToTargetVacuumTransfer
    (framework : WittenIndexFramework) where
  targetVacuumLabel :
    RegulatedSupersymmetricVacuumWitness framework ->
      framework.theory.vacuumCriterion.VacuumLabel
  targetVacuumStateMatchesRegulated :
    ∀ witness,
      (framework.effectiveStateSpaceMatchesTargetTheory ▸ witness.state) =
        framework.theory.vacuumCriterion.vacuumState
          (targetVacuumLabel witness)
  regulatedVacuumSupport : SupportId
  continuumTransferSupport : SupportId

namespace RegulatedToTargetVacuumTransfer

def effectiveStateSpaceMatchesTargetTheory
    {framework : WittenIndexFramework}
    (_transfer : RegulatedToTargetVacuumTransfer framework) :
    framework.regulator.effectiveQuantumMechanics.stateSpace =
      framework.theory.algebraStateSpace :=
  framework.effectiveStateSpaceMatchesTargetTheory

def supportDependencies
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework) :
    List SupportId :=
  [transfer.regulatedVacuumSupport, transfer.continuumTransferSupport]

theorem supportDependencies_eq
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework) :
    transfer.supportDependencies =
      [transfer.regulatedVacuumSupport, transfer.continuumTransferSupport] :=
  rfl

theorem regulatedVacuumSupport_mem_supportDependencies
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework) :
    transfer.regulatedVacuumSupport ∈ transfer.supportDependencies := by
  simp [supportDependencies]

theorem continuumTransferSupport_mem_supportDependencies
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework) :
    transfer.continuumTransferSupport ∈ transfer.supportDependencies := by
  simp [supportDependencies]

def targetVacuumStateWitness
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.theory.vacuumCriterion.VacuumStateWitness
      (transfer.effectiveStateSpaceMatchesTargetTheory ▸ witness.state) :=
  { label := transfer.targetVacuumLabel witness
    state_eq :=
      (transfer.targetVacuumStateMatchesRegulated witness).symm }

def targetVacuumIsVacuum
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    framework.theory.vacuumCriterion.isVacuum
      (transfer.effectiveStateSpaceMatchesTargetTheory ▸ witness.state) :=
  ⟨transfer.targetVacuumStateWitness witness⟩

def targetVacuumFromRegulated
    {framework : WittenIndexFramework}
    (transfer : RegulatedToTargetVacuumTransfer framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    HasSupersymmetricVacuum framework.theory :=
  { vacuumExists :=
      ⟨transfer.effectiveStateSpaceMatchesTargetTheory ▸ witness.state,
        transfer.targetVacuumIsVacuum witness⟩
    selectedVacuaZeroEnergy := by
      intro state h_vacuum
      exact framework.theory.vacuumCriterion.isVacuum_zeroEnergy h_vacuum
    selectedVacuaAnnihilatedBySupercharges := by
      intro state h_vacuum
      exact
        framework.theory.vacuumCriterion.isVacuum_annihilatedBySupercharges
          h_vacuum }

end RegulatedToTargetVacuumTransfer

/-- Witten 1982 gap 3: continuum/vacuum bridge used by the obstruction
argument.

This bridge is intentionally split into two Lean-visible obligations.  The
nonzero regulated index first produces a regulated supersymmetric-vacuum
witness for the compactified effective quantum mechanics, and a separate
typed transfer law turns that witness into a vacuum label of the target
four-dimensional theory. -/
structure ContinuumIndexVacuumBridge
    (framework : WittenIndexFramework) where
  regulatedVacuumFromNonzeroIndex :
    T3RegulatorPreservesSupersymmetry framework ->
    RegulatedWittenIndexAnalyticControl framework ->
      NonzeroWittenIndexWitness framework.indexData ->
        RegulatedSupersymmetricVacuumWitness framework
  targetVacuumTransfer : RegulatedToTargetVacuumTransfer framework

namespace ContinuumIndexVacuumBridge

def targetVacuumFromRegulated
    {framework : WittenIndexFramework}
    (bridge : ContinuumIndexVacuumBridge framework)
    (witness : RegulatedSupersymmetricVacuumWitness framework) :
    HasSupersymmetricVacuum framework.theory :=
  bridge.targetVacuumTransfer.targetVacuumFromRegulated witness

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
  /-- The regulated trace has the support-boundary, trace-definition, and
      beta-independence data needed for an integer Witten index. -/
  analyticData : RegulatedWittenIndexAnalyticData framework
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

theorem IndexObstructionData.supportDependencies_eq
    (data : IndexObstructionData) :
    data.supportDependencies =
      [ data.nonzeroIndexSupport,
        data.obstructionSupport,
        data.regulatorPreservesSupport,
        data.analyticControlSupport,
        data.continuumBridgeSupport ] :=
  rfl

def IndexObstructionData.analyticSupportBoundary
    (data : IndexObstructionData) :
    WittenIndexAnalyticSupportBoundary data.framework :=
  data.analyticData.supportBoundary

theorem IndexObstructionData.analyticSupportBoundary_eq_framework
    (data : IndexObstructionData) :
    data.analyticSupportBoundary =
      data.framework.analyticSupportBoundary :=
  data.analyticData.supportBoundary_eq_framework

def IndexObstructionData.analyticControl
    (data : IndexObstructionData) :
    RegulatedWittenIndexAnalyticControl data.framework :=
  data.analyticData.toAnalyticControl

theorem IndexObstructionData.analyticDefinitionSupportMatches
    (data : IndexObstructionData) :
    data.framework.indexData.definitionSupport =
      data.framework.support.definitionSupport :=
  data.analyticSupportBoundary.definitionSupportMatches

theorem IndexObstructionData.analyticTraceSupportMatches
    (data : IndexObstructionData) :
    data.framework.indexData.traceSupport =
      data.framework.support.spectralSupport :=
  data.analyticSupportBoundary.traceSupportMatches

theorem IndexObstructionData.analyticBetaIndependenceSupportMatches
    (data : IndexObstructionData) :
    data.framework.indexData.betaIndependenceSupport =
      data.framework.support.deformationSupport :=
  data.analyticSupportBoundary.betaIndependenceSupportMatches

theorem IndexObstructionData.analyticPositiveEnergyPairingSupportMatches
    (data : IndexObstructionData) :
    data.framework.indexData.positiveEnergyPairingSupport =
      data.framework.support.pairingSupport :=
  data.analyticSupportBoundary.positiveEnergyPairingSupportMatches

theorem IndexObstructionData.analyticTraceFormula
    (data : IndexObstructionData)
    (beta : data.framework.indexData.Beta)
    (h_beta : 0 < data.framework.indexData.betaValue beta) :
    data.framework.indexData.traceValue
        (data.framework.indexData.traceExpressionAt beta) =
      data.framework.indexData.indexValue beta :=
  data.analyticData.traceFormula beta h_beta

/-- The regulated-vacuum intermediate in Witten's obstruction argument.

This is the compactified effective-quantum-mechanics vacuum produced before
the final transfer to a vacuum of the target four-dimensional theory. -/
def IndexObstructionData.regulatedVacuumFromNonzeroIndex
    (data : IndexObstructionData)
    (h_nonzero : NonzeroWittenIndexWitness data.framework.indexData) :
    RegulatedSupersymmetricVacuumWitness data.framework :=
  data.continuumBridge.regulatedVacuumFromNonzeroIndex
    data.framework.t3RegulatorPreservesSupersymmetry
    data.analyticControl
    h_nonzero

theorem IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy
    (data : IndexObstructionData)
    (h_nonzero : NonzeroWittenIndexWitness data.framework.indexData) :
    data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      (data.regulatedVacuumFromNonzeroIndex h_nonzero).state :=
  (data.regulatedVacuumFromNonzeroIndex h_nonzero).zeroEnergy

theorem IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges
    (data : IndexObstructionData)
    (h_nonzero : NonzeroWittenIndexWitness data.framework.indexData) :
    data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      (data.regulatedVacuumFromNonzeroIndex h_nonzero).state :=
  (data.regulatedVacuumFromNonzeroIndex h_nonzero).annihilatedBySupercharges

theorem IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum
    (data : IndexObstructionData)
    (h_nonzero : NonzeroWittenIndexWitness data.framework.indexData) :
    data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      (data.regulatedVacuumFromNonzeroIndex h_nonzero).state :=
  (data.regulatedVacuumFromNonzeroIndex h_nonzero).isRegulatedVacuum

/-- The target-theory vacuum transfer attached to the obstruction datum. -/
def IndexObstructionData.targetVacuumTransfer
    (data : IndexObstructionData) :
    RegulatedToTargetVacuumTransfer data.framework :=
  data.continuumBridge.targetVacuumTransfer

theorem IndexObstructionData.targetVacuumTransfer_eq_continuumBridge
    (data : IndexObstructionData) :
    data.targetVacuumTransfer =
      data.continuumBridge.targetVacuumTransfer :=
  rfl

theorem IndexObstructionData.targetVacuumTransferSupportDependencies_eq
    (data : IndexObstructionData) :
    data.targetVacuumTransfer.supportDependencies =
      [ data.targetVacuumTransfer.regulatedVacuumSupport,
        data.targetVacuumTransfer.continuumTransferSupport ] :=
  RegulatedToTargetVacuumTransfer.supportDependencies_eq
    data.targetVacuumTransfer

def IndexObstructionData.targetVacuumLabelFromRegulated
    (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumLabel :=
  data.targetVacuumTransfer.targetVacuumLabel witness

theorem IndexObstructionData.targetVacuumStateMatchesRegulated
    (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) =
      data.framework.theory.vacuumCriterion.vacuumState
        (data.targetVacuumLabelFromRegulated witness) :=
  data.targetVacuumTransfer.targetVacuumStateMatchesRegulated witness

def IndexObstructionData.targetVacuumStateWitnessFromRegulated
    (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.VacuumStateWitness
      (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  data.targetVacuumTransfer.targetVacuumStateWitness witness

def IndexObstructionData.targetVacuumIsVacuumFromRegulated
    (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    data.framework.theory.vacuumCriterion.isVacuum
      (data.targetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory ▸
        witness.state) :=
  data.targetVacuumTransfer.targetVacuumIsVacuum witness

def IndexObstructionData.targetVacuumFromRegulated
    (data : IndexObstructionData)
    (witness : RegulatedSupersymmetricVacuumWitness data.framework) :
    HasSupersymmetricVacuum data.framework.theory :=
  data.targetVacuumTransfer.targetVacuumFromRegulated witness

/-- The Lean-visible intermediate in Witten's obstruction argument: once the
regulator preservation, analytic control, and continuum/vacuum bridge are part
of the obstruction datum, a nonzero regulated index produces a supersymmetric
vacuum of the target four-dimensional theory. -/
theorem IndexObstructionData.vacuumFromNonzeroIndex
    (data : IndexObstructionData)
    (h_nonzero : NonzeroWittenIndexWitness data.framework.indexData) :
    HasSupersymmetricVacuum data.framework.theory :=
  data.targetVacuumFromRegulated
    (data.regulatedVacuumFromNonzeroIndex h_nonzero)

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

def regulatedVacuumFromNonzero {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    RegulatedSupersymmetricVacuumWitness step.data.framework :=
  step.data.regulatedVacuumFromNonzeroIndex witness

def regulatedVacuum {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    RegulatedSupersymmetricVacuumWitness step.data.framework :=
  step.regulatedVacuumFromNonzero step.nonzeroIndex

theorem regulatedVacuumFromNonzero_zeroEnergy {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      (step.regulatedVacuumFromNonzero witness).state :=
  (step.regulatedVacuumFromNonzero witness).zeroEnergy

theorem regulatedVacuumFromNonzero_annihilatedBySupercharges {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      (step.regulatedVacuumFromNonzero witness).state :=
  (step.regulatedVacuumFromNonzero witness).annihilatedBySupercharges

theorem regulatedVacuumFromNonzero_isRegulatedVacuum {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (witness : NonzeroWittenIndexWitness step.data.framework.indexData) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      (step.regulatedVacuumFromNonzero witness).state :=
  (step.regulatedVacuumFromNonzero witness).isRegulatedVacuum

theorem regulatedVacuum_zeroEnergy {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      step.regulatedVacuum.state :=
  step.regulatedVacuum.zeroEnergy

theorem regulatedVacuum_annihilatedBySupercharges {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      step.regulatedVacuum.state :=
  step.regulatedVacuum.annihilatedBySupercharges

theorem regulatedVacuum_isRegulatedVacuum {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    step.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      step.regulatedVacuum.state :=
  step.regulatedVacuum.isRegulatedVacuum

def targetVacuumFromRegulatedWitness {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (witness : RegulatedSupersymmetricVacuumWitness step.data.framework) :
    HasSupersymmetricVacuum step.data.framework.theory :=
  step.data.targetVacuumFromRegulated witness

theorem targetVacuumFromRegulatedWitness_eq_data {n : ℕ}
    (step : RankedIndexObstructionStep n)
    (witness : RegulatedSupersymmetricVacuumWitness step.data.framework) :
    step.targetVacuumFromRegulatedWitness witness =
      step.data.targetVacuumFromRegulated witness :=
  rfl

def targetVacuumFromRegulated {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    HasSupersymmetricVacuum step.data.framework.theory :=
  step.targetVacuumFromRegulatedWitness step.regulatedVacuum

theorem targetVacuumFromRegulated_eq_data {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    step.targetVacuumFromRegulated =
      step.data.targetVacuumFromRegulated step.regulatedVacuum :=
  rfl

def supersymmetricVacuum {n : ℕ}
    (step : RankedIndexObstructionStep n) :
    HasSupersymmetricVacuum step.data.framework.theory :=
  step.targetVacuumFromRegulated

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

theorem selectedIndex_ne_zero
    (step : SUNIndexObstructionStep) :
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta ≠ 0 := by
  have h_rank_ne_zero : step.sectorReduction.gaugeRank ≠ 0 :=
    Nat.ne_of_gt step.sectorReduction.gaugeRank_positive
  have h_rank_cast_ne_zero : ((step.sectorReduction.gaugeRank : ℤ) ≠ 0) := by
    exact_mod_cast h_rank_ne_zero
  rw [step.indexValue_eq_gaugeRank]
  exact h_rank_cast_ne_zero

theorem indexValue_eq_dualCoxeterNumber
    (step : SUNIndexObstructionStep) :
    step.rankedStep.data.framework.indexData.indexValue step.rankedStep.beta =
      (step.sectorReduction.sectorCountCertificate.dualCoxeterNumber : Int) := by
  rw [step.indexValue_eq_gaugeRank]
  exact_mod_cast Eq.symm step.sectorReduction.dualCoxeterNumber_eq_gaugeRank

def nonzeroIndex
    (step : SUNIndexObstructionStep) :
    NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData :=
  step.rankedStep.nonzeroIndex

def nonzeroIndexFromGaugeRank
    (step : SUNIndexObstructionStep) :
    NonzeroWittenIndexWitness step.rankedStep.data.framework.indexData :=
  { beta := step.rankedStep.beta
    beta_positive := step.rankedStep.betaPositive
    index_ne_zero := step.selectedIndex_ne_zero }

theorem indexNonzeroAtPositive
    (step : SUNIndexObstructionStep)
    (beta : step.rankedStep.data.framework.indexData.Beta)
    (h_beta : 0 < step.rankedStep.data.framework.indexData.betaValue beta) :
    step.rankedStep.data.framework.indexData.indexValue beta ≠ 0 :=
  step.rankedStep.indexNonzeroAtPositive beta h_beta

theorem indexNonzeroAtPositiveFromGaugeRank
    (step : SUNIndexObstructionStep)
    (beta : step.rankedStep.data.framework.indexData.Beta)
    (h_beta : 0 < step.rankedStep.data.framework.indexData.betaValue beta) :
    step.rankedStep.data.framework.indexData.indexValue beta ≠ 0 :=
  step.rankedStep.data.analyticControl.nonzero_at_positive
    step.nonzeroIndexFromGaugeRank beta h_beta

def regulatedVacuumFromGaugeRank
    (step : SUNIndexObstructionStep) :
    RegulatedSupersymmetricVacuumWitness step.rankedStep.data.framework :=
  step.rankedStep.regulatedVacuumFromNonzero step.nonzeroIndexFromGaugeRank

theorem regulatedVacuumFromGaugeRank_zeroEnergy
    (step : SUNIndexObstructionStep) :
    step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.zeroEnergyCondition
      step.regulatedVacuumFromGaugeRank.state :=
  step.regulatedVacuumFromGaugeRank.zeroEnergy

theorem regulatedVacuumFromGaugeRank_annihilatedBySupercharges
    (step : SUNIndexObstructionStep) :
    step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.annihilatedBySupercharges
      step.regulatedVacuumFromGaugeRank.state :=
  step.regulatedVacuumFromGaugeRank.annihilatedBySupercharges

theorem regulatedVacuumFromGaugeRank_isRegulatedVacuum
    (step : SUNIndexObstructionStep) :
    step.rankedStep.data.framework.regulator.effectiveQuantumMechanics.vacuumCriterion.isVacuum
      step.regulatedVacuumFromGaugeRank.state :=
  step.regulatedVacuumFromGaugeRank.isRegulatedVacuum

def targetVacuumFromRegulatedGaugeRank
    (step : SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  step.rankedStep.data.targetVacuumFromRegulated
    step.regulatedVacuumFromGaugeRank

theorem targetVacuumFromRegulatedGaugeRank_eq_data
    (step : SUNIndexObstructionStep) :
    step.targetVacuumFromRegulatedGaugeRank =
      step.rankedStep.data.targetVacuumFromRegulated
        step.regulatedVacuumFromGaugeRank :=
  rfl

def supersymmetricVacuum
    (step : SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  step.rankedStep.supersymmetricVacuum

def supersymmetricVacuumFromGaugeRank
    (step : SUNIndexObstructionStep) :
    HasSupersymmetricVacuum step.rankedStep.data.framework.theory :=
  step.targetVacuumFromRegulatedGaugeRank

theorem supersymmetricVacuumFromGaugeRank_eq_targetVacuum
    (step : SUNIndexObstructionStep) :
    step.supersymmetricVacuumFromGaugeRank =
      step.targetVacuumFromRegulatedGaugeRank :=
  rfl

theorem supersymmetricVacuumFromGaugeRank_eq_data
    (step : SUNIndexObstructionStep) :
    step.supersymmetricVacuumFromGaugeRank =
      step.rankedStep.data.targetVacuumFromRegulated
        step.regulatedVacuumFromGaugeRank :=
  rfl

def notSpontaneouslyBroken
    (step : SUNIndexObstructionStep) :
    ¬ SupersymmetrySpontaneouslyBroken step.rankedStep.data.framework.theory :=
  fun h_broken =>
    h_broken.noSupersymmetricVacuum step.supersymmetricVacuum

def notSpontaneouslyBrokenFromGaugeRank
    (step : SUNIndexObstructionStep) :
    ¬ SupersymmetrySpontaneouslyBroken step.rankedStep.data.framework.theory :=
  fun h_broken =>
    h_broken.noSupersymmetricVacuum step.supersymmetricVacuumFromGaugeRank

end SUNIndexObstructionStep

end PhysicsLogic.QFT.Supersymmetry
