import PhysicsLogic.Framework.UnitarySimilarityDecoupling
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Bogner, Furnstahl, and Perry 2007

This module parses the original similarity-renormalization-group application
to nucleon-nucleon interactions. The continuous unitary-flow route retains
actual finite Hamiltonian matrices, unitary similarity, the kinetic-energy
commutator, the anti-Hermitian generator, double-commutator evolution, and
the inverse-fourth-root resolution scale. The convergence route retains an
actual free-resolvent potential kernel, nonzero Weinberg eigenvectors, and
the exact strict geometric Born-series convergence threshold. Momentum-space
suppression, invariant two-body observables, numerical convergence evidence,
and omitted three-body contributions remain distinct source-qualified routes.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BognerFurnstahlPerry2007

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uHamiltonian uUnitary uGenerator uSector uContent uPotential
  uEquation uFlow uChannel uObservable uBasis uOperator

inductive Regime where
  | nuclearProblem
  | srgDecoupling
  | observablePreservation
  | convergenceEvidence
  | threeBodyScope
deriving DecidableEq, Repr

inductive Theory where
  | chiralNuclearHamiltonianTheory
deriving DecidableEq, Repr

inductive World where
  | selectedTwoNucleonSystem
deriving DecidableEq, Repr

/-- Typed source route for continuous nuclear SRG decoupling. -/
inductive BognerFurnstahlPerryUnitaryDecouplingDerivation where
  | continuousSrgMomentumSuppressionAndTwoBodyPreservation

/-- A finite selected momentum subspace with actual rational operator entries. -/
abbrev FiniteNuclearOperator := Matrix (Fin 2) (Fin 2) Rat

def finiteNuclearOperator
    (zeroZero zeroOne oneZero oneOne : Rat) : FiniteNuclearOperator :=
  fun row column =>
    if row = 0 then
      if column = 0 then zeroZero else zeroOne
    else if column = 0 then oneZero else oneOne

/-- The source commutator is actual matrix multiplication, not an operator label. -/
def nuclearOperatorCommutator
    (first second : FiniteNuclearOperator) : FiniteNuclearOperator :=
  first * second - second * first

/--
Equations (1)-(5) retain a proof-free finite shadow of the actual kinetic
operator, flowing Hamiltonian, unitary derivative, generator, and scale.
-/
structure FiniteNuclearSrgOperatorReadout where
  relativeKineticEnergy : FiniteNuclearOperator
  initialHamiltonian : FiniteNuclearOperator
  flowingHamiltonian : FiniteNuclearOperator
  flowingPotential : FiniteNuclearOperator
  unitaryTransformation : FiniteNuclearOperator
  unitaryDerivative : FiniteNuclearOperator
  antiHermitianGenerator : FiniteNuclearOperator
  hamiltonianDerivative : FiniteNuclearOperator
  flowParameter : Rat
  resolutionLambda : Rat
  diagonalBandWidth : Rat

namespace FiniteNuclearSrgOperatorReadout

def SourceUnitarySimilarityAt
    (readout : FiniteNuclearSrgOperatorReadout) : Prop :=
  readout.unitaryTransformation.transpose *
      readout.unitaryTransformation = 1 /\
    readout.unitaryTransformation *
        readout.unitaryTransformation.transpose = 1 /\
      readout.flowingHamiltonian =
          readout.unitaryTransformation * readout.initialHamiltonian *
            readout.unitaryTransformation.transpose /\
        readout.flowingHamiltonian =
          readout.relativeKineticEnergy + readout.flowingPotential

def SourceAntiHermitianGeneratorAt
    (readout : FiniteNuclearSrgOperatorReadout) : Prop :=
  readout.antiHermitianGenerator =
      readout.unitaryDerivative * readout.unitaryTransformation.transpose /\
    readout.antiHermitianGenerator.transpose = -readout.antiHermitianGenerator

def SourceKineticEnergyGeneratorAt
    (readout : FiniteNuclearSrgOperatorReadout) : Prop :=
  readout.antiHermitianGenerator =
    nuclearOperatorCommutator
      readout.relativeKineticEnergy readout.flowingHamiltonian

def SourceDoubleCommutatorFlowAt
    (readout : FiniteNuclearSrgOperatorReadout) : Prop :=
  readout.hamiltonianDerivative =
      nuclearOperatorCommutator
        readout.antiHermitianGenerator readout.flowingHamiltonian /\
    readout.hamiltonianDerivative =
      nuclearOperatorCommutator
        (nuclearOperatorCommutator
          readout.relativeKineticEnergy readout.flowingHamiltonian)
        readout.flowingHamiltonian

def SourceFourthRootResolutionAt
    (readout : FiniteNuclearSrgOperatorReadout) : Prop :=
  0 < readout.flowParameter /\
    0 < readout.resolutionLambda /\
      readout.resolutionLambda ^ 4 * readout.flowParameter = 1 /\
        readout.diagonalBandWidth = readout.resolutionLambda ^ 2

def SourceOperatorFormulaAt
    (readout : FiniteNuclearSrgOperatorReadout) : Prop :=
  readout.SourceUnitarySimilarityAt /\
    readout.SourceAntiHermitianGeneratorAt /\
      readout.SourceKineticEnergyGeneratorAt /\
        readout.SourceDoubleCommutatorFlowAt /\
          readout.SourceFourthRootResolutionAt

def physicalSourceOperatorReadout : FiniteNuclearSrgOperatorReadout where
  relativeKineticEnergy := finiteNuclearOperator 0 0 0 1
  initialHamiltonian := finiteNuclearOperator 0 1 1 (5 / 4)
  flowingHamiltonian := finiteNuclearOperator 0 1 1 (5 / 4)
  flowingPotential := finiteNuclearOperator 0 1 1 (1 / 4)
  unitaryTransformation := finiteNuclearOperator 1 0 0 1
  unitaryDerivative := finiteNuclearOperator 0 (-1) 1 0
  antiHermitianGenerator := finiteNuclearOperator 0 (-1) 1 0
  hamiltonianDerivative := finiteNuclearOperator (-2) (-5 / 4) (-5 / 4) 2
  flowParameter := 1
  resolutionLambda := 1
  diagonalBandWidth := 1

theorem physical_source_operator_realizes_exact_double_commutator_flow :
    physicalSourceOperatorReadout.SourceOperatorFormulaAt := by
  unfold SourceOperatorFormulaAt SourceUnitarySimilarityAt
    SourceAntiHermitianGeneratorAt SourceKineticEnergyGeneratorAt
    SourceDoubleCommutatorFlowAt SourceFourthRootResolutionAt
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  all_goals
    try
      norm_num [physicalSourceOperatorReadout]
  all_goals
    ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [physicalSourceOperatorReadout, finiteNuclearOperator,
        nuclearOperatorCommutator, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply]

def antiHermitianButWrongGeneratorReadout : FiniteNuclearSrgOperatorReadout :=
  { physicalSourceOperatorReadout with
      unitaryDerivative := finiteNuclearOperator 0 0 0 0
      antiHermitianGenerator := finiteNuclearOperator 0 0 0 0 }

theorem antihermitian_generator_does_not_supply_selected_kinetic_commutator :
    antiHermitianButWrongGeneratorReadout.SourceUnitarySimilarityAt /\
      antiHermitianButWrongGeneratorReadout.SourceAntiHermitianGeneratorAt /\
        ¬SourceKineticEnergyGeneratorAt
          antiHermitianButWrongGeneratorReadout := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [antiHermitianButWrongGeneratorReadout,
      SourceUnitarySimilarityAt] using
      physical_source_operator_realizes_exact_double_commutator_flow.1
  · unfold SourceAntiHermitianGeneratorAt
    constructor <;> ext row column <;>
      fin_cases row <;> fin_cases column <;>
        norm_num [antiHermitianButWrongGeneratorReadout,
          physicalSourceOperatorReadout, finiteNuclearOperator,
          Matrix.mul_apply, Fin.sum_univ_succ]
  · intro generator
    have mismatch :=
      congrArg (fun operator : FiniteNuclearOperator => operator 0 1)
        generator
    norm_num [antiHermitianButWrongGeneratorReadout,
      physicalSourceOperatorReadout, nuclearOperatorCommutator,
      finiteNuclearOperator, Matrix.mul_apply, Fin.sum_univ_succ] at mismatch

def correctGeneratorWithoutDoubleCommutatorReadout :
    FiniteNuclearSrgOperatorReadout :=
  { physicalSourceOperatorReadout with
      hamiltonianDerivative := finiteNuclearOperator 0 0 0 0 }

theorem kinetic_generator_does_not_supply_double_commutator_evolution :
    SourceKineticEnergyGeneratorAt
        correctGeneratorWithoutDoubleCommutatorReadout /\
      ¬SourceDoubleCommutatorFlowAt
        correctGeneratorWithoutDoubleCommutatorReadout := by
  constructor
  · simpa [correctGeneratorWithoutDoubleCommutatorReadout,
      SourceKineticEnergyGeneratorAt] using
      physical_source_operator_realizes_exact_double_commutator_flow.2.2.1
  · intro flow
    have mismatch :=
      congrArg (fun operator : FiniteNuclearOperator => operator 0 0)
        flow.1
    norm_num [correctGeneratorWithoutDoubleCommutatorReadout,
      physicalSourceOperatorReadout, nuclearOperatorCommutator,
      finiteNuclearOperator, Matrix.mul_apply, Fin.sum_univ_succ] at mismatch

def sourceFourthRootResolutionReadout : FiniteNuclearSrgOperatorReadout :=
  { physicalSourceOperatorReadout with
      flowParameter := 1 / 16
      resolutionLambda := 2
      diagonalBandWidth := 4 }

def incorrectlySquaredResolutionReadout : FiniteNuclearSrgOperatorReadout :=
  { physicalSourceOperatorReadout with
      flowParameter := 1 / 16
      resolutionLambda := 4
      diagonalBandWidth := 16 }

theorem source_resolution_uses_inverse_fourth_not_inverse_square_root :
    sourceFourthRootResolutionReadout.SourceFourthRootResolutionAt /\
      sourceFourthRootResolutionReadout.resolutionLambda = 2 /\
        incorrectlySquaredResolutionReadout.resolutionLambda = 4 /\
          ¬incorrectlySquaredResolutionReadout.SourceFourthRootResolutionAt := by
  norm_num [SourceFourthRootResolutionAt, sourceFourthRootResolutionReadout,
    incorrectlySquaredResolutionReadout, physicalSourceOperatorReadout]

def finiteNuclearDeterminant
    (operator : FiniteNuclearOperator) : Rat :=
  operator 0 0 * operator 1 1 - operator 0 1 * operator 1 0

def nonunitaryHamiltonianCongruenceReadout :
    FiniteNuclearSrgOperatorReadout :=
  { physicalSourceOperatorReadout with
      unitaryTransformation := finiteNuclearOperator 2 0 0 1
      flowingHamiltonian := finiteNuclearOperator 0 2 2 (5 / 4)
      flowingPotential := finiteNuclearOperator 0 2 2 (1 / 4) }

theorem nonunitary_hamiltonian_congruence_does_not_preserve_spectrum :
    nonunitaryHamiltonianCongruenceReadout.flowingHamiltonian =
        nonunitaryHamiltonianCongruenceReadout.unitaryTransformation *
          nonunitaryHamiltonianCongruenceReadout.initialHamiltonian *
            nonunitaryHamiltonianCongruenceReadout.unitaryTransformation.transpose /\
      finiteNuclearDeterminant
          nonunitaryHamiltonianCongruenceReadout.initialHamiltonian = -1 /\
        finiteNuclearDeterminant
            nonunitaryHamiltonianCongruenceReadout.flowingHamiltonian = -4 /\
          ¬nonunitaryHamiltonianCongruenceReadout.SourceUnitarySimilarityAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [nonunitaryHamiltonianCongruenceReadout,
        physicalSourceOperatorReadout, finiteNuclearOperator,
        Matrix.mul_apply, Fin.sum_univ_succ]
  · decide +kernel
  · decide +kernel
  · intro unitary
    have mismatch :=
      congrArg (fun operator : FiniteNuclearOperator => operator 0 0)
        unitary.1
    norm_num [nonunitaryHamiltonianCongruenceReadout,
      physicalSourceOperatorReadout, finiteNuclearOperator, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply] at mismatch

end FiniteNuclearSrgOperatorReadout

/--
The selected Weinberg diagnostic keeps the actual free resolvent, potential,
eigenvector, eigenvalue, and source energy rather than a convergence label.
-/
structure FiniteWeinbergBornReadout where
  relativeKineticEnergy : FiniteNuclearOperator
  potential : FiniteNuclearOperator
  freeResolvent : FiniteNuclearOperator
  selectedEnergy : Rat
  selectedEigenvector : Fin 2 -> Rat
  selectedEigenvalue : Rat

namespace FiniteWeinbergBornReadout

def sourceEnergyMinusKinetic
    (readout : FiniteWeinbergBornReadout) : FiniteNuclearOperator :=
  finiteNuclearOperator readout.selectedEnergy 0 0 readout.selectedEnergy -
    readout.relativeKineticEnergy

def sourceWeinbergKernel
    (readout : FiniteWeinbergBornReadout) : FiniteNuclearOperator :=
  readout.freeResolvent * readout.potential

def SourceWeinbergEigenmodeAt
    (readout : FiniteWeinbergBornReadout) : Prop :=
  readout.selectedEnergy ≤ 0 /\
    readout.freeResolvent * readout.sourceEnergyMinusKinetic = 1 /\
      readout.sourceEnergyMinusKinetic * readout.freeResolvent = 1 /\
        (exists component, readout.selectedEigenvector component ≠ 0) /\
          readout.sourceWeinbergKernel.mulVec readout.selectedEigenvector =
            fun component =>
              readout.selectedEigenvalue * readout.selectedEigenvector component

def BornSeriesConvergesAt
    (readout : FiniteWeinbergBornReadout) : Prop :=
  Summable fun order : Nat => (readout.selectedEigenvalue : Real) ^ order

def bornPartialSum
    (readout : FiniteWeinbergBornReadout)
    (maximumOrder : Nat) : Rat :=
  (Finset.range (maximumOrder + 1)).sum fun order =>
    readout.selectedEigenvalue ^ order

theorem born_series_converges_exactly_below_source_eigenvalue_threshold
    (readout : FiniteWeinbergBornReadout) :
    readout.BornSeriesConvergesAt <->
      |(readout.selectedEigenvalue : Real)| < 1 := by
  change
    (Summable fun order : Nat =>
      (readout.selectedEigenvalue : Real) ^ order) <->
        |(readout.selectedEigenvalue : Real)| < 1
  simpa only [Real.norm_eq_abs] using
    (summable_geometric_iff_norm_lt_one
      (ξ := (readout.selectedEigenvalue : Real)))

def repulsiveSourceEigenmode
    (magnitude : Rat) : FiniteWeinbergBornReadout where
  relativeKineticEnergy := finiteNuclearOperator 0 0 0 1
  potential := finiteNuclearOperator magnitude 0 0 0
  freeResolvent := finiteNuclearOperator (-1) 0 0 (-1 / 2)
  selectedEnergy := -1
  selectedEigenvector := fun component => if component = 0 then 1 else 0
  selectedEigenvalue := -magnitude

theorem diagonal_source_resolvent_realizes_actual_weinberg_eigenmode
    (magnitude : Rat) :
    (repulsiveSourceEigenmode magnitude).SourceWeinbergEigenmodeAt := by
  unfold SourceWeinbergEigenmodeAt
  refine ⟨by norm_num [repulsiveSourceEigenmode], ?_, ?_, ?_, ?_⟩
  · ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [repulsiveSourceEigenmode, sourceEnergyMinusKinetic,
        finiteNuclearOperator, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply]
  · ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [repulsiveSourceEigenmode, sourceEnergyMinusKinetic,
        finiteNuclearOperator, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply]
  · exact ⟨0, by norm_num [repulsiveSourceEigenmode]⟩
  · funext component
    fin_cases component <;>
      norm_num [repulsiveSourceEigenmode, sourceWeinbergKernel,
        finiteNuclearOperator, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_succ]

theorem initial_repulsive_source_eigenmode_is_nonperturbative :
    (repulsiveSourceEigenmode 2).SourceWeinbergEigenmodeAt /\
      (repulsiveSourceEigenmode 2).selectedEigenvalue = -2 /\
        (repulsiveSourceEigenmode 2).bornPartialSum 3 = -5 /\
          ¬(repulsiveSourceEigenmode 2).BornSeriesConvergesAt := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact diagonal_source_resolvent_realizes_actual_weinberg_eigenmode 2
  · decide +kernel
  · intro convergence
    have magnitude :=
      (born_series_converges_exactly_below_source_eigenvalue_threshold
        (repulsiveSourceEigenmode 2)).1 convergence
    norm_num [repulsiveSourceEigenmode] at magnitude

theorem evolved_repulsive_source_eigenmode_has_convergent_born_series :
    (repulsiveSourceEigenmode (1 / 2)).SourceWeinbergEigenmodeAt /\
      (repulsiveSourceEigenmode (1 / 2)).selectedEigenvalue = -1 / 2 /\
        (repulsiveSourceEigenmode (1 / 2)).bornPartialSum 3 = 5 / 8 /\
          (repulsiveSourceEigenmode (1 / 2)).BornSeriesConvergesAt := by
  refine ⟨?_, by norm_num [repulsiveSourceEigenmode], ?_, ?_⟩
  · exact diagonal_source_resolvent_realizes_actual_weinberg_eigenmode (1 / 2)
  · decide +kernel
  · apply (born_series_converges_exactly_below_source_eigenvalue_threshold
      (repulsiveSourceEigenmode (1 / 2))).2
    norm_num [repulsiveSourceEigenmode]

theorem negative_repulsive_eigenvalue_alone_does_not_imply_perturbativeness :
    (repulsiveSourceEigenmode 2).SourceWeinbergEigenmodeAt /\
      (repulsiveSourceEigenmode 2).selectedEigenvalue < 0 /\
        ¬(repulsiveSourceEigenmode 2).BornSeriesConvergesAt := by
  obtain ⟨eigenmode, _, _, divergent⟩ :=
    initial_repulsive_source_eigenmode_is_nonperturbative
  exact ⟨eigenmode, by norm_num [repulsiveSourceEigenmode], divergent⟩

theorem reduced_repulsive_eigenvalue_need_not_cross_perturbative_threshold :
    (repulsiveSourceEigenmode (3 / 2)).SourceWeinbergEigenmodeAt /\
      |(repulsiveSourceEigenmode (3 / 2)).selectedEigenvalue| <
        |(repulsiveSourceEigenmode 2).selectedEigenvalue| /\
        ¬(repulsiveSourceEigenmode (3 / 2)).BornSeriesConvergesAt := by
  refine ⟨diagonal_source_resolvent_realizes_actual_weinberg_eigenmode _, ?_, ?_⟩
  · norm_num [repulsiveSourceEigenmode]
  · intro convergent
    have threshold :=
      (born_series_converges_exactly_below_source_eigenvalue_threshold
        (repulsiveSourceEigenmode (3 / 2))).1 convergent
    norm_num [repulsiveSourceEigenmode] at threshold

theorem source_weinberg_threshold_is_strict_at_unit_magnitude :
    (repulsiveSourceEigenmode 1).SourceWeinbergEigenmodeAt /\
      |(repulsiveSourceEigenmode 1).selectedEigenvalue| = 1 /\
        (repulsiveSourceEigenmode 1).bornPartialSum 3 = 0 /\
          ¬(repulsiveSourceEigenmode 1).BornSeriesConvergesAt := by
  refine ⟨diagonal_source_resolvent_realizes_actual_weinberg_eigenmode _, ?_,
    ?_, ?_⟩
  · norm_num [repulsiveSourceEigenmode]
  · decide +kernel
  · intro convergent
    have threshold :=
      (born_series_converges_exactly_below_source_eigenvalue_threshold
        (repulsiveSourceEigenmode 1)).1 convergent
    norm_num [repulsiveSourceEigenmode] at threshold

theorem finite_born_partial_sum_does_not_establish_infinite_convergence :
    (repulsiveSourceEigenmode 2).bornPartialSum 3 = -5 /\
      ¬(repulsiveSourceEigenmode 2).BornSeriesConvergesAt :=
  ⟨initial_repulsive_source_eigenmode_is_nonperturbative.2.2.1,
    initial_repulsive_source_eigenmode_is_nonperturbative.2.2.2⟩

def positiveEnergyOutsideSourceDomain : FiniteWeinbergBornReadout :=
  { repulsiveSourceEigenmode (1 / 2) with selectedEnergy := 1 }

theorem convergent_eigenvalue_does_not_supply_nonpositive_source_energy :
    positiveEnergyOutsideSourceDomain.BornSeriesConvergesAt /\
      ¬positiveEnergyOutsideSourceDomain.SourceWeinbergEigenmodeAt := by
  constructor
  · apply (born_series_converges_exactly_below_source_eigenvalue_threshold
      positiveEnergyOutsideSourceDomain).2
    norm_num [positiveEnergyOutsideSourceDomain, repulsiveSourceEigenmode]
  · intro source
    have invalid := source.1
    norm_num [positiveEnergyOutsideSourceDomain] at invalid

def noncommutingWeinbergOperatorReadout : FiniteWeinbergBornReadout :=
  { repulsiveSourceEigenmode 2 with
      potential := finiteNuclearOperator 0 1 1 0 }

theorem free_resolvent_and_nuclear_potential_do_not_commute :
    noncommutingWeinbergOperatorReadout.freeResolvent *
        noncommutingWeinbergOperatorReadout.potential ≠
      noncommutingWeinbergOperatorReadout.potential *
        noncommutingWeinbergOperatorReadout.freeResolvent := by
  intro commutes
  have wrong :=
    congrArg (fun operator : FiniteNuclearOperator => operator 0 1)
      commutes
  norm_num [noncommutingWeinbergOperatorReadout, repulsiveSourceEigenmode,
    finiteNuclearOperator, Matrix.mul_apply, Fin.sum_univ_succ] at wrong

def zeroWeinbergEigenvectorReadout : FiniteWeinbergBornReadout :=
  { repulsiveSourceEigenmode 2 with
      selectedEigenvector := fun _ => 0 }

theorem zero_eigenvector_satisfies_equation_without_defining_eigenmode :
    zeroWeinbergEigenvectorReadout.sourceWeinbergKernel.mulVec
          zeroWeinbergEigenvectorReadout.selectedEigenvector =
        (fun component =>
          zeroWeinbergEigenvectorReadout.selectedEigenvalue *
            zeroWeinbergEigenvectorReadout.selectedEigenvector component) /\
      ¬zeroWeinbergEigenvectorReadout.SourceWeinbergEigenmodeAt := by
  constructor
  · funext component
    fin_cases component <;>
      norm_num [zeroWeinbergEigenvectorReadout, repulsiveSourceEigenmode,
        sourceWeinbergKernel, finiteNuclearOperator, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_succ]
  · intro source
    obtain ⟨component, nonzero⟩ := source.2.2.2.1
    exact nonzero (by rfl)

end FiniteWeinbergBornReadout

structure BognerFurnstahlPerryTypes where
  System : Type uSystem
  Hamiltonian : Type uHamiltonian
  UnitaryTransformation : Type uUnitary
  Generator : Type uGenerator
  MomentumSector : Type uSector
  ObservableContent : Type uContent
  Potential : Type uPotential
  FlowEquation : Type uEquation
  FlowParameter : Type uFlow
  PartialWaveChannel : Type uChannel
  Observable : Type uObservable
  Basis : Type uBasis
  ManyBodyOperator : Type uOperator

structure PaperFramework (T : BognerFurnstahlPerryTypes) where
  system : T.System
  initialHamiltonian : T.Hamiltonian
  evolvedHamiltonian : T.Hamiltonian
  initialPotential : T.Potential
  evolvedPotential : T.Potential
  unitaryFlow : T.UnitaryTransformation
  antiHermitianGenerator : T.Generator
  doubleCommutatorEquation : T.FlowEquation
  flowParameter : T.FlowParameter
  sourceOperatorReadout : FiniteNuclearSrgOperatorReadout
  initialWeinbergReadout : FiniteWeinbergBornReadout
  evolvedWeinbergReadout : FiniteWeinbergBornReadout
  selectedIncomingMomentumValue : Real
  selectedOutgoingMomentumValue : Real
  flowParameterValue : T.FlowParameter -> Real
  hbarSquaredOverNucleonMassValue : Real
  potentialMatrixElementValueAt :
    T.Potential -> T.PartialWaveChannel -> T.FlowParameter -> Real -> Real ->
      Real
  initialPotentialMatrixElementValueAt :
    T.Potential -> T.PartialWaveChannel -> Real -> Real -> Real
  potentialFlowDerivativeValueAt :
    T.Potential -> T.PartialWaveChannel -> T.FlowParameter -> Real -> Real ->
      Real
  farOffDiagonalMomentumSector : T.MomentumSector
  selectedTwoBodyObservables : T.ObservableContent
  selectedChannel : T.PartialWaveChannel
  phaseShiftObservable : T.Observable
  deuteronObservable : T.Observable
  finiteOscillatorBasis : T.Basis
  inducedThreeBodyOperator : T.ManyBodyOperator

  validity : ValidityContext T.System Regime

  hamiltonianRepresentsSystemAt :
    T.Hamiltonian -> T.System -> Regime -> Prop
  potentialBelongsToHamiltonianAt :
    T.Potential -> T.Hamiltonian -> T.System -> Regime -> Prop
  phaseEquivalentPotentialSelectedAt :
    T.Potential -> T.System -> Regime -> Prop
  strongShortRangeRepulsionAt :
    T.Potential -> T.System -> Regime -> Prop
  strongTensorForceAt : T.Potential -> T.System -> Regime -> Prop
  wavefunctionsStronglyCorrelatedAt : T.System -> Regime -> Prop
  fewAndManyBodyProblemNonperturbativeAt : T.System -> Regime -> Prop

  continuousUnitaryFlowRouteAppliesAt : T.System -> Regime -> Prop
  unitaryFlowContinuousInParameterAt :
    T.UnitaryTransformation -> T.FlowParameter -> T.System -> Regime -> Prop
  unitaryTransformsAt :
    T.UnitaryTransformation -> T.Hamiltonian -> T.Hamiltonian -> T.System ->
      Regime -> Prop
  unitaryAt : T.UnitaryTransformation -> T.System -> Regime -> Prop
  generatorDefinedFromUnitaryFlowAt :
    T.Generator -> T.UnitaryTransformation -> T.FlowParameter -> T.System ->
      Regime -> Prop
  generatorAntiHermitianAt : T.Generator -> T.System -> Regime -> Prop
  doubleCommutatorFlowEquationCalculatedAt :
    T.FlowEquation -> T.Generator -> T.Hamiltonian -> T.FlowParameter ->
      T.System -> Regime -> Prop
  flowEquationGovernsHamiltonianAt :
    T.FlowEquation -> T.Hamiltonian -> T.UnitaryTransformation -> T.System ->
      Regime -> Prop
  potentialEvolvesWithHamiltonianAt :
    T.Potential -> T.Hamiltonian -> T.FlowParameter -> T.System -> Regime -> Prop

  farOffDiagonalMomentumSectorSelectedAt :
    T.MomentumSector -> T.Hamiltonian -> T.System -> Regime -> Prop
  momentumSpaceFlowEquationCalculatedAt :
    T.FlowEquation -> T.Potential -> T.PartialWaveChannel -> T.System ->
      Regime -> Prop
  farOffDiagonalTermDominatesAt :
    T.FlowEquation -> T.MomentumSector -> T.System -> Regime -> Prop
  exponentialSuppressionCalculatedAt :
    T.MomentumSector -> T.Hamiltonian -> T.Hamiltonian ->
      T.UnitaryTransformation -> T.System -> Regime -> Prop
  offDiagonalMomentumElementsSuppressedAt :
    T.MomentumSector -> T.Hamiltonian -> T.System -> Regime -> Prop
  bandDiagonalAt :
    T.Hamiltonian -> T.MomentumSector -> T.System -> Regime -> Prop

  observableContentSelectedAt :
    T.ObservableContent -> T.Hamiltonian -> T.System -> Regime -> Prop
  contentPreservationCalculatedAt :
    T.ObservableContent -> T.Hamiltonian -> T.Hamiltonian ->
      T.UnitaryTransformation -> T.System -> Regime -> Prop
  contentPreservedAt :
    T.ObservableContent -> T.Hamiltonian -> T.Hamiltonian -> T.System ->
      Regime -> Prop
  phaseShiftsNumericallyInvariantAt :
    T.Observable -> T.Potential -> T.FlowParameter -> T.System -> Regime -> Prop
  deuteronDataInvariantAt :
    T.Observable -> T.Potential -> T.FlowParameter -> T.System -> Regime -> Prop
  numericalErrorQualifiedAt : T.System -> Regime -> Prop
  twoBodyScopeQualifiedAt : T.System -> Regime -> Prop

  weinbergEigenvalueAnalysisPerformedAt :
    T.Potential -> T.PartialWaveChannel -> T.System -> Regime -> Prop
  repulsiveEigenvaluesReducedAt :
    T.Potential -> T.FlowParameter -> T.System -> Regime -> Prop
  shortRangeCorrelationsReducedAt :
    T.Potential -> T.System -> Regime -> Prop
  fixedBasisConvergenceImprovedAt :
    T.Basis -> T.Potential -> T.Observable -> T.System -> Regime -> Prop
  convergenceEvidenceIsNumericalAt : T.System -> Regime -> Prop

  twoBodyOnlyTritonEnergyRunsAt :
    T.Potential -> T.FlowParameter -> T.System -> Regime -> Prop
  omittedEvolvingThreeBodyContributionExplainsRunningAt :
    T.ManyBodyOperator -> T.Potential -> T.System -> Regime -> Prop
  consistentThreeBodyEvolutionAvailableInPrincipleAt :
    T.FlowEquation -> T.ManyBodyOperator -> T.System -> Regime -> Prop
  consistentThreeBodyEvolutionNotPerformedAt :
    T.ManyBodyOperator -> T.System -> Regime -> Prop
  nonHamiltonianOperatorEvolutionOpenAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace PaperFramework

variable {T : BognerFurnstahlPerryTypes}

/-! ## Source operator and Weinberg-Born formulas -/

/--
Author-TeX lines 158-199 and 253-258 retain actual selected finite
Hamiltonians, unitary similarity, generator, double commutator, and the
fourth-root relation between flow parameter and resolution.
-/
def SourceOperatorFlowFormulaAt
    (paper : PaperFramework T) : Prop :=
  paper.sourceOperatorReadout.SourceOperatorFormulaAt /\
    (paper.sourceOperatorReadout.flowParameter : Real) =
      paper.flowParameterValue paper.flowParameter

/--
Author-TeX lines 321-350 retain the actual inverse free resolvent, ordered
potential kernel, nonzero eigenvectors, negative repulsive eigenvalues,
fixed nonpositive source energy, and the exact Born-series threshold.
-/
def SourceWeinbergBornDiagnosticAt
    (paper : PaperFramework T) : Prop :=
  paper.initialWeinbergReadout.SourceWeinbergEigenmodeAt /\
    paper.evolvedWeinbergReadout.SourceWeinbergEigenmodeAt /\
      paper.initialWeinbergReadout.selectedEnergy =
          paper.evolvedWeinbergReadout.selectedEnergy /\
        paper.initialWeinbergReadout.selectedEigenvalue < 0 /\
          paper.evolvedWeinbergReadout.selectedEigenvalue < 0 /\
            |paper.evolvedWeinbergReadout.selectedEigenvalue| <
                |paper.initialWeinbergReadout.selectedEigenvalue| /\
              ¬paper.initialWeinbergReadout.BornSeriesConvergesAt /\
                paper.evolvedWeinbergReadout.BornSeriesConvergesAt

/-! ## Selected partial-wave momentum formulas -/

/-- The radial integrand in author-TeX equation (6), specialized to the
selected partial wave and selected external momenta. -/
def equationSixRadialKernelAt
    (paper : PaperFramework T) (q : Real) : Real :=
  q ^ 2 *
    (paper.selectedIncomingMomentumValue ^ 2 +
      paper.selectedOutgoingMomentumValue ^ 2 - 2 * q ^ 2) *
    paper.potentialMatrixElementValueAt
      paper.evolvedPotential paper.selectedChannel paper.flowParameter
        paper.selectedIncomingMomentumValue q *
      paper.potentialMatrixElementValueAt
        paper.evolvedPotential paper.selectedChannel paper.flowParameter
          q paper.selectedOutgoingMomentumValue

/--
Author TeX lines 229-249 / PDF p. 2, equation (6), specialized to the
selected partial wave and selected pair of relative momenta. The supplied
integrability hypothesis keeps the imported analytic obligation explicit,
while the restricted integral itself retains the paper's normalization,
q-squared weight, kinematic factor, and two potential factors.
-/
def EquationSixPartialWaveMomentumFormulaAt
    (paper : PaperFramework T) : Prop :=
  MeasureTheory.IntegrableOn paper.equationSixRadialKernelAt
      (Set.Ioi (0 : Real)) ∧
    paper.hbarSquaredOverNucleonMassValue = 1 ∧
      paper.potentialFlowDerivativeValueAt
          paper.evolvedPotential paper.selectedChannel paper.flowParameter
            paper.selectedIncomingMomentumValue
              paper.selectedOutgoingMomentumValue =
        -((paper.selectedIncomingMomentumValue ^ 2 -
            paper.selectedOutgoingMomentumValue ^ 2) ^ 2) *
          paper.potentialMatrixElementValueAt
            paper.evolvedPotential paper.selectedChannel paper.flowParameter
              paper.selectedIncomingMomentumValue
                paper.selectedOutgoingMomentumValue +
          (2 / Real.pi) *
            ∫ q in Set.Ioi (0 : Real), paper.equationSixRadialKernelAt q

/--
Author TeX lines 253-258 / PDF p. 2: once the first term of equation (6)
dominates far from the diagonal, the selected leading-term solution carries
the exponential factor exp(-s (k^2-k'^2)^2). This is retained beside the
separate dominance predicate below; it is not asserted as an exact solution
of the full nonlinear momentum equation.
-/
def EquationSixFarOffDiagonalExponentialFormulaAt
    (paper : PaperFramework T) : Prop :=
  paper.farOffDiagonalTermDominatesAt paper.doubleCommutatorEquation
      paper.farOffDiagonalMomentumSector paper.system .srgDecoupling ∧
    0 ≤ paper.flowParameterValue paper.flowParameter ∧
      paper.selectedIncomingMomentumValue ^ 2 ≠
        paper.selectedOutgoingMomentumValue ^ 2 ∧
        paper.potentialMatrixElementValueAt
            paper.evolvedPotential paper.selectedChannel paper.flowParameter
              paper.selectedIncomingMomentumValue
                paper.selectedOutgoingMomentumValue =
          paper.initialPotentialMatrixElementValueAt
              paper.initialPotential paper.selectedChannel
                paper.selectedIncomingMomentumValue
                  paper.selectedOutgoingMomentumValue *
            Real.exp
              (-(paper.flowParameterValue paper.flowParameter *
                (paper.selectedIncomingMomentumValue ^ 2 -
                  paper.selectedOutgoingMomentumValue ^ 2) ^ 2))

/--
The source-visible momentum package keeps both the full printed equation (6)
and the following dominance-qualified leading-term exponential. The
conjunction prevents a named suppression relation from standing in for either
formula while keeping the exact nonlinear equation distinct from its
far-off-diagonal approximation.
-/
def EquationSixMomentumSuppressionFormulaPackageAt
    (paper : PaperFramework T) : Prop :=
  paper.EquationSixPartialWaveMomentumFormulaAt ∧
    paper.EquationSixFarOffDiagonalExponentialFormulaAt

def NuclearProblemSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .nuclearProblem ∧
    paper.hamiltonianRepresentsSystemAt
      paper.initialHamiltonian paper.system .nuclearProblem ∧
    paper.potentialBelongsToHamiltonianAt paper.initialPotential
      paper.initialHamiltonian paper.system .nuclearProblem ∧
    paper.phaseEquivalentPotentialSelectedAt
      paper.initialPotential paper.system .nuclearProblem

def NuclearProblemAssessment (paper : PaperFramework T) : Prop :=
  paper.NuclearProblemSetup ->
    paper.strongShortRangeRepulsionAt
        paper.initialPotential paper.system .nuclearProblem ∧
      paper.strongTensorForceAt
          paper.initialPotential paper.system .nuclearProblem ∧
        paper.wavefunctionsStronglyCorrelatedAt
            paper.system .nuclearProblem ∧
          paper.fewAndManyBodyProblemNonperturbativeAt
            paper.system .nuclearProblem

def EstablishedNuclearProblem (paper : PaperFramework T) : Prop :=
  paper.NuclearProblemSetup ∧
    paper.NuclearProblemAssessment ∧
      paper.strongShortRangeRepulsionAt
          paper.initialPotential paper.system .nuclearProblem ∧
        paper.strongTensorForceAt
            paper.initialPotential paper.system .nuclearProblem ∧
          paper.wavefunctionsStronglyCorrelatedAt
              paper.system .nuclearProblem ∧
            paper.fewAndManyBodyProblemNonperturbativeAt
              paper.system .nuclearProblem

theorem short_range_and_tensor_forces_make_the_unevolved_problem_nonperturbative
    (paper : PaperFramework T)
    (setup : paper.NuclearProblemSetup)
    (assessment : paper.NuclearProblemAssessment) :
    paper.EstablishedNuclearProblem := by
  rcases assessment setup with ⟨repulsion, tensor, correlations, problem⟩
  exact ⟨setup, assessment, repulsion, tensor, correlations, problem⟩

def UnitaryFlowSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .srgDecoupling ∧
    paper.hamiltonianRepresentsSystemAt
        paper.initialHamiltonian paper.system .srgDecoupling ∧
      paper.hamiltonianRepresentsSystemAt
          paper.evolvedHamiltonian paper.system .srgDecoupling ∧
        paper.potentialBelongsToHamiltonianAt paper.evolvedPotential
            paper.evolvedHamiltonian paper.system .srgDecoupling ∧
          paper.continuousUnitaryFlowRouteAppliesAt
              paper.system .srgDecoupling ∧
            paper.unitaryFlowContinuousInParameterAt
              paper.unitaryFlow paper.flowParameter paper.system
                .srgDecoupling ∧
              paper.unitaryTransformsAt paper.unitaryFlow
                  paper.initialHamiltonian paper.evolvedHamiltonian
                  paper.system .srgDecoupling ∧
                paper.unitaryAt
                  paper.unitaryFlow paper.system .srgDecoupling

def UnitaryFlowCalculation (paper : PaperFramework T) : Prop :=
  paper.EstablishedNuclearProblem ->
    paper.UnitaryFlowSetup ->
      paper.generatorDefinedFromUnitaryFlowAt paper.antiHermitianGenerator
          paper.unitaryFlow paper.flowParameter paper.system .srgDecoupling ∧
        paper.generatorAntiHermitianAt
            paper.antiHermitianGenerator paper.system .srgDecoupling ∧
          paper.doubleCommutatorFlowEquationCalculatedAt
              paper.doubleCommutatorEquation paper.antiHermitianGenerator
              paper.evolvedHamiltonian paper.flowParameter paper.system
              .srgDecoupling ∧
            paper.flowEquationGovernsHamiltonianAt paper.doubleCommutatorEquation
                paper.evolvedHamiltonian paper.unitaryFlow paper.system
                .srgDecoupling ∧
              paper.potentialEvolvesWithHamiltonianAt paper.evolvedPotential
                paper.evolvedHamiltonian paper.flowParameter paper.system
                .srgDecoupling /\
                paper.SourceOperatorFlowFormulaAt

def EstablishedUnitaryFlow (paper : PaperFramework T) : Prop :=
  paper.EstablishedNuclearProblem ∧
    paper.UnitaryFlowSetup ∧
      paper.UnitaryFlowCalculation ∧
        paper.generatorDefinedFromUnitaryFlowAt paper.antiHermitianGenerator
            paper.unitaryFlow paper.flowParameter paper.system .srgDecoupling ∧
          paper.generatorAntiHermitianAt
              paper.antiHermitianGenerator paper.system .srgDecoupling ∧
            paper.doubleCommutatorFlowEquationCalculatedAt
                paper.doubleCommutatorEquation paper.antiHermitianGenerator
                paper.evolvedHamiltonian paper.flowParameter paper.system
                .srgDecoupling ∧
              paper.flowEquationGovernsHamiltonianAt
                  paper.doubleCommutatorEquation paper.evolvedHamiltonian
                  paper.unitaryFlow paper.system .srgDecoupling ∧
                paper.potentialEvolvesWithHamiltonianAt paper.evolvedPotential
                  paper.evolvedHamiltonian paper.flowParameter paper.system
                  .srgDecoupling /\
                  paper.SourceOperatorFlowFormulaAt

theorem antihermitian_generator_establishes_continuous_unitary_flow
    (paper : PaperFramework T)
    (problem : paper.EstablishedNuclearProblem)
    (setup : paper.UnitaryFlowSetup)
    (calculation : paper.UnitaryFlowCalculation) :
    paper.EstablishedUnitaryFlow := by
  rcases calculation problem setup with
    ⟨defined, antiHermitian, equation, governs, potential, sourceFormula⟩
  exact
    ⟨problem, setup, calculation, defined, antiHermitian, equation, governs,
      potential, sourceFormula⟩

/-- The established flow retains equations (1)-(5) as actual operator data. -/
theorem established_unitary_flow_retains_source_operator_equations
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow) :
    paper.SourceOperatorFlowFormulaAt :=
  flow.2.2.2.2.2.2.2.2

/-- The source resolution is the inverse fourth root, not an arbitrary label. -/
theorem established_unitary_flow_retains_fourth_root_resolution_scale
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow) :
    paper.sourceOperatorReadout.resolutionLambda ^ 4 *
        paper.sourceOperatorReadout.flowParameter = 1 := by
  obtain ⟨_, _, _, _, resolution⟩ :=
    (paper.established_unitary_flow_retains_source_operator_equations flow).1
  exact resolution.2.2.1

/--
The selected finite operators reproduce the independently source-grounded
generator, double-commutator components, and resolution in the shared model.
-/
theorem actual_operator_flow_matches_shared_nuclear_srg_readout :
    let source := FiniteNuclearSrgOperatorReadout.physicalSourceOperatorReadout
    let shared :=
      UnitarySimilarityDecouplingContext.Countermodels.physicalBognerContinuousNuclearSRGReadout
    ((source.antiHermitianGenerator 0 1 : Rat) : Real) = shared.generator12 /\
      ((source.antiHermitianGenerator 1 0 : Rat) : Real) = shared.generator21 /\
        ((source.hamiltonianDerivative 0 0 : Rat) : Real) =
            shared.hamiltonianDerivative11 /\
          ((source.hamiltonianDerivative 0 1 : Rat) : Real) =
              shared.hamiltonianDerivative12 /\
            ((source.resolutionLambda : Rat) : Real) = shared.resolutionLambda := by
  norm_num [FiniteNuclearSrgOperatorReadout.physicalSourceOperatorReadout,
    finiteNuclearOperator,
    UnitarySimilarityDecouplingContext.Countermodels.physicalBognerContinuousNuclearSRGReadout]

theorem established_unitary_flow_retains_parameter_continuity
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow) :
    paper.unitaryFlowContinuousInParameterAt
      paper.unitaryFlow paper.flowParameter paper.system .srgDecoupling := by
  rcases flow.2.1 with
    ⟨_valid, _initial, _evolved, _potential, _route, continuous,
      _transforms, _unitary⟩
  exact continuous

def MomentumSuppressionSetup (paper : PaperFramework T) : Prop :=
  paper.farOffDiagonalMomentumSectorSelectedAt
    paper.farOffDiagonalMomentumSector paper.initialHamiltonian
    paper.system .srgDecoupling

def MomentumSuppressionCalculation (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ->
    paper.MomentumSuppressionSetup ->
      paper.EquationSixPartialWaveMomentumFormulaAt ∧
        paper.momentumSpaceFlowEquationCalculatedAt
            paper.doubleCommutatorEquation paper.evolvedPotential
            paper.selectedChannel paper.system .srgDecoupling ∧
          paper.farOffDiagonalTermDominatesAt paper.doubleCommutatorEquation
              paper.farOffDiagonalMomentumSector paper.system .srgDecoupling ∧
            paper.EquationSixFarOffDiagonalExponentialFormulaAt ∧
              paper.exponentialSuppressionCalculatedAt
                  paper.farOffDiagonalMomentumSector paper.initialHamiltonian
                  paper.evolvedHamiltonian paper.unitaryFlow paper.system
                  .srgDecoupling ∧
                paper.offDiagonalMomentumElementsSuppressedAt
                    paper.farOffDiagonalMomentumSector paper.evolvedHamiltonian
                    paper.system .srgDecoupling ∧
                  paper.bandDiagonalAt paper.evolvedHamiltonian
                    paper.farOffDiagonalMomentumSector paper.system .srgDecoupling

def EstablishedMomentumSuppression (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ∧
    paper.MomentumSuppressionSetup ∧
      paper.MomentumSuppressionCalculation ∧
        paper.EquationSixPartialWaveMomentumFormulaAt ∧
          paper.momentumSpaceFlowEquationCalculatedAt
              paper.doubleCommutatorEquation paper.evolvedPotential
              paper.selectedChannel paper.system .srgDecoupling ∧
            paper.farOffDiagonalTermDominatesAt paper.doubleCommutatorEquation
                paper.farOffDiagonalMomentumSector paper.system .srgDecoupling ∧
              paper.EquationSixFarOffDiagonalExponentialFormulaAt ∧
                paper.exponentialSuppressionCalculatedAt
                    paper.farOffDiagonalMomentumSector paper.initialHamiltonian
                    paper.evolvedHamiltonian paper.unitaryFlow paper.system
                    .srgDecoupling ∧
                  paper.offDiagonalMomentumElementsSuppressedAt
                      paper.farOffDiagonalMomentumSector paper.evolvedHamiltonian
                      paper.system .srgDecoupling ∧
                    paper.bandDiagonalAt paper.evolvedHamiltonian
                      paper.farOffDiagonalMomentumSector paper.system .srgDecoupling

theorem momentum_flow_suppresses_far_off_diagonal_matrix_elements
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow)
    (setup : paper.MomentumSuppressionSetup)
    (calculation : paper.MomentumSuppressionCalculation) :
    paper.EstablishedMomentumSuppression := by
  rcases calculation flow setup with
    ⟨equationSix, equation, dominance, exponentialFormula, exponential,
      suppressed, band⟩
  exact
    ⟨flow, setup, calculation, equationSix, equation, dominance,
      exponentialFormula, exponential, suppressed, band⟩

/-- The established suppression route retains the source equation itself,
rather than only a predicate named after a momentum-space calculation. -/
theorem established_momentum_suppression_retains_equation_six_formula
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression) :
    paper.EquationSixPartialWaveMomentumFormulaAt :=
  suppression.2.2.2.1

/-- The established suppression route separately retains the qualified
leading-term exponential solution used far from the diagonal. -/
theorem
    established_momentum_suppression_retains_far_off_diagonal_exponential_formula
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression) :
    paper.EquationSixFarOffDiagonalExponentialFormulaAt :=
  suppression.2.2.2.2.2.2.1

/-- The checked suppression result exposes the complete source formula
package, not merely a relation named after momentum suppression. -/
theorem established_momentum_suppression_retains_equation_six_formula_package
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression) :
    paper.EquationSixMomentumSuppressionFormulaPackageAt :=
  ⟨paper.established_momentum_suppression_retains_equation_six_formula
      suppression,
    paper.established_momentum_suppression_retains_far_off_diagonal_exponential_formula
      suppression⟩

/-- Two-body unitarity uses the flow, not the separate suppression result. -/
def ObservablePreservationSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .observablePreservation ∧
    paper.observableContentSelectedAt paper.selectedTwoBodyObservables
      paper.initialHamiltonian paper.system .srgDecoupling ∧
      paper.twoBodyScopeQualifiedAt paper.system .srgDecoupling

def ObservablePreservationCalculation (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ->
    paper.ObservablePreservationSetup ->
      paper.contentPreservationCalculatedAt paper.selectedTwoBodyObservables
          paper.initialHamiltonian paper.evolvedHamiltonian paper.unitaryFlow
          paper.system .srgDecoupling ∧
        paper.contentPreservedAt paper.selectedTwoBodyObservables
            paper.initialHamiltonian paper.evolvedHamiltonian paper.system
            .srgDecoupling ∧
          paper.phaseShiftsNumericallyInvariantAt paper.phaseShiftObservable
              paper.evolvedPotential paper.flowParameter paper.system
              .observablePreservation ∧
            paper.deuteronDataInvariantAt paper.deuteronObservable
                paper.evolvedPotential paper.flowParameter paper.system
                .observablePreservation ∧
              paper.numericalErrorQualifiedAt
                paper.system .observablePreservation

/--
The source relation retains the nuclear diagnosis, flow, momentum-suppression,
and selected two-body-preservation routes without any completed shared result.
-/
def BognerFurnstahlPerryUnitaryDecouplingDerivationObtains
    (paper : PaperFramework T) :
    BognerFurnstahlPerryUnitaryDecouplingDerivation -> Prop
  | .continuousSrgMomentumSuppressionAndTwoBodyPreservation =>
      paper.NuclearProblemSetup ∧
        paper.NuclearProblemAssessment ∧
          paper.UnitaryFlowSetup ∧
            paper.UnitaryFlowCalculation ∧
              paper.MomentumSuppressionSetup ∧
                paper.MomentumSuppressionCalculation ∧
                  paper.ObservablePreservationSetup ∧
                    paper.ObservablePreservationCalculation

def EstablishedObservablePreservation (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ∧
    paper.ObservablePreservationSetup ∧
      paper.ObservablePreservationCalculation ∧
        paper.contentPreservationCalculatedAt paper.selectedTwoBodyObservables
            paper.initialHamiltonian paper.evolvedHamiltonian paper.unitaryFlow
            paper.system .srgDecoupling ∧
          paper.contentPreservedAt paper.selectedTwoBodyObservables
              paper.initialHamiltonian paper.evolvedHamiltonian paper.system
              .srgDecoupling ∧
            paper.phaseShiftsNumericallyInvariantAt paper.phaseShiftObservable
                paper.evolvedPotential paper.flowParameter paper.system
                .observablePreservation ∧
              paper.deuteronDataInvariantAt paper.deuteronObservable
                  paper.evolvedPotential paper.flowParameter paper.system
                  .observablePreservation ∧
                paper.numericalErrorQualifiedAt
                  paper.system .observablePreservation

theorem unitarity_preserves_two_body_observables_with_numerical_confirmation
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow)
    (setup : paper.ObservablePreservationSetup)
    (calculation : paper.ObservablePreservationCalculation) :
    paper.EstablishedObservablePreservation := by
  rcases calculation flow setup with
    ⟨preservation, preserved, phases, deuteron, numerical⟩
  exact
    ⟨flow, setup, calculation, preservation, preserved, phases, deuteron,
      numerical⟩

/-- The selected numerical diagnostics are a separate post-flow branch. -/
def ConvergenceEvidenceSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .convergenceEvidence

def ConvergenceEvidenceCalculation (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ->
    paper.ConvergenceEvidenceSetup ->
      paper.weinbergEigenvalueAnalysisPerformedAt paper.evolvedPotential
          paper.selectedChannel paper.system .convergenceEvidence ∧
        paper.repulsiveEigenvaluesReducedAt paper.evolvedPotential
            paper.flowParameter paper.system .convergenceEvidence ∧
          paper.shortRangeCorrelationsReducedAt
              paper.evolvedPotential paper.system .convergenceEvidence ∧
            paper.fixedBasisConvergenceImprovedAt paper.finiteOscillatorBasis
                paper.evolvedPotential paper.deuteronObservable paper.system
                .convergenceEvidence ∧
              paper.convergenceEvidenceIsNumericalAt
                paper.system .convergenceEvidence /\
                paper.SourceWeinbergBornDiagnosticAt

def EstablishedConvergenceEvidence (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ∧
    paper.ConvergenceEvidenceSetup ∧
      paper.ConvergenceEvidenceCalculation ∧
        paper.weinbergEigenvalueAnalysisPerformedAt paper.evolvedPotential
            paper.selectedChannel paper.system .convergenceEvidence ∧
          paper.repulsiveEigenvaluesReducedAt paper.evolvedPotential
              paper.flowParameter paper.system .convergenceEvidence ∧
            paper.shortRangeCorrelationsReducedAt
                paper.evolvedPotential paper.system .convergenceEvidence ∧
              paper.fixedBasisConvergenceImprovedAt paper.finiteOscillatorBasis
                  paper.evolvedPotential paper.deuteronObservable paper.system
                  .convergenceEvidence ∧
                paper.convergenceEvidenceIsNumericalAt
                  paper.system .convergenceEvidence /\
                  paper.SourceWeinbergBornDiagnosticAt

theorem eigenvalue_and_finite_basis_tests_support_improved_convergence
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow)
    (setup : paper.ConvergenceEvidenceSetup)
    (calculation : paper.ConvergenceEvidenceCalculation) :
    paper.EstablishedConvergenceEvidence := by
  rcases calculation flow setup with
    ⟨analysis, eigenvalues, correlations, convergence, numerical,
      sourceDiagnostic⟩
  exact
    ⟨flow, setup, calculation, analysis, eigenvalues,
      correlations, convergence, numerical, sourceDiagnostic⟩

/-- The evidence route checks the actual eigenproblem and Born convergence. -/
theorem established_convergence_retains_actual_weinberg_born_diagnostic
    (paper : PaperFramework T)
    (convergence : paper.EstablishedConvergenceEvidence) :
    paper.SourceWeinbergBornDiagnosticAt :=
  convergence.2.2.2.2.2.2.2.2

/-- The initial and evolved source channels lie on opposite strict thresholds. -/
theorem established_convergence_distinguishes_divergent_and_convergent_born_series
    (paper : PaperFramework T)
    (convergence : paper.EstablishedConvergenceEvidence) :
    ¬paper.initialWeinbergReadout.BornSeriesConvergesAt /\
      paper.evolvedWeinbergReadout.BornSeriesConvergesAt :=
  (paper.established_convergence_retains_actual_weinberg_born_diagnostic
    convergence).2.2.2.2.2.2

/-- Both actual Weinberg eigenvalues agree with the shared numerical readout. -/
theorem actual_born_eigenmodes_match_shared_repulsive_weinberg_evidence :
    let initial := FiniteWeinbergBornReadout.repulsiveSourceEigenmode 2
    let evolved := FiniteWeinbergBornReadout.repulsiveSourceEigenmode (1 / 2)
    let shared :=
      UnitarySimilarityDecouplingContext.Countermodels.physicalBognerContinuousNuclearSRGReadout
    ((|initial.selectedEigenvalue| : Rat) : Real) =
        shared.initialRepulsiveWeinbergMagnitude /\
      ((|evolved.selectedEigenvalue| : Rat) : Real) =
        shared.evolvedRepulsiveWeinbergMagnitude := by
  norm_num [FiniteWeinbergBornReadout.repulsiveSourceEigenmode,
    UnitarySimilarityDecouplingContext.Countermodels.physicalBognerContinuousNuclearSRGReadout]

/-- The omitted-three-body diagnosis uses the evolved flow, not convergence. -/
def ThreeBodyScopeSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .threeBodyScope

def ThreeBodyScopeAssessment (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ->
    paper.ThreeBodyScopeSetup ->
      paper.twoBodyOnlyTritonEnergyRunsAt paper.evolvedPotential
          paper.flowParameter paper.system .threeBodyScope ∧
        paper.omittedEvolvingThreeBodyContributionExplainsRunningAt
            paper.inducedThreeBodyOperator paper.evolvedPotential paper.system
            .threeBodyScope ∧
          paper.consistentThreeBodyEvolutionAvailableInPrincipleAt
              paper.doubleCommutatorEquation paper.inducedThreeBodyOperator
              paper.system .threeBodyScope ∧
            paper.consistentThreeBodyEvolutionNotPerformedAt
                paper.inducedThreeBodyOperator paper.system .threeBodyScope ∧
              paper.nonHamiltonianOperatorEvolutionOpenAt
                paper.system .threeBodyScope

def EstablishedThreeBodyScope (paper : PaperFramework T) : Prop :=
  paper.EstablishedUnitaryFlow ∧
    paper.ThreeBodyScopeSetup ∧
      paper.ThreeBodyScopeAssessment ∧
        paper.twoBodyOnlyTritonEnergyRunsAt paper.evolvedPotential
            paper.flowParameter paper.system .threeBodyScope ∧
          paper.omittedEvolvingThreeBodyContributionExplainsRunningAt
              paper.inducedThreeBodyOperator paper.evolvedPotential paper.system
              .threeBodyScope ∧
            paper.consistentThreeBodyEvolutionAvailableInPrincipleAt
                paper.doubleCommutatorEquation paper.inducedThreeBodyOperator
                paper.system .threeBodyScope ∧
              paper.consistentThreeBodyEvolutionNotPerformedAt
                  paper.inducedThreeBodyOperator paper.system .threeBodyScope ∧
                paper.nonHamiltonianOperatorEvolutionOpenAt
                  paper.system .threeBodyScope

theorem triton_running_exposes_the_omitted_three_body_contribution
    (paper : PaperFramework T)
    (flow : paper.EstablishedUnitaryFlow)
    (setup : paper.ThreeBodyScopeSetup)
    (assessment : paper.ThreeBodyScopeAssessment) :
    paper.EstablishedThreeBodyScope := by
  rcases assessment flow setup with
    ⟨running, omitted, available, notPerformed, openOperators⟩
  exact
    ⟨flow, setup, assessment, running, omitted,
      available, notPerformed, openOperators⟩

def CompleteResult (paper : PaperFramework T) : Prop :=
  paper.EstablishedNuclearProblem ∧
    paper.EstablishedUnitaryFlow ∧
      paper.EstablishedMomentumSuppression ∧
        paper.EstablishedObservablePreservation ∧
          paper.EstablishedConvergenceEvidence ∧
            paper.EstablishedThreeBodyScope

theorem complete_bogner_furnstahl_perry_2007_logic
    (paper : PaperFramework T)
    (problem : paper.EstablishedNuclearProblem)
    (flow : paper.EstablishedUnitaryFlow)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation)
    (convergence : paper.EstablishedConvergenceEvidence)
    (scope : paper.EstablishedThreeBodyScope) :
    paper.CompleteResult :=
  ⟨problem, flow, suppression, observables, convergence, scope⟩

namespace DependencyCountermodels

structure ReducedSRGDependencyReadout where
  flowParameterValue : Real
  unitaryDefectValue : Real
  leftLimitingFlowValue : Real
  selectedFlowValue : Real
  rightLimitingFlowValue : Real
  incomingMomentumValue : Real
  outgoingMomentumValue : Real
  initialMatrixElementValue : Real
  evolvedMatrixElementValue : Real
  flowDerivativeValue : Real
  radialIntegralContributionValue : Real
  initialTwoBodyObservableValue : Real
  evolvedTwoBodyObservableValue : Real
  numericalErrorValue : Real
  numericalToleranceValue : Real
  initialWeinbergMagnitudeValue : Real
  evolvedWeinbergMagnitudeValue : Real
  basisSizeValue : Nat
  unevolvedBasisErrorValue : Real
  evolvedBasisErrorValue : Real
  firstLambdaValue : Real
  secondLambdaValue : Real
  firstTritonEnergyValue : Real
  secondTritonEnergyValue : Real
  omittedThreeBodyContributionDifferenceValue : Real

def namedMomentumSuppressionRelationsDeclared
    (readout : ReducedSRGDependencyReadout) : Prop :=
  0 < readout.flowParameterValue ∧
    0 ≤ readout.incomingMomentumValue ∧
      0 ≤ readout.outgoingMomentumValue ∧
        readout.incomingMomentumValue ^ 2 ≠
          readout.outgoingMomentumValue ^ 2

def equationSixSourceFormulasRetained
    (readout : ReducedSRGDependencyReadout) : Prop :=
  readout.flowDerivativeValue =
      -((readout.incomingMomentumValue ^ 2 -
          readout.outgoingMomentumValue ^ 2) ^ 2) *
        readout.evolvedMatrixElementValue +
          readout.radialIntegralContributionValue ∧
    readout.evolvedMatrixElementValue =
      readout.initialMatrixElementValue *
        Real.exp
          (-(readout.flowParameterValue *
            (readout.incomingMomentumValue ^ 2 -
              readout.outgoingMomentumValue ^ 2) ^ 2))

def unitaryFlowWithSelectedParameterDeclared
    (readout : ReducedSRGDependencyReadout) : Prop :=
  0 < readout.flowParameterValue ∧
    readout.unitaryDefectValue = 0

def continuousParameterDependenceDeclared
    (readout : ReducedSRGDependencyReadout) : Prop :=
  readout.leftLimitingFlowValue = readout.selectedFlowValue ∧
    readout.selectedFlowValue = readout.rightLimitingFlowValue

def twoBodyContentPreservedUnder
    (readout : ReducedSRGDependencyReadout) : Prop :=
  unitaryFlowWithSelectedParameterDeclared readout ∧
    readout.initialTwoBodyObservableValue =
      readout.evolvedTwoBodyObservableValue ∧
      0 ≤ readout.numericalErrorValue ∧
        readout.numericalErrorValue ≤ readout.numericalToleranceValue

def farOffDiagonalSuppressedUnder
    (readout : ReducedSRGDependencyReadout) : Prop :=
  namedMomentumSuppressionRelationsDeclared readout ∧
    |readout.evolvedMatrixElementValue| <
      |readout.initialMatrixElementValue|

def fixedBasisConvergenceEstablished
    (readout : ReducedSRGDependencyReadout) : Prop :=
  0 < readout.basisSizeValue ∧
    0 ≤ readout.evolvedBasisErrorValue ∧
      readout.evolvedBasisErrorValue < readout.unevolvedBasisErrorValue ∧
        0 ≤ readout.evolvedWeinbergMagnitudeValue ∧
          readout.evolvedWeinbergMagnitudeValue <
            readout.initialWeinbergMagnitudeValue ∧
            readout.evolvedWeinbergMagnitudeValue < 1

def twoBodyOnlyTritonEnergyRunsUnder
    (readout : ReducedSRGDependencyReadout) : Prop :=
  0 < readout.firstLambdaValue ∧
    0 < readout.secondLambdaValue ∧
      readout.firstLambdaValue ≠ readout.secondLambdaValue ∧
        readout.firstTritonEnergyValue ≠ readout.secondTritonEnergyValue ∧
          readout.omittedThreeBodyContributionDifferenceValue =
            readout.firstTritonEnergyValue - readout.secondTritonEnergyValue

noncomputable def dependencyBoundaryReadout : ReducedSRGDependencyReadout where
  flowParameterValue := 1
  unitaryDefectValue := 0
  leftLimitingFlowValue := 0
  selectedFlowValue := 1
  rightLimitingFlowValue := 1
  incomingMomentumValue := 0
  outgoingMomentumValue := 1
  initialMatrixElementValue := 1
  evolvedMatrixElementValue := 1
  flowDerivativeValue := 0
  radialIntegralContributionValue := 0
  initialTwoBodyObservableValue := 1
  evolvedTwoBodyObservableValue := 1
  numericalErrorValue := 0
  numericalToleranceValue := 1
  initialWeinbergMagnitudeValue := 2
  evolvedWeinbergMagnitudeValue := 1 / 2
  basisSizeValue := 4
  unevolvedBasisErrorValue := 2
  evolvedBasisErrorValue := 1
  firstLambdaValue := 2
  secondLambdaValue := 1
  firstTritonEnergyValue := -7
  secondTritonEnergyValue := -8
  omittedThreeBodyContributionDifferenceValue := 1

noncomputable def tritonRunningWithoutConvergence :
    ReducedSRGDependencyReadout :=
  { dependencyBoundaryReadout with
    evolvedWeinbergMagnitudeValue := 2
    evolvedBasisErrorValue := 2 }

/-- A calculation label can coexist with no retained equation-(6) or
leading-term exponential value formula. -/
theorem
    named_momentum_suppression_does_not_supply_equation_six_formulas :
    namedMomentumSuppressionRelationsDeclared dependencyBoundaryReadout ∧
      ¬equationSixSourceFormulasRetained dependencyBoundaryReadout := by
  constructor
  · norm_num [namedMomentumSuppressionRelationsDeclared,
      dependencyBoundaryReadout]
  · intro formulas
    have derivative := formulas.1
    norm_num [equationSixSourceFormulasRetained,
      dependencyBoundaryReadout] at derivative

theorem
    unitary_flow_with_selected_parameter_does_not_supply_parameter_continuity :
    unitaryFlowWithSelectedParameterDeclared dependencyBoundaryReadout ∧
      ¬continuousParameterDependenceDeclared dependencyBoundaryReadout := by
  norm_num [unitaryFlowWithSelectedParameterDeclared,
    continuousParameterDependenceDeclared, dependencyBoundaryReadout]

/--
Unitary preservation of selected two-body content does not logically require
the separate far-off-diagonal suppression calculation.
-/
theorem
    unitary_two_body_preservation_does_not_require_momentum_suppression :
    twoBodyContentPreservedUnder dependencyBoundaryReadout ∧
      ¬farOffDiagonalSuppressedUnder dependencyBoundaryReadout := by
  norm_num [twoBodyContentPreservedUnder,
    unitaryFlowWithSelectedParameterDeclared,
    farOffDiagonalSuppressedUnder,
    namedMomentumSuppressionRelationsDeclared, dependencyBoundaryReadout]

/--
Selected numerical convergence evidence is a separate test of the evolved
potential and does not require the momentum-suppression conclusion.
-/
theorem
    convergence_evidence_does_not_require_momentum_suppression :
    fixedBasisConvergenceEstablished dependencyBoundaryReadout ∧
      ¬farOffDiagonalSuppressedUnder dependencyBoundaryReadout := by
  norm_num [fixedBasisConvergenceEstablished,
    farOffDiagonalSuppressedUnder,
    namedMomentumSuppressionRelationsDeclared, dependencyBoundaryReadout]

/--
Flow-dependent two-body-only triton energy can expose omitted three-body
physics without any selected fixed-basis convergence result.
-/
theorem
    omitted_three_body_scope_does_not_require_convergence_evidence :
    twoBodyOnlyTritonEnergyRunsUnder tritonRunningWithoutConvergence ∧
      ¬fixedBasisConvergenceEstablished
        tritonRunningWithoutConvergence := by
  norm_num [twoBodyOnlyTritonEnergyRunsUnder,
    fixedBasisConvergenceEstablished, tritonRunningWithoutConvergence,
    dependencyBoundaryReadout]
  rfl

end DependencyCountermodels

/-! ## Shared unitary-similarity decoupling adapter -/

def selectedUnitarySimilarityContext (paper : PaperFramework T) :
    UnitarySimilarityDecouplingContext
      T.System T.Hamiltonian T.UnitaryTransformation T.MomentumSector
        T.ObservableContent Regime where
  selectedSystem := paper.system
  selectedInitialHamiltonian := paper.initialHamiltonian
  selectedTransformedHamiltonian := paper.evolvedHamiltonian
  selectedTransformation := paper.unitaryFlow
  selectedOffDiagonalSector := paper.farOffDiagonalMomentumSector
  selectedInvariantContent := paper.selectedTwoBodyObservables
  selectedRegime := .srgDecoupling
  validity := paper.validity
  describesAt := paper.hamiltonianRepresentsSystemAt
  transformationConstructionAppliesAt := fun transformation system regime =>
    transformation = paper.unitaryFlow ∧
      paper.continuousUnitaryFlowRouteAppliesAt system regime ∧
        paper.unitaryFlowContinuousInParameterAt
          transformation paper.flowParameter system regime
  transformsAt := paper.unitaryTransformsAt
  unitaryAt := paper.unitaryAt
  offDiagonalSectorSelectedAt :=
    paper.farOffDiagonalMomentumSectorSelectedAt
  suppressionCalculatedAt := paper.exponentialSuppressionCalculatedAt
  offDiagonalSuppressedAt := paper.offDiagonalMomentumElementsSuppressedAt
  bandDiagonalAt := paper.bandDiagonalAt
  invariantContentSelectedAt := paper.observableContentSelectedAt
  contentPreservationCalculatedAt := paper.contentPreservationCalculatedAt
  contentPreservedAt := paper.contentPreservedAt
  scopeQualifiedAt := fun transformation system regime =>
    transformation = paper.unitaryFlow ∧
      paper.twoBodyScopeQualifiedAt system regime

def selectedUnitarySimilarityModel (paper : PaperFramework T) :
    UnitarySimilarityDecouplingModel
      T.System T.Hamiltonian T.UnitaryTransformation T.MomentumSector
        T.ObservableContent Regime :=
  paper.selectedUnitarySimilarityContext.modelAt

theorem unitary_similarity_model_retains_bogner_furnstahl_perry_semantics
    (paper : PaperFramework T) :
    paper.selectedUnitarySimilarityContext
      |>.SelectedUnitarySimilaritySemanticsAt
        paper.selectedUnitarySimilarityModel :=
  rfl

/--
The continuous unitary-flow setup, selected momentum sector, and selected
two-body observable scope realize the exact qualified shared setup before any
suppression, band, or preservation output is assumed.
-/
theorem paper_setups_realize_shared_qualified_transformation_setup
    (paper : PaperFramework T)
    (flowSetup : paper.UnitaryFlowSetup)
    (momentumSetup : paper.MomentumSuppressionSetup)
    (observableSetup : paper.ObservablePreservationSetup) :
    paper.selectedUnitarySimilarityContext
      |>.SelectedQualifiedTransformationSetupAt
        paper.selectedUnitarySimilarityModel := by
  rcases flowSetup with
    ⟨valid, initialDescription, transformedDescription, _potential,
      routeMode, continuous, transforms, unitary⟩
  rcases observableSetup with ⟨_observableValid, content, scope⟩
  exact
    ⟨⟨paper
          |>.unitary_similarity_model_retains_bogner_furnstahl_perry_semantics,
        valid, initialDescription, transformedDescription,
        ⟨rfl, routeMode, continuous⟩, transforms, unitary,
        momentumSetup, content⟩,
      ⟨rfl, scope⟩⟩

def selectedUnitarySimilarityInterpretation (paper : PaperFramework T) :
    UnitarySimilarityDecouplingInterpretation
      Theory World T.System T.Hamiltonian T.UnitaryTransformation
        T.MomentumSector T.ObservableContent Regime where
  theoryUsesUnitarySimilarityModel := fun theory model =>
    paper.theoryUsesSystem theory model.system
  unitarySimilarityModelRepresentsWorld := fun model world =>
    paper.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    paper.theoryUsesSystem theory model.system ∧
      paper.selectedUnitarySimilarityContext.SharedClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    paper.systemRepresentsWorld model.system world ∧
      paper.selectedUnitarySimilarityContext.SharedClaimHoldsAt model claim

/-- The raw nuclear SRG inputs realize the shared selected-sector route. -/
theorem
    bogner_furnstahl_perry_source_inputs_make_shared_unitary_similarity_route_applicable
    (paper : PaperFramework T)
    (problemSetup : paper.NuclearProblemSetup)
    (problemAssessment : paper.NuclearProblemAssessment)
    (flowSetup : paper.UnitaryFlowSetup)
    (flowCalculation : paper.UnitaryFlowCalculation)
    (momentumSetup : paper.MomentumSuppressionSetup)
    (momentumCalculation : paper.MomentumSuppressionCalculation)
    (observableSetup : paper.ObservablePreservationSetup)
    (observableCalculation : paper.ObservablePreservationCalculation) :
    paper.selectedUnitarySimilarityContext
      |>.UnitarySimilarityDecouplingRouteApplicableAt
        paper.selectedUnitarySimilarityModel := by
  have problem : paper.EstablishedNuclearProblem :=
    paper.short_range_and_tensor_forces_make_the_unevolved_problem_nonperturbative
      problemSetup problemAssessment
  have flow : paper.EstablishedUnitaryFlow :=
    paper.antihermitian_generator_establishes_continuous_unitary_flow
      problem flowSetup flowCalculation
  rcases momentumCalculation flow momentumSetup with
    ⟨_equationSix, _momentumEquation, _dominance, _exponentialFormula,
      exponential, suppressed, band⟩
  rcases observableCalculation flow observableSetup with
    ⟨preservationCalculated, preserved, _phases, _deuteron, _numerical⟩
  have qualifiedSetup :=
    paper.paper_setups_realize_shared_qualified_transformation_setup
      flowSetup momentumSetup observableSetup
  apply
    paper.selectedUnitarySimilarityContext
      |>.setup_and_calculations_make_unitary_similarity_route_applicable
  · exact qualifiedSetup.1
  · intro _
    exact ⟨exponential, suppressed⟩
  · intro _
    exact band
  · intro _
    exact ⟨preservationCalculated, preserved⟩
  · exact qualifiedSetup.2

/--
The continuous nuclear SRG source route structurally explains selected
momentum-band decoupling with selected two-body observables preserved.
-/
theorem
    bogner_furnstahl_perry_source_inputs_realize_structural_unitary_band_decoupling_explanation
    (paper : PaperFramework T)
    (problemSetup : paper.NuclearProblemSetup)
    (problemAssessment : paper.NuclearProblemAssessment)
    (flowSetup : paper.UnitaryFlowSetup)
    (flowCalculation : paper.UnitaryFlowCalculation)
    (momentumSetup : paper.MomentumSuppressionSetup)
    (momentumCalculation : paper.MomentumSuppressionCalculation)
    (observableSetup : paper.ObservablePreservationSetup)
    (observableCalculation : paper.ObservablePreservationCalculation) :
    paper.selectedUnitarySimilarityContext
      |>.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
        paper.selectedUnitarySimilarityModel
        .continuousSrgMomentumSuppressionAndTwoBodyPreservation
        paper.BognerFurnstahlPerryUnitaryDecouplingDerivationObtains := by
  have route :=
    paper
      |>.bogner_furnstahl_perry_source_inputs_make_shared_unitary_similarity_route_applicable
        problemSetup problemAssessment flowSetup flowCalculation
          momentumSetup momentumCalculation observableSetup
            observableCalculation
  exact
    paper.selectedUnitarySimilarityContext
      |>.source_derivation_and_applicable_route_realize_structural_unitary_band_decoupling_explanation
        paper.selectedUnitarySimilarityModel
        BognerFurnstahlPerryUnitaryDecouplingDerivation.continuousSrgMomentumSuppressionAndTwoBodyPreservation
        paper.BognerFurnstahlPerryUnitaryDecouplingDerivationObtains
        ⟨problemSetup, problemAssessment, flowSetup, flowCalculation,
          momentumSetup, momentumCalculation, observableSetup,
            observableCalculation⟩ route

theorem bogner_furnstahl_perry_routes_make_shared_unitary_similarity_route_applicable
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation) :
    paper.selectedUnitarySimilarityContext
      |>.UnitarySimilarityDecouplingRouteApplicableAt
        paper.selectedUnitarySimilarityModel := by
  have qualifiedSetup :=
    paper.paper_setups_realize_shared_qualified_transformation_setup
      suppression.1.2.1 suppression.2.1 observables.2.1
  rcases observables with
    ⟨_observableFlow, _observableSetup, _observableCalculation, preservationCalculated,
      preserved, phases, deuteron, numerical⟩
  rcases suppression with
    ⟨_flow, _sectorSelected, _suppressionCalculation, _equationSix,
      _momentumEquation, _dominance, _exponentialFormula, exponential,
      suppressed, band⟩
  apply
    paper.selectedUnitarySimilarityContext
      |>.setup_and_calculations_make_unitary_similarity_route_applicable
  · exact qualifiedSetup.1
  · intro _
    exact ⟨exponential, suppressed⟩
  · intro _
    exact band
  · intro _
    exact ⟨preservationCalculated, preserved⟩
  · exact qualifiedSetup.2

/--
The continuous similarity flow structurally explains band decoupling with
preserved selected two-body observables. The direct route does not extend
that preservation to omitted induced three-body operators or turn numerical
convergence evidence into part of the shared explanation.
-/
theorem bogner_furnstahl_perry_routes_realize_structural_unitary_band_decoupling_explanation
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation) :
    paper.selectedUnitarySimilarityContext
      |>.RouteStructuralUnitaryBandDecouplingExplanationAt
        paper.selectedUnitarySimilarityModel :=
  paper.selectedUnitarySimilarityContext
    |>.applicable_route_realizes_structural_unitary_band_decoupling_explanation
      (paper
        |>.bogner_furnstahl_perry_routes_make_shared_unitary_similarity_route_applicable
          suppression observables)

theorem bogner_furnstahl_perry_routes_establish_shared_unitary_decoupling
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation) :
    paper.selectedUnitarySimilarityContext
      |>.EstablishedUnitarySimilarityDecouplingAt
        paper.selectedUnitarySimilarityModel :=
  paper.selectedUnitarySimilarityContext
    |>.applicable_route_establishes_unitary_similarity_decoupling
      (paper
        |>.bogner_furnstahl_perry_routes_make_shared_unitary_similarity_route_applicable
          suppression observables)

/--
The continuous unitary flow realizes physical equivalence for the selected
two-body observables in the paper's stated scope. No preservation claim for
omitted induced many-body content is inferred.
-/
theorem
    bogner_furnstahl_perry_unitary_decoupling_realizes_selected_content_equivalence
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation) :
    paper.selectedUnitarySimilarityModel
      |>.DirectSelectedContentPhysicalEquivalenceAt :=
  paper.selectedUnitarySimilarityContext
    |>.established_unitary_decoupling_realizes_selected_content_equivalence
      (paper
        |>.bogner_furnstahl_perry_routes_establish_shared_unitary_decoupling
          suppression observables)

/--
Author TeX lines 158-295 and PDF pp. 1-2 realize the direct shared stopping
point through the selected continuous unitary flow, far-off-diagonal momentum
suppression, band interpretation, preserved two-body observables, and stated
scope.
-/
theorem
    bogner_furnstahl_perry_routes_exhibit_nonvacuous_shared_unitary_similarity_decoupling
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation) :
    paper.selectedUnitarySimilarityModel
      |>.NonvacuousUnitarySimilarityDecouplingAt :=
  paper.selectedUnitarySimilarityContext
    |>.established_unitary_similarity_decoupling_exhibits_nonvacuous_unitary_similarity_decoupling
      (paper
        |>.bogner_furnstahl_perry_routes_establish_shared_unitary_decoupling
          suppression observables)

theorem unitary_similarity_model_inputs_establish_theory_model_grounding
    (paper : PaperFramework T)
    (flowSetup : paper.UnitaryFlowSetup)
    (momentumSetup : paper.MomentumSuppressionSetup)
    (observableSetup : paper.ObservablePreservationSetup)
    (theoryUse :
      paper.theoryUsesSystem .chiralNuclearHamiltonianTheory paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedTwoNucleonSystem) :
    paper.selectedUnitarySimilarityContext.TheoryModelGroundingAt
      paper.selectedUnitarySimilarityInterpretation
      .chiralNuclearHamiltonianTheory .selectedTwoNucleonSystem
      paper.selectedUnitarySimilarityModel := by
  apply
    paper.selectedUnitarySimilarityContext
      |>.theory_model_inputs_establish_grounding
        paper.selectedUnitarySimilarityInterpretation
        (paper.paper_setups_realize_shared_qualified_transformation_setup
          flowSetup momentumSetup observableSetup)
        theoryUse worldRepresentation
  · intro claim shared
    exact ⟨theoryUse, shared⟩
  · intro claim shared
    exact ⟨worldRepresentation, shared⟩

theorem bogner_furnstahl_perry_routes_establish_grounded_shared_decoupling
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation)
    (theoryUse :
      paper.theoryUsesSystem .chiralNuclearHamiltonianTheory paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedTwoNucleonSystem) :
    paper.selectedUnitarySimilarityContext
      |>.TheoryModelGroundedUnitarySimilarityDecouplingAt
        paper.selectedUnitarySimilarityInterpretation
        .chiralNuclearHamiltonianTheory .selectedTwoNucleonSystem
        paper.selectedUnitarySimilarityModel :=
  paper.selectedUnitarySimilarityContext
    |>.established_result_and_grounding_establish_grounded_result
      paper.selectedUnitarySimilarityInterpretation
      (paper
        |>.bogner_furnstahl_perry_routes_establish_shared_unitary_decoupling
          suppression observables)
      (paper.unitary_similarity_model_inputs_establish_theory_model_grounding
        suppression.1.2.1 suppression.2.1 observables.2.1
        theoryUse worldRepresentation)

theorem grounded_bogner_furnstahl_perry_decoupling_transfers_every_shared_claim
    (paper : PaperFramework T)
    (suppression : paper.EstablishedMomentumSuppression)
    (observables : paper.EstablishedObservablePreservation)
    (theoryUse :
      paper.theoryUsesSystem .chiralNuclearHamiltonianTheory paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedTwoNucleonSystem) :
    ∀ claim,
      (paper.selectedUnitarySimilarityContext.toTheoryModelContext
          paper.selectedUnitarySimilarityInterpretation).theoryEntails
          (UnitarySimilarityDecouplingContext.unitarySimilarityTheoryAt
            .chiralNuclearHamiltonianTheory
            paper.selectedUnitarySimilarityModel) claim () ∧
        (paper.selectedUnitarySimilarityContext.toTheoryModelContext
          paper.selectedUnitarySimilarityInterpretation).trueIn
          (UnitarySimilarityDecouplingContext.unitarySimilarityWorldAt
            .selectedTwoNucleonSystem
            paper.selectedUnitarySimilarityModel) claim () :=
  paper.selectedUnitarySimilarityContext
    |>.grounded_unitary_similarity_decoupling_transfers_all_claims
      paper.selectedUnitarySimilarityInterpretation
      (paper
        |>.bogner_furnstahl_perry_routes_establish_grounded_shared_decoupling
          suppression observables theoryUse worldRepresentation)


namespace Countermodels

structure ReducedTwoBodyPreservationReadout where
  unitaryResidualValue : Real
  initialTwoBodyObservableValue : Real
  evolvedTwoBodyObservableValue : Real
  initialThreeBodyContributionValue : Real
  evolvedThreeBodyContributionValue : Real

def ReducedTwoBodyPreservationReadout.HasUnitaryTwoBodyPreservation
    (readout : ReducedTwoBodyPreservationReadout) : Prop :=
  readout.unitaryResidualValue = 0 ∧
    readout.initialTwoBodyObservableValue =
      readout.evolvedTwoBodyObservableValue

def ReducedTwoBodyPreservationReadout.HasInducedThreeBodyPreservation
    (readout : ReducedTwoBodyPreservationReadout) : Prop :=
  readout.initialThreeBodyContributionValue =
    readout.evolvedThreeBodyContributionValue

noncomputable def twoBodyPreservationWithoutInducedThreeBodyControl :
    ReducedTwoBodyPreservationReadout where
  unitaryResidualValue := 0
  initialTwoBodyObservableValue := 1
  evolvedTwoBodyObservableValue := 1
  initialThreeBodyContributionValue := 0
  evolvedThreeBodyContributionValue := 1

theorem two_body_unitarity_does_not_control_omitted_induced_three_body_content :
    twoBodyPreservationWithoutInducedThreeBodyControl.HasUnitaryTwoBodyPreservation ∧
      ¬twoBodyPreservationWithoutInducedThreeBodyControl.HasInducedThreeBodyPreservation := by
  norm_num [
    ReducedTwoBodyPreservationReadout.HasUnitaryTwoBodyPreservation,
    ReducedTwoBodyPreservationReadout.HasInducedThreeBodyPreservation,
    twoBodyPreservationWithoutInducedThreeBodyControl]

structure ReducedOffDiagonalSuppressionReadout where
  initialOffDiagonalValue : Real
  evolvedOffDiagonalValue : Real

def ReducedOffDiagonalSuppressionReadout.HasOffDiagonalSuppression
    (readout : ReducedOffDiagonalSuppressionReadout) : Prop :=
  0 < readout.evolvedOffDiagonalValue ∧
    readout.evolvedOffDiagonalValue < readout.initialOffDiagonalValue

def ReducedOffDiagonalSuppressionReadout.HasExactBandDiagonalization
    (readout : ReducedOffDiagonalSuppressionReadout) : Prop :=
  readout.evolvedOffDiagonalValue = 0

noncomputable def suppressedOffDiagonalWithoutExactDecoupling :
    ReducedOffDiagonalSuppressionReadout where
  initialOffDiagonalValue := 2
  evolvedOffDiagonalValue := 1

theorem off_diagonal_suppression_does_not_imply_exact_band_diagonalization :
    suppressedOffDiagonalWithoutExactDecoupling.HasOffDiagonalSuppression ∧
      ¬suppressedOffDiagonalWithoutExactDecoupling.HasExactBandDiagonalization := by
  norm_num [
    ReducedOffDiagonalSuppressionReadout.HasOffDiagonalSuppression,
    ReducedOffDiagonalSuppressionReadout.HasExactBandDiagonalization,
    suppressedOffDiagonalWithoutExactDecoupling]

structure ReducedFiniteBasisConvergenceReadout where
  testedBasisDimension : Nat
  completeBasisDimension : Nat
  successiveDifferenceValue : Real
  omittedContributionValue : Real

def ReducedFiniteBasisConvergenceReadout.HasTestedBasisConvergence
    (readout : ReducedFiniteBasisConvergenceReadout) : Prop :=
  0 < readout.testedBasisDimension ∧
    readout.successiveDifferenceValue = 0

def ReducedFiniteBasisConvergenceReadout.HasCompleteManyBodyConvergence
    (readout : ReducedFiniteBasisConvergenceReadout) : Prop :=
  readout.testedBasisDimension = readout.completeBasisDimension ∧
    readout.omittedContributionValue = 0

noncomputable def finiteBasisConvergenceWithOmittedContribution :
    ReducedFiniteBasisConvergenceReadout where
  testedBasisDimension := 4
  completeBasisDimension := 8
  successiveDifferenceValue := 0
  omittedContributionValue := 1

theorem tested_basis_convergence_does_not_control_the_full_many_body_space :
    finiteBasisConvergenceWithOmittedContribution.HasTestedBasisConvergence ∧
      ¬finiteBasisConvergenceWithOmittedContribution.HasCompleteManyBodyConvergence := by
  norm_num [
    ReducedFiniteBasisConvergenceReadout.HasTestedBasisConvergence,
    ReducedFiniteBasisConvergenceReadout.HasCompleteManyBodyConvergence,
    finiteBasisConvergenceWithOmittedContribution]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.BognerFurnstahlPerry2007
