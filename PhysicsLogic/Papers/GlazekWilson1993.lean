import PhysicsLogic.Framework.UnitarySimilarityDecoupling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Głazek and Wilson 1993

This module parses the original similarity-renormalization paper. It separates
the ultraviolet and small-denominator diagnosis, the unitary band-producing
similarity transformation, the perturbative counterterm recursion, the
all-order solvable model, and the explicit nonperturbative limitation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GlazekWilson1993

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uHamiltonian uSimilarity uBand uSpectrum uCutoff uOrder
  uCounterterm uObservable

inductive Regime where
  | cutoffDiagnosis
  | similarityConstruction
  | recursivePerturbation
  | solvableModel
  | nonperturbativeScope
deriving DecidableEq, Repr

inductive Theory where
  | cutoffHamiltonianTheory
deriving DecidableEq, Repr

inductive World where
  | selectedHamiltonianSystem
deriving DecidableEq, Repr

/-- Typed source route for finite unitary similarity decoupling. -/
inductive GlazekWilsonUnitaryDecouplingDerivation where
  | finiteSimilarityBandEliminationAndSpectrumPreservation

structure GlazekWilsonTypes where
  System : Type uSystem
  Hamiltonian : Type uHamiltonian
  Similarity : Type uSimilarity
  EnergyBand : Type uBand
  Spectrum : Type uSpectrum
  Cutoff : Type uCutoff
  PerturbativeOrder : Type uOrder
  Counterterm : Type uCounterterm
  Observable : Type uObservable

/--
The three-level Hamiltonian printed on journal pp. 5863-5864. The high state
has energy `Lambda`, both low states have energy `m`, high-low transitions
have strength `g Lambda`, and the degenerate low-low transition has strength
`g m`. Keeping all nine entries prevents the two perturbative obstacles from
collapsing into one unnamed "renormalization problem."
-/
structure DiagnosticThreeLevelHamiltonianReadout where
  cutoffValue : Real
  lowEnergyValue : Real
  couplingValue : Real
  highHighValue : Real
  highFirstLowValue : Real
  highSecondLowValue : Real
  firstLowHighValue : Real
  firstLowFirstLowValue : Real
  firstLowSecondLowValue : Real
  secondLowHighValue : Real
  secondLowFirstLowValue : Real
  secondLowSecondLowValue : Real

namespace DiagnosticThreeLevelHamiltonianReadout

/-- The illustrative cutoff and degenerate low-energy sector are nontrivial. -/
def EnergyDomainAt
    (readout : DiagnosticThreeLevelHamiltonianReadout) : Prop :=
  0 < readout.lowEnergyValue /\
    readout.lowEnergyValue < readout.cutoffValue /\
      readout.couplingValue ≠ 0

/-- Every entry of the original symmetric three-level diagnostic matrix. -/
def SourceMatrixAt
    (readout : DiagnosticThreeLevelHamiltonianReadout) : Prop :=
  readout.EnergyDomainAt /\
    readout.highHighValue = readout.cutoffValue /\
      readout.highFirstLowValue =
          readout.couplingValue * readout.cutoffValue /\
        readout.highSecondLowValue =
            readout.couplingValue * readout.cutoffValue /\
          readout.firstLowHighValue =
              readout.couplingValue * readout.cutoffValue /\
            readout.firstLowFirstLowValue = readout.lowEnergyValue /\
              readout.firstLowSecondLowValue =
                  readout.couplingValue * readout.lowEnergyValue /\
                readout.secondLowHighValue =
                    readout.couplingValue * readout.cutoffValue /\
                  readout.secondLowFirstLowValue =
                      readout.couplingValue * readout.lowEnergyValue /\
                    readout.secondLowSecondLowValue = readout.lowEnergyValue

/-- The cutoff-sensitive sector consists of the four high-low transitions. -/
def UltravioletJumpCouplingsAt
    (readout : DiagnosticThreeLevelHamiltonianReadout) : Prop :=
  readout.EnergyDomainAt /\
    readout.highHighValue = readout.cutoffValue /\
      readout.firstLowFirstLowValue = readout.lowEnergyValue /\
        readout.secondLowSecondLowValue = readout.lowEnergyValue /\
          readout.highFirstLowValue =
              readout.couplingValue * readout.cutoffValue /\
            readout.highSecondLowValue =
                readout.couplingValue * readout.cutoffValue /\
              readout.firstLowHighValue =
                  readout.couplingValue * readout.cutoffValue /\
                readout.secondLowHighValue =
                  readout.couplingValue * readout.cutoffValue

/-- The small-denominator sector is a nonzero coupling between equal energies. -/
def DegenerateLowEnergyCouplingsAt
    (readout : DiagnosticThreeLevelHamiltonianReadout) : Prop :=
  readout.EnergyDomainAt /\
    readout.firstLowFirstLowValue = readout.lowEnergyValue /\
      readout.secondLowSecondLowValue = readout.lowEnergyValue /\
        readout.firstLowSecondLowValue =
            readout.couplingValue * readout.lowEnergyValue /\
          readout.secondLowFirstLowValue =
            readout.couplingValue * readout.lowEnergyValue

/-- Naming nonzero transitions and exact degeneracy does not fix their scale. -/
def NamedDistinctObstacleSectorsAt
    (readout : DiagnosticThreeLevelHamiltonianReadout) : Prop :=
  readout.EnergyDomainAt /\
    readout.highFirstLowValue ≠ 0 /\
      readout.highSecondLowValue ≠ 0 /\
        readout.firstLowSecondLowValue ≠ 0 /\
          readout.secondLowFirstLowValue ≠ 0 /\
            readout.firstLowFirstLowValue =
              readout.secondLowSecondLowValue

/-- The printed Hamiltonian exhibits both physically different sectors. -/
theorem source_matrix_exposes_distinct_cutoff_jumps_and_degenerate_couplings
    (readout : DiagnosticThreeLevelHamiltonianReadout)
    (source : readout.SourceMatrixAt) :
    readout.UltravioletJumpCouplingsAt /\
      readout.DegenerateLowEnergyCouplingsAt /\
        readout.highFirstLowValue ≠ 0 /\
          readout.firstLowSecondLowValue ≠ 0 /\
            0 < readout.highHighValue - readout.firstLowFirstLowValue /\
              readout.firstLowFirstLowValue -
                readout.secondLowSecondLowValue = 0 := by
  rcases source with
    ⟨domain, high, highFirst, highSecond, firstHigh, firstLow,
      firstSecond, secondHigh, secondFirst, secondLow⟩
  have cutoffPositive : 0 < readout.cutoffValue :=
    lt_trans domain.1 domain.2.1
  refine
    ⟨⟨domain, high, firstLow, secondLow, highFirst, highSecond,
        firstHigh, secondHigh⟩,
      ⟨domain, firstLow, secondLow, firstSecond, secondFirst⟩,
      ?_, ?_, ?_, ?_⟩
  · rw [highFirst]
    exact mul_ne_zero domain.2.2 (ne_of_gt cutoffPositive)
  · rw [firstSecond]
    exact mul_ne_zero domain.2.2 (ne_of_gt domain.1)
  · rw [high, firstLow]
    exact sub_pos.mpr domain.2.1
  · rw [firstLow, secondLow]
    exact sub_self _

namespace Countermodels

noncomputable def originalThreeLevelDiagnosticReadout :
    DiagnosticThreeLevelHamiltonianReadout where
  cutoffValue := 4
  lowEnergyValue := 1
  couplingValue := 1
  highHighValue := 4
  highFirstLowValue := 4
  highSecondLowValue := 4
  firstLowHighValue := 4
  firstLowFirstLowValue := 1
  firstLowSecondLowValue := 1
  secondLowHighValue := 4
  secondLowFirstLowValue := 1
  secondLowSecondLowValue := 1

noncomputable def degenerateLowSectorWithoutUltravioletJumps :=
  { originalThreeLevelDiagnosticReadout with
    highFirstLowValue := 0
    highSecondLowValue := 0
    firstLowHighValue := 0
    secondLowHighValue := 0 }

noncomputable def ultravioletJumpsWithoutDegenerateLowCoupling :=
  { originalThreeLevelDiagnosticReadout with
    firstLowSecondLowValue := 0
    secondLowFirstLowValue := 0 }

noncomputable def namedObstaclesWithWrongCutoffScaling :=
  { originalThreeLevelDiagnosticReadout with
    highFirstLowValue := 1
    highSecondLowValue := 1
    firstLowHighValue := 1
    secondLowHighValue := 1 }

/-- The original three-level matrix has cutoff-sized and low-energy couplings. -/
theorem original_three_level_diagnostic_hamiltonian_is_inhabited :
    originalThreeLevelDiagnosticReadout.SourceMatrixAt := by
  norm_num [SourceMatrixAt, EnergyDomainAt,
    originalThreeLevelDiagnosticReadout]

/-- Exact low-energy degeneracy does not manufacture cutoff-sized transitions. -/
theorem degenerate_low_energy_coupling_does_not_supply_ultraviolet_jumps :
    degenerateLowSectorWithoutUltravioletJumps.DegenerateLowEnergyCouplingsAt /\
      ¬degenerateLowSectorWithoutUltravioletJumps.UltravioletJumpCouplingsAt := by
  norm_num [DegenerateLowEnergyCouplingsAt, UltravioletJumpCouplingsAt,
    EnergyDomainAt, degenerateLowSectorWithoutUltravioletJumps,
    originalThreeLevelDiagnosticReadout]

/-- Cutoff-sized transitions do not manufacture the degenerate-sector coupling. -/
theorem ultraviolet_jumps_do_not_supply_degenerate_low_energy_coupling :
    ultravioletJumpsWithoutDegenerateLowCoupling.UltravioletJumpCouplingsAt /\
      ¬ultravioletJumpsWithoutDegenerateLowCoupling.DegenerateLowEnergyCouplingsAt := by
  norm_num [UltravioletJumpCouplingsAt, DegenerateLowEnergyCouplingsAt,
    EnergyDomainAt, ultravioletJumpsWithoutDegenerateLowCoupling,
    originalThreeLevelDiagnosticReadout]

/-- Nonzero named obstacle sectors do not determine the printed `g Lambda` scale. -/
theorem named_obstacle_sectors_do_not_supply_the_original_three_level_matrix :
    namedObstaclesWithWrongCutoffScaling.NamedDistinctObstacleSectorsAt /\
      ¬namedObstaclesWithWrongCutoffScaling.SourceMatrixAt := by
  norm_num [NamedDistinctObstacleSectorsAt, SourceMatrixAt, EnergyDomainAt,
    namedObstaclesWithWrongCutoffScaling,
    originalThreeLevelDiagnosticReadout]

end Countermodels

end DiagnosticThreeLevelHamiltonianReadout

/--
Scalar shadow of the exactly solvable model's journal p. 5870 equations
(4.2) and (4.3). The values remain paper-local: Lean checks their algebraic
relation without pretending to solve the original integral Hamiltonian.
-/
structure RunningCountertermFormulaReadout where
  cutoffValue : Real
  referenceCutoffValue : Real
  couplingValue : Real
  finiteParameterValue : Real
  runningCountertermValue : Real
  transformedInteractionMatrixElementValueAt : Real -> Real -> Real

namespace RunningCountertermFormulaReadout

/--
The printed logarithm and quotient are used only on a positive-cutoff domain,
with the displayed denominator kept explicitly nonzero.
-/
def FormulaDomainAt
    (readout : RunningCountertermFormulaReadout) : Prop :=
  0 < readout.cutoffValue /\
    0 < readout.referenceCutoffValue /\
      1 +
          (readout.finiteParameterValue + readout.couplingValue) *
            Real.log
              (readout.cutoffValue / readout.referenceCutoffValue) ≠
        0

/--
Journal p. 5870, equation (4.2):

`u(Lambda) =
  [f - g (f + g) log(Lambda/Lambda_0)] /
  [1 + (f + g) log(Lambda/Lambda_0)]`.
-/
def EquationFourTwoAt
    (readout : RunningCountertermFormulaReadout) : Prop :=
  readout.runningCountertermValue =
    (readout.finiteParameterValue -
        readout.couplingValue *
          (readout.finiteParameterValue + readout.couplingValue) *
            Real.log
              (readout.cutoffValue / readout.referenceCutoffValue)) /
      (1 +
        (readout.finiteParameterValue + readout.couplingValue) *
          Real.log
            (readout.cutoffValue / readout.referenceCutoffValue))

/--
Journal p. 5870, equation (4.3):
`<z|V'|z'> = -g - u(Lambda)`.

The model coordinate `z` is a squared transverse momentum, so the
formula is retained for every nonnegative pair of source labels.
-/
def MatrixElementDomainAt (z zPrime : Real) : Prop :=
  0 ≤ z /\ 0 ≤ zPrime

def EquationFourThreeAt
    (readout : RunningCountertermFormulaReadout) : Prop :=
  ∀ z zPrime : Real,
    MatrixElementDomainAt z zPrime ->
      readout.transformedInteractionMatrixElementValueAt z zPrime =
        -readout.couplingValue - readout.runningCountertermValue

def SourceFormulaAt
    (readout : RunningCountertermFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourTwoAt /\
      readout.EquationFourThreeAt

/--
At the reference cutoff `Lambda = Lambda_0`, equation (4.2)
recovers the finite parameter `u(Lambda_0) = f` printed immediately
below it.
-/
theorem equation_four_two_at_reference_cutoff_recovers_finite_parameter
    (readout : RunningCountertermFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equation : readout.EquationFourTwoAt)
    (atReference :
      readout.cutoffValue = readout.referenceCutoffValue) :
    readout.runningCountertermValue = readout.finiteParameterValue := by
  rw [equation, atReference]
  simp [div_self (ne_of_gt domain.2.1)]

/--
Combining equations (4.2) and (4.3) at the reference cutoff retains the
displayed transformed matrix element `-g-f`.
-/
theorem equations_four_two_and_four_three_at_reference_cutoff
    (readout : RunningCountertermFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (atReference :
      readout.cutoffValue = readout.referenceCutoffValue) :
    ∀ z zPrime : Real,
      MatrixElementDomainAt z zPrime ->
        readout.transformedInteractionMatrixElementValueAt z zPrime =
          -readout.couplingValue - readout.finiteParameterValue := by
  have running :=
    readout.equation_four_two_at_reference_cutoff_recovers_finite_parameter
      formula.1 formula.2.1 atReference
  have transformed : readout.EquationFourThreeAt := formula.2.2
  intro z zPrime labels
  rw [transformed z zPrime labels, running]

namespace Countermodels

def namedRunningCountertermWithoutFormula :
    RunningCountertermFormulaReadout where
  cutoffValue := 1
  referenceCutoffValue := 1
  couplingValue := 0
  finiteParameterValue := 0
  runningCountertermValue := 1
  transformedInteractionMatrixElementValueAt := fun _ _ => 0

def HasNamedRunningCounterterm
    (readout : RunningCountertermFormulaReadout) : Prop :=
  readout.FormulaDomainAt

/-- A named running counterterm does not supply equations (4.2)-(4.3). -/
theorem named_running_counterterm_does_not_supply_equations_four_two_and_four_three :
    HasNamedRunningCounterterm namedRunningCountertermWithoutFormula /\
      Not namedRunningCountertermWithoutFormula.SourceFormulaAt := by
  constructor
  · norm_num [HasNamedRunningCounterterm, FormulaDomainAt,
      namedRunningCountertermWithoutFormula]
  · intro formula
    have equation := formula.2.1
    norm_num [EquationFourTwoAt,
      namedRunningCountertermWithoutFormula] at equation

end Countermodels

end RunningCountertermFormulaReadout

/-- Physical data and proposition-valued relations used by the paper. -/
structure PaperFramework (T : GlazekWilsonTypes) where
  system : T.System
  freeHamiltonian : T.Hamiltonian
  bareHamiltonian : T.Hamiltonian
  interactionHamiltonian : T.Hamiltonian
  transformedHamiltonian : T.Hamiltonian
  transformedInteractionHamiltonian : T.Hamiltonian
  similarityMatrix : T.Similarity
  farOffDiagonalSector : T.EnergyBand
  selectedSpectrum : T.Spectrum
  ultravioletCutoff : T.Cutoff
  arbitraryFiniteOrder : T.PerturbativeOrder
  recursiveCounterterm : T.Counterterm
  fittedObservable : T.Observable
  diagnosticHamiltonianReadout : DiagnosticThreeLevelHamiltonianReadout
  runningCountertermFormulaReadout : RunningCountertermFormulaReadout

  validity : ValidityContext T.System Regime

  hamiltonianRepresentsSystemAt :
    T.Hamiltonian -> T.System -> Regime -> Prop
  hamiltonianDecomposesAt :
    T.Hamiltonian -> T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  transformedInteractionPartOfAt :
    T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  finiteCutoffSelectedAt :
    T.Cutoff -> T.Hamiltonian -> T.System -> Regime -> Prop
  diagnosticHamiltonianReadoutRepresentsAt :
    DiagnosticThreeLevelHamiltonianReadout -> T.Hamiltonian ->
      T.Hamiltonian -> T.Hamiltonian -> T.Cutoff -> T.System -> Regime -> Prop
  freeEigenbasisKnownAt : T.Hamiltonian -> T.System -> Regime -> Prop
  largeEnergyJumpTermsPresentAt :
    T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  nearDegenerateTermsPresentAt :
    T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  largeJumpsGenerateFiniteOrderCutoffDependenceAt :
    T.Hamiltonian -> T.Cutoff -> T.System -> Regime -> Prop
  nearDegeneracyGeneratesSmallDenominatorsAt :
    T.Hamiltonian -> T.System -> Regime -> Prop

  finiteSimilarityRouteAppliesAt : T.System -> Regime -> Prop
  similarityMatrixSelectedAt :
    T.Similarity -> T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  similarityMatrixUnitaryAt : T.Similarity -> T.System -> Regime -> Prop
  similarityTransformsAt :
    T.Similarity -> T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  farOffDiagonalSectorSelectedAt :
    T.EnergyBand -> T.Hamiltonian -> T.System -> Regime -> Prop
  farOffDiagonalEliminationCalculatedAt :
    T.EnergyBand -> T.Hamiltonian -> T.Hamiltonian -> T.Similarity ->
      T.System -> Regime -> Prop
  farOffDiagonalElementsVanishAt :
    T.EnergyBand -> T.Hamiltonian -> T.System -> Regime -> Prop
  bandDiagonalAt :
    T.Hamiltonian -> T.EnergyBand -> T.System -> Regime -> Prop
  spectrumSelectedAt :
    T.Spectrum -> T.Hamiltonian -> T.System -> Regime -> Prop
  unitarityPreservesSpectrumCalculatedAt :
    T.Spectrum -> T.Hamiltonian -> T.Hamiltonian -> T.Similarity ->
      T.System -> Regime -> Prop
  sameSpectrumAt :
    T.Spectrum -> T.Hamiltonian -> T.Hamiltonian -> T.System -> Regime -> Prop
  remainingDenominatorsComparableToEnergySumsAt :
    T.Hamiltonian -> T.EnergyBand -> T.System -> Regime -> Prop
  perturbativeScopeQualifiedAt : T.System -> Regime -> Prop

  recursiveQEquationDerivedAt :
    T.Hamiltonian -> T.PerturbativeOrder -> T.System -> Regime -> Prop
  countertermStructureSelectedAt :
    T.Counterterm -> T.PerturbativeOrder -> T.System -> Regime -> Prop
  countertermCancelsDivergenceAt :
    T.Counterterm -> T.Hamiltonian -> T.Cutoff -> T.PerturbativeOrder ->
      T.System -> Regime -> Prop
  finiteIndexMatrixElementsCutoffIndependentThroughOrderAt :
    T.Hamiltonian -> T.Cutoff -> T.PerturbativeOrder -> T.System ->
      Regime -> Prop
  orderIsArbitraryFiniteAt :
    T.PerturbativeOrder -> T.System -> Regime -> Prop

  logarithmicTestModelSelectedAt :
    T.Hamiltonian -> T.System -> Regime -> Prop
  constantCountertermsSufficeAt :
    T.Counterterm -> T.Hamiltonian -> T.System -> Regime -> Prop
  inductionClosesAllPerturbativeOrdersAt :
    T.Hamiltonian -> T.Counterterm -> T.System -> Regime -> Prop
  runningCountertermSolvedAt :
    T.Counterterm -> T.Cutoff -> T.Observable -> T.System -> Regime -> Prop
  observablesCutoffIndependentInLimitAt :
    T.Observable -> T.Counterterm -> T.Cutoff -> T.System -> Regime -> Prop
  formulaCutoffValueRepresentsAt :
    Real -> T.Cutoff -> T.System -> Regime -> Prop
  formulaReferenceCutoffSelectedForObservableAt :
    Real -> T.Observable -> T.System -> Regime -> Prop
  formulaCouplingValueRepresentsInteractionAt :
    Real -> T.Hamiltonian -> T.System -> Regime -> Prop
  formulaFiniteParameterValueFixedByObservableAt :
    Real -> T.Observable -> T.System -> Regime -> Prop
  formulaRunningCountertermValueRepresentsAt :
    Real -> T.Counterterm -> T.Cutoff -> T.System -> Regime -> Prop
  formulaTransformedInteractionMatrixElementValueRepresentsAt :
    (Real -> Real -> Real) -> T.Hamiltonian -> T.Cutoff -> T.System ->
      Regime -> Prop

  largeWithinBandElementsAllowedAt :
    T.Hamiltonian -> T.EnergyBand -> T.System -> Regime -> Prop
  nonperturbativeCutoffDependenceExhibitedAt :
    T.Hamiltonian -> T.Cutoff -> T.System -> Regime -> Prop
  bandDiagonalNotSufficientForNonperturbativeIndependenceAt :
    T.Hamiltonian -> T.System -> Regime -> Prop
  iterationConvergenceRequiresCaseAnalysisAt :
    T.Similarity -> T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace PaperFramework

variable {T : GlazekWilsonTypes}

def DivergenceDiagnosisSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .cutoffDiagnosis ∧
    paper.hamiltonianRepresentsSystemAt
      paper.bareHamiltonian paper.system .cutoffDiagnosis ∧
    paper.hamiltonianDecomposesAt paper.bareHamiltonian paper.freeHamiltonian
      paper.interactionHamiltonian paper.system .cutoffDiagnosis ∧
    paper.finiteCutoffSelectedAt paper.ultravioletCutoff paper.bareHamiltonian
      paper.system .cutoffDiagnosis ∧
    paper.freeEigenbasisKnownAt
      paper.freeHamiltonian paper.system .cutoffDiagnosis

/--
The printed diagnostic matrix represents the selected bare/free/interaction
Hamiltonians and the selected finite cutoff, not an unrelated scalar example.
-/
def DiagnosticThreeLevelHamiltonianPackageAt (paper : PaperFramework T) : Prop :=
  paper.diagnosticHamiltonianReadoutRepresentsAt
      paper.diagnosticHamiltonianReadout paper.bareHamiltonian
        paper.freeHamiltonian paper.interactionHamiltonian
          paper.ultravioletCutoff paper.system .cutoffDiagnosis /\
    paper.diagnosticHamiltonianReadout.SourceMatrixAt

def DivergenceDiagnosisCalculation (paper : PaperFramework T) : Prop :=
  paper.DivergenceDiagnosisSetup ->
    paper.largeEnergyJumpTermsPresentAt paper.interactionHamiltonian
        paper.freeHamiltonian paper.system .cutoffDiagnosis ∧
      paper.nearDegenerateTermsPresentAt paper.interactionHamiltonian
          paper.freeHamiltonian paper.system .cutoffDiagnosis ∧
        paper.largeJumpsGenerateFiniteOrderCutoffDependenceAt
            paper.interactionHamiltonian paper.ultravioletCutoff paper.system
            .cutoffDiagnosis ∧
          paper.nearDegeneracyGeneratesSmallDenominatorsAt
            paper.interactionHamiltonian paper.system .cutoffDiagnosis /\
            paper.DiagnosticThreeLevelHamiltonianPackageAt

def EstablishedDivergenceDiagnosis (paper : PaperFramework T) : Prop :=
  paper.DivergenceDiagnosisSetup ∧
    paper.DivergenceDiagnosisCalculation ∧
      paper.largeEnergyJumpTermsPresentAt paper.interactionHamiltonian
          paper.freeHamiltonian paper.system .cutoffDiagnosis ∧
        paper.nearDegenerateTermsPresentAt paper.interactionHamiltonian
            paper.freeHamiltonian paper.system .cutoffDiagnosis ∧
          paper.largeJumpsGenerateFiniteOrderCutoffDependenceAt
              paper.interactionHamiltonian paper.ultravioletCutoff paper.system
              .cutoffDiagnosis ∧
            paper.nearDegeneracyGeneratesSmallDenominatorsAt
              paper.interactionHamiltonian paper.system .cutoffDiagnosis /\
              paper.DiagnosticThreeLevelHamiltonianPackageAt

theorem large_jumps_and_near_degeneracy_expose_perturbative_obstacles
    (paper : PaperFramework T)
    (setup : paper.DivergenceDiagnosisSetup)
    (calculation : paper.DivergenceDiagnosisCalculation) :
    paper.EstablishedDivergenceDiagnosis := by
  rcases calculation setup with
    ⟨jumps, degeneracy, cutoff, denominators, sourceHamiltonian⟩
  exact
    ⟨setup, calculation, jumps, degeneracy, cutoff, denominators,
      sourceHamiltonian⟩

/-- The diagnosed paper result retains its actual original three-level matrix. -/
theorem established_diagnosis_retains_original_three_level_hamiltonian
    (paper : PaperFramework T)
    (diagnosis : paper.EstablishedDivergenceDiagnosis) :
    paper.DiagnosticThreeLevelHamiltonianPackageAt := by
  rcases diagnosis with
    ⟨_setup, _calculation, _jumps, _degeneracy, _cutoff,
      _denominators, sourceHamiltonian⟩
  exact sourceHamiltonian

/-- The two original obstacles belong to different nonzero matrix sectors. -/
theorem established_diagnosis_exposes_distinct_original_matrix_sectors
    (paper : PaperFramework T)
    (diagnosis : paper.EstablishedDivergenceDiagnosis) :
    paper.diagnosticHamiltonianReadout.UltravioletJumpCouplingsAt /\
      paper.diagnosticHamiltonianReadout.DegenerateLowEnergyCouplingsAt /\
        paper.diagnosticHamiltonianReadout.highFirstLowValue ≠ 0 /\
          paper.diagnosticHamiltonianReadout.firstLowSecondLowValue ≠ 0 /\
            0 < paper.diagnosticHamiltonianReadout.highHighValue -
              paper.diagnosticHamiltonianReadout.firstLowFirstLowValue /\
              paper.diagnosticHamiltonianReadout.firstLowFirstLowValue -
                paper.diagnosticHamiltonianReadout.secondLowSecondLowValue = 0 :=
  paper.diagnosticHamiltonianReadout
    |>.source_matrix_exposes_distinct_cutoff_jumps_and_degenerate_couplings
      (paper.established_diagnosis_retains_original_three_level_hamiltonian
        diagnosis).2

def SimilarityConstructionLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .similarityConstruction ∧
    paper.hamiltonianRepresentsSystemAt
        paper.bareHamiltonian paper.system .similarityConstruction ∧
      paper.hamiltonianRepresentsSystemAt
          paper.transformedHamiltonian paper.system
            .similarityConstruction ∧
        paper.finiteSimilarityRouteAppliesAt
            paper.system .similarityConstruction ∧
          paper.similarityMatrixSelectedAt paper.similarityMatrix
              paper.bareHamiltonian paper.transformedHamiltonian paper.system
              .similarityConstruction ∧
            paper.similarityMatrixUnitaryAt
                paper.similarityMatrix paper.system .similarityConstruction ∧
              paper.similarityTransformsAt paper.similarityMatrix
                  paper.bareHamiltonian paper.transformedHamiltonian
                  paper.system .similarityConstruction ∧
                paper.farOffDiagonalSectorSelectedAt
                    paper.farOffDiagonalSector paper.bareHamiltonian
                    paper.system .similarityConstruction ∧
                  paper.spectrumSelectedAt paper.selectedSpectrum
                      paper.bareHamiltonian paper.system
                      .similarityConstruction ∧
                    paper.perturbativeScopeQualifiedAt
                      paper.system .similarityConstruction

def SimilarityConstructionSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedDivergenceDiagnosis ∧
    paper.SimilarityConstructionLocalSetup

def SimilarityConstructionCalculation (paper : PaperFramework T) : Prop :=
  paper.SimilarityConstructionSetup ->
    paper.farOffDiagonalEliminationCalculatedAt paper.farOffDiagonalSector
        paper.bareHamiltonian paper.transformedHamiltonian
        paper.similarityMatrix paper.system .similarityConstruction ∧
      paper.farOffDiagonalElementsVanishAt paper.farOffDiagonalSector
          paper.transformedHamiltonian paper.system .similarityConstruction ∧
        paper.bandDiagonalAt paper.transformedHamiltonian
            paper.farOffDiagonalSector paper.system .similarityConstruction ∧
          paper.unitarityPreservesSpectrumCalculatedAt paper.selectedSpectrum
              paper.bareHamiltonian paper.transformedHamiltonian
              paper.similarityMatrix paper.system .similarityConstruction ∧
            paper.sameSpectrumAt paper.selectedSpectrum paper.bareHamiltonian
                paper.transformedHamiltonian paper.system
                .similarityConstruction ∧
              paper.remainingDenominatorsComparableToEnergySumsAt
                paper.transformedHamiltonian paper.farOffDiagonalSector
                paper.system .similarityConstruction

/--
The source relation retains the original diagnosis, local similarity setup,
and calculation contracts, but no established similarity or shared endpoint.
-/
def GlazekWilsonUnitaryDecouplingDerivationObtains
    (paper : PaperFramework T) :
    GlazekWilsonUnitaryDecouplingDerivation -> Prop
  | .finiteSimilarityBandEliminationAndSpectrumPreservation =>
      paper.DivergenceDiagnosisSetup ∧
        paper.DivergenceDiagnosisCalculation ∧
          paper.SimilarityConstructionLocalSetup ∧
            paper.SimilarityConstructionCalculation

def EstablishedSimilarityConstruction (paper : PaperFramework T) : Prop :=
  paper.SimilarityConstructionSetup ∧
    paper.SimilarityConstructionCalculation ∧
      paper.farOffDiagonalEliminationCalculatedAt paper.farOffDiagonalSector
          paper.bareHamiltonian paper.transformedHamiltonian
          paper.similarityMatrix paper.system .similarityConstruction ∧
        paper.farOffDiagonalElementsVanishAt paper.farOffDiagonalSector
            paper.transformedHamiltonian paper.system
              .similarityConstruction ∧
          paper.bandDiagonalAt paper.transformedHamiltonian
              paper.farOffDiagonalSector paper.system
                .similarityConstruction ∧
            paper.unitarityPreservesSpectrumCalculatedAt paper.selectedSpectrum
                paper.bareHamiltonian paper.transformedHamiltonian
                paper.similarityMatrix paper.system .similarityConstruction ∧
              paper.sameSpectrumAt paper.selectedSpectrum paper.bareHamiltonian
                  paper.transformedHamiltonian paper.system
                  .similarityConstruction ∧
                paper.remainingDenominatorsComparableToEnergySumsAt
                  paper.transformedHamiltonian paper.farOffDiagonalSector
                  paper.system .similarityConstruction

theorem unitary_similarity_eliminates_far_off_diagonal_elements_and_preserves_spectrum
    (paper : PaperFramework T)
    (setup : paper.SimilarityConstructionSetup)
    (calculation : paper.SimilarityConstructionCalculation) :
    paper.EstablishedSimilarityConstruction := by
  rcases calculation setup with
    ⟨elimination, vanish, band, preservation, spectrum, denominators⟩
  exact
    ⟨setup, calculation, elimination, vanish, band, preservation,
      spectrum, denominators⟩

def CountertermRecursionLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .recursivePerturbation ∧
    paper.orderIsArbitraryFiniteAt paper.arbitraryFiniteOrder
      paper.system .recursivePerturbation

def CountertermRecursionSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedSimilarityConstruction ∧
    paper.CountertermRecursionLocalSetup

def CountertermRecursionCalculation (paper : PaperFramework T) : Prop :=
  paper.CountertermRecursionSetup ->
    paper.recursiveQEquationDerivedAt paper.transformedHamiltonian
        paper.arbitraryFiniteOrder paper.system .recursivePerturbation ∧
      paper.countertermStructureSelectedAt paper.recursiveCounterterm
          paper.arbitraryFiniteOrder paper.system .recursivePerturbation ∧
        paper.countertermCancelsDivergenceAt paper.recursiveCounterterm
            paper.transformedHamiltonian paper.ultravioletCutoff
            paper.arbitraryFiniteOrder paper.system .recursivePerturbation ∧
          paper.finiteIndexMatrixElementsCutoffIndependentThroughOrderAt
            paper.transformedHamiltonian paper.ultravioletCutoff
            paper.arbitraryFiniteOrder paper.system .recursivePerturbation

def EstablishedCountertermRecursion (paper : PaperFramework T) : Prop :=
  paper.CountertermRecursionSetup ∧
    paper.CountertermRecursionCalculation ∧
      paper.recursiveQEquationDerivedAt paper.transformedHamiltonian
          paper.arbitraryFiniteOrder paper.system .recursivePerturbation ∧
        paper.countertermStructureSelectedAt paper.recursiveCounterterm
            paper.arbitraryFiniteOrder paper.system .recursivePerturbation ∧
          paper.countertermCancelsDivergenceAt paper.recursiveCounterterm
              paper.transformedHamiltonian paper.ultravioletCutoff
              paper.arbitraryFiniteOrder paper.system .recursivePerturbation ∧
            paper.finiteIndexMatrixElementsCutoffIndependentThroughOrderAt
              paper.transformedHamiltonian paper.ultravioletCutoff
              paper.arbitraryFiniteOrder paper.system .recursivePerturbation

theorem recursive_counterterms_establish_finite_order_cutoff_independence
    (paper : PaperFramework T)
    (setup : paper.CountertermRecursionSetup)
    (calculation : paper.CountertermRecursionCalculation) :
    paper.EstablishedCountertermRecursion := by
  rcases calculation setup with ⟨recursion, selected, cancellation, finite⟩
  exact ⟨setup, calculation, recursion, selected, cancellation, finite⟩

def SolvableModelLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .solvableModel ∧
    paper.logarithmicTestModelSelectedAt
      paper.bareHamiltonian paper.system .solvableModel

def SolvableModelSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedCountertermRecursion ∧
    paper.SolvableModelLocalSetup

/--
The scalar equation-(4.2)-(4.3) readout is tied to the paper's selected
cutoff, fitted observable, bare interaction, recursive counterterm, and
transformed interaction before its source formulas are used. The transformed
interaction is separately required to be part of the transformed Hamiltonian.
-/
def RunningCountertermFormulaPackageAt
    (paper : PaperFramework T) : Prop :=
  let readout := paper.runningCountertermFormulaReadout
  paper.formulaCutoffValueRepresentsAt readout.cutoffValue
      paper.ultravioletCutoff paper.system .solvableModel ∧
    paper.formulaReferenceCutoffSelectedForObservableAt
        readout.referenceCutoffValue paper.fittedObservable paper.system
          .solvableModel ∧
      paper.formulaCouplingValueRepresentsInteractionAt
          readout.couplingValue paper.interactionHamiltonian paper.system
            .solvableModel ∧
        paper.formulaFiniteParameterValueFixedByObservableAt
            readout.finiteParameterValue paper.fittedObservable paper.system
              .solvableModel ∧
          paper.formulaRunningCountertermValueRepresentsAt
              readout.runningCountertermValue paper.recursiveCounterterm
                paper.ultravioletCutoff paper.system .solvableModel ∧
            paper.transformedInteractionPartOfAt
                paper.transformedInteractionHamiltonian
                  paper.transformedHamiltonian paper.system .solvableModel ∧
              paper.formulaTransformedInteractionMatrixElementValueRepresentsAt
                  readout.transformedInteractionMatrixElementValueAt
                    paper.transformedInteractionHamiltonian
                      paper.ultravioletCutoff paper.system .solvableModel ∧
                readout.SourceFormulaAt

def SolvableModelCalculation (paper : PaperFramework T) : Prop :=
  paper.SolvableModelSetup ->
    paper.constantCountertermsSufficeAt paper.recursiveCounterterm
        paper.bareHamiltonian paper.system .solvableModel ∧
      paper.inductionClosesAllPerturbativeOrdersAt paper.bareHamiltonian
          paper.recursiveCounterterm paper.system .solvableModel ∧
        paper.runningCountertermSolvedAt paper.recursiveCounterterm
            paper.ultravioletCutoff paper.fittedObservable paper.system
            .solvableModel ∧
          paper.RunningCountertermFormulaPackageAt ∧
            paper.observablesCutoffIndependentInLimitAt paper.fittedObservable
              paper.recursiveCounterterm paper.ultravioletCutoff paper.system
              .solvableModel

def EstablishedSolvableModel (paper : PaperFramework T) : Prop :=
  paper.SolvableModelSetup ∧
    paper.SolvableModelCalculation ∧
      paper.constantCountertermsSufficeAt paper.recursiveCounterterm
          paper.bareHamiltonian paper.system .solvableModel ∧
        paper.inductionClosesAllPerturbativeOrdersAt paper.bareHamiltonian
            paper.recursiveCounterterm paper.system .solvableModel ∧
          paper.runningCountertermSolvedAt paper.recursiveCounterterm
              paper.ultravioletCutoff paper.fittedObservable paper.system
              .solvableModel ∧
            paper.RunningCountertermFormulaPackageAt ∧
              paper.observablesCutoffIndependentInLimitAt paper.fittedObservable
                paper.recursiveCounterterm paper.ultravioletCutoff paper.system
                .solvableModel

theorem constant_counterterm_model_closes_all_orders
    (paper : PaperFramework T)
    (setup : paper.SolvableModelSetup)
    (calculation : paper.SolvableModelCalculation) :
  paper.EstablishedSolvableModel := by
  rcases calculation setup with
    ⟨constant, induction, running, formulaPackage, observables⟩
  exact
    ⟨setup, calculation, constant, induction, running, formulaPackage,
      observables⟩

/--
The established solvable-model result retains the literal journal
equation-(4.2)-(4.3) package rather than only the named running calculation.
-/
theorem established_solvable_model_retains_running_counterterm_formula_package
    (paper : PaperFramework T)
    (model : paper.EstablishedSolvableModel) :
    paper.RunningCountertermFormulaPackageAt := by
  rcases model with
    ⟨_setup, _calculation, _constant, _induction, _running,
      formulaPackage, _observables⟩
  exact formulaPackage

/--
When the selected scalar cutoff equals the readout's reference cutoff, the
established model inherits `u(Lambda_0) = f` and
`<z|V'|z'> = -g-f` directly from the printed equations.
-/
theorem established_solvable_model_recovers_reference_cutoff_values
    (paper : PaperFramework T)
    (model : paper.EstablishedSolvableModel)
    (atReference :
      paper.runningCountertermFormulaReadout.cutoffValue =
        paper.runningCountertermFormulaReadout.referenceCutoffValue) :
    paper.runningCountertermFormulaReadout.runningCountertermValue =
        paper.runningCountertermFormulaReadout.finiteParameterValue ∧
      ∀ z zPrime : Real,
        RunningCountertermFormulaReadout.MatrixElementDomainAt z zPrime ->
          paper.runningCountertermFormulaReadout.transformedInteractionMatrixElementValueAt
              z zPrime =
            -paper.runningCountertermFormulaReadout.couplingValue -
              paper.runningCountertermFormulaReadout.finiteParameterValue := by
  rcases
      paper.established_solvable_model_retains_running_counterterm_formula_package
        model with
    ⟨_cutoff, _reference, _coupling, _finite, _running, _interactionPart,
      _matrix, formula⟩
  exact
    ⟨paper.runningCountertermFormulaReadout
        |>.equation_four_two_at_reference_cutoff_recovers_finite_parameter
          formula.1 formula.2.1 atReference,
      paper.runningCountertermFormulaReadout
        |>.equations_four_two_and_four_three_at_reference_cutoff
          formula atReference⟩

def NonperturbativeScopeLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .nonperturbativeScope

def NonperturbativeScopeSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedSimilarityConstruction ∧
    paper.NonperturbativeScopeLocalSetup

def NonperturbativeScopeAssessment (paper : PaperFramework T) : Prop :=
  paper.NonperturbativeScopeSetup ->
    paper.largeWithinBandElementsAllowedAt paper.transformedHamiltonian
        paper.farOffDiagonalSector paper.system .nonperturbativeScope ∧
      paper.nonperturbativeCutoffDependenceExhibitedAt
          paper.transformedHamiltonian paper.ultravioletCutoff paper.system
          .nonperturbativeScope ∧
        paper.bandDiagonalNotSufficientForNonperturbativeIndependenceAt
            paper.transformedHamiltonian paper.system
            .nonperturbativeScope ∧
          paper.iterationConvergenceRequiresCaseAnalysisAt
            paper.similarityMatrix paper.system .nonperturbativeScope

def EstablishedNonperturbativeScope (paper : PaperFramework T) : Prop :=
  paper.NonperturbativeScopeSetup ∧
    paper.NonperturbativeScopeAssessment ∧
      paper.largeWithinBandElementsAllowedAt paper.transformedHamiltonian
          paper.farOffDiagonalSector paper.system .nonperturbativeScope ∧
        paper.nonperturbativeCutoffDependenceExhibitedAt
            paper.transformedHamiltonian paper.ultravioletCutoff paper.system
            .nonperturbativeScope ∧
          paper.bandDiagonalNotSufficientForNonperturbativeIndependenceAt
              paper.transformedHamiltonian paper.system
              .nonperturbativeScope ∧
            paper.iterationConvergenceRequiresCaseAnalysisAt
              paper.similarityMatrix paper.system .nonperturbativeScope

theorem band_diagonal_counterexample_limits_nonperturbative_claim
    (paper : PaperFramework T)
    (setup : paper.NonperturbativeScopeSetup)
    (assessment : paper.NonperturbativeScopeAssessment) :
    paper.EstablishedNonperturbativeScope := by
  rcases assessment setup with ⟨large, dependence, insufficient, convergence⟩
  exact ⟨setup, assessment, large, dependence, insufficient, convergence⟩

def CompleteResult (paper : PaperFramework T) : Prop :=
  paper.EstablishedDivergenceDiagnosis ∧
    paper.EstablishedSimilarityConstruction ∧
      paper.EstablishedCountertermRecursion ∧
        paper.EstablishedSolvableModel ∧
          paper.EstablishedNonperturbativeScope

theorem complete_glazek_wilson_1993_logic
    (paper : PaperFramework T)
    (diagnosis : paper.EstablishedDivergenceDiagnosis)
    (similarity : paper.EstablishedSimilarityConstruction)
    (recursion : paper.EstablishedCountertermRecursion)
    (model : paper.EstablishedSolvableModel)
    (scope : paper.EstablishedNonperturbativeScope) :
    paper.CompleteResult :=
  ⟨diagnosis, similarity, recursion, model, scope⟩

/-! ## Shared unitary-similarity decoupling adapter -/

def selectedUnitarySimilarityContext (paper : PaperFramework T) :
    UnitarySimilarityDecouplingContext
      T.System T.Hamiltonian T.Similarity T.EnergyBand T.Spectrum Regime where
  selectedSystem := paper.system
  selectedInitialHamiltonian := paper.bareHamiltonian
  selectedTransformedHamiltonian := paper.transformedHamiltonian
  selectedTransformation := paper.similarityMatrix
  selectedOffDiagonalSector := paper.farOffDiagonalSector
  selectedInvariantContent := paper.selectedSpectrum
  selectedRegime := .similarityConstruction
  validity := paper.validity
  describesAt := paper.hamiltonianRepresentsSystemAt
  transformationConstructionAppliesAt := fun transformation system regime =>
    transformation = paper.similarityMatrix ∧
      paper.finiteSimilarityRouteAppliesAt system regime
  transformsAt := paper.similarityTransformsAt
  unitaryAt := paper.similarityMatrixUnitaryAt
  offDiagonalSectorSelectedAt := paper.farOffDiagonalSectorSelectedAt
  suppressionCalculatedAt := paper.farOffDiagonalEliminationCalculatedAt
  offDiagonalSuppressedAt := paper.farOffDiagonalElementsVanishAt
  bandDiagonalAt := paper.bandDiagonalAt
  invariantContentSelectedAt := paper.spectrumSelectedAt
  contentPreservationCalculatedAt :=
    paper.unitarityPreservesSpectrumCalculatedAt
  contentPreservedAt := paper.sameSpectrumAt
  scopeQualifiedAt := fun transformation system regime =>
    transformation = paper.similarityMatrix ∧
      paper.perturbativeScopeQualifiedAt system regime

def selectedUnitarySimilarityModel (paper : PaperFramework T) :
    UnitarySimilarityDecouplingModel
      T.System T.Hamiltonian T.Similarity T.EnergyBand T.Spectrum Regime :=
  paper.selectedUnitarySimilarityContext.modelAt

theorem unitary_similarity_model_retains_glazek_wilson_semantics
    (paper : PaperFramework T) :
    paper.selectedUnitarySimilarityContext
      |>.SelectedUnitarySimilaritySemanticsAt
        paper.selectedUnitarySimilarityModel :=
  rfl

/--
The finite similarity construction setup realizes the exact qualified shared
setup before elimination, band-diagonalization, or spectrum-preservation
outputs are used.
-/
theorem similarity_local_setup_realizes_shared_qualified_transformation_setup
    (paper : PaperFramework T)
    (localSetup : paper.SimilarityConstructionLocalSetup) :
    paper.selectedUnitarySimilarityContext
      |>.SelectedQualifiedTransformationSetupAt
        paper.selectedUnitarySimilarityModel := by
  rcases localSetup with
    ⟨valid, initialDescription, transformedDescription, routeMode,
      _selected, unitary, transforms, sector, content, scope⟩
  have qualifiedScope :
      paper.perturbativeScopeQualifiedAt
        paper.system .similarityConstruction :=
    scope
  exact
    ⟨⟨paper.unitary_similarity_model_retains_glazek_wilson_semantics,
        valid, initialDescription, transformedDescription,
        ⟨rfl, routeMode⟩, transforms, unitary, sector, content⟩,
      ⟨rfl, qualifiedScope⟩⟩

def selectedUnitarySimilarityInterpretation (paper : PaperFramework T) :
    UnitarySimilarityDecouplingInterpretation
      Theory World T.System T.Hamiltonian T.Similarity T.EnergyBand
        T.Spectrum Regime where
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

/-- The raw 1993 diagnosis and finite-similarity calculation realize the route. -/
theorem glazek_wilson_source_inputs_make_shared_unitary_similarity_route_applicable
    (paper : PaperFramework T)
    (diagnosisSetup : paper.DivergenceDiagnosisSetup)
    (diagnosisCalculation : paper.DivergenceDiagnosisCalculation)
    (localSetup : paper.SimilarityConstructionLocalSetup)
    (similarityCalculation : paper.SimilarityConstructionCalculation) :
    paper.selectedUnitarySimilarityContext
      |>.UnitarySimilarityDecouplingRouteApplicableAt
        paper.selectedUnitarySimilarityModel := by
  have diagnosis : paper.EstablishedDivergenceDiagnosis :=
    paper.large_jumps_and_near_degeneracy_expose_perturbative_obstacles
      diagnosisSetup diagnosisCalculation
  have setup : paper.SimilarityConstructionSetup :=
    ⟨diagnosis, localSetup⟩
  rcases similarityCalculation setup with
    ⟨elimination, vanish, band, preservation, sameSpectrum, _denominators⟩
  have qualifiedSetup :=
    paper.similarity_local_setup_realizes_shared_qualified_transformation_setup
      localSetup
  apply
    paper.selectedUnitarySimilarityContext
      |>.setup_and_calculations_make_unitary_similarity_route_applicable
  · exact qualifiedSetup.1
  · intro _
    exact ⟨elimination, vanish⟩
  · intro _
    exact band
  · intro _
    exact ⟨preservation, sameSpectrum⟩
  · exact qualifiedSetup.2

/--
The finite similarity-matrix source route structurally explains selected
band decoupling and spectrum preservation without a completed endpoint.
-/
theorem
    glazek_wilson_source_inputs_realize_structural_unitary_band_decoupling_explanation
    (paper : PaperFramework T)
    (diagnosisSetup : paper.DivergenceDiagnosisSetup)
    (diagnosisCalculation : paper.DivergenceDiagnosisCalculation)
    (localSetup : paper.SimilarityConstructionLocalSetup)
    (similarityCalculation : paper.SimilarityConstructionCalculation) :
    paper.selectedUnitarySimilarityContext
      |>.DirectSourceStructuralUnitaryBandDecouplingExplanationAt
        paper.selectedUnitarySimilarityModel
        .finiteSimilarityBandEliminationAndSpectrumPreservation
        paper.GlazekWilsonUnitaryDecouplingDerivationObtains := by
  have route :=
    paper.glazek_wilson_source_inputs_make_shared_unitary_similarity_route_applicable
      diagnosisSetup diagnosisCalculation localSetup similarityCalculation
  exact
    paper.selectedUnitarySimilarityContext
      |>.source_derivation_and_applicable_route_realize_structural_unitary_band_decoupling_explanation
        paper.selectedUnitarySimilarityModel
        GlazekWilsonUnitaryDecouplingDerivation.finiteSimilarityBandEliminationAndSpectrumPreservation
        paper.GlazekWilsonUnitaryDecouplingDerivationObtains
        ⟨diagnosisSetup, diagnosisCalculation, localSetup,
          similarityCalculation⟩ route

theorem glazek_wilson_routes_make_shared_unitary_similarity_route_applicable
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction) :
    paper.selectedUnitarySimilarityContext
      |>.UnitarySimilarityDecouplingRouteApplicableAt
        paper.selectedUnitarySimilarityModel := by
  rcases similarity with
    ⟨setup, _calculation, elimination, vanish, band,
      preservation, sameSpectrum, denominators⟩
  have qualifiedSetup :=
    paper.similarity_local_setup_realizes_shared_qualified_transformation_setup
      setup.2
  apply
    paper.selectedUnitarySimilarityContext
      |>.setup_and_calculations_make_unitary_similarity_route_applicable
  · exact qualifiedSetup.1
  · intro _
    exact ⟨elimination, vanish⟩
  · intro _
    exact band
  · intro _
    exact ⟨preservation, sameSpectrum⟩
  · exact qualifiedSetup.2

/--
The finite similarity construction structurally explains band decoupling and
spectrum preservation only in its selected perturbative scope. The adapter
consumes the complete route directly and does not infer convergence,
nonperturbative control, or preservation of arbitrary content.
-/
theorem glazek_wilson_routes_realize_structural_unitary_band_decoupling_explanation
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction) :
    paper.selectedUnitarySimilarityContext
      |>.RouteStructuralUnitaryBandDecouplingExplanationAt
        paper.selectedUnitarySimilarityModel :=
  paper.selectedUnitarySimilarityContext
    |>.applicable_route_realizes_structural_unitary_band_decoupling_explanation
      (paper.glazek_wilson_routes_make_shared_unitary_similarity_route_applicable
        similarity)

theorem glazek_wilson_routes_establish_shared_unitary_similarity_decoupling
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction) :
    paper.selectedUnitarySimilarityContext
      |>.EstablishedUnitarySimilarityDecouplingAt
        paper.selectedUnitarySimilarityModel :=
  paper.selectedUnitarySimilarityContext
    |>.applicable_route_establishes_unitary_similarity_decoupling
      (paper.glazek_wilson_routes_make_shared_unitary_similarity_route_applicable
        similarity)

/--
The finite similarity construction realizes physical equivalence only for the
selected spectrum and qualified perturbative scope encoded by this paper. It
does not assert that arbitrary unitary descriptions preserve all physical
meaning.
-/
theorem
    glazek_wilson_unitary_decoupling_realizes_selected_content_equivalence
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction) :
    paper.selectedUnitarySimilarityModel
      |>.DirectSelectedContentPhysicalEquivalenceAt :=
  paper.selectedUnitarySimilarityContext
    |>.established_unitary_decoupling_realizes_selected_content_equivalence
      (paper.glazek_wilson_routes_establish_shared_unitary_similarity_decoupling
        similarity)

/--
The original journal pp. 5864-5866 finite-similarity construction realizes
the direct shared stopping point: selected unitary transformation,
far-off-diagonal suppression, band interpretation, preserved spectrum, and
qualified perturbative scope.
-/
theorem
    glazek_wilson_routes_exhibit_nonvacuous_shared_unitary_similarity_decoupling
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction) :
    paper.selectedUnitarySimilarityModel
      |>.NonvacuousUnitarySimilarityDecouplingAt :=
  paper.selectedUnitarySimilarityContext
    |>.established_unitary_similarity_decoupling_exhibits_nonvacuous_unitary_similarity_decoupling
      (paper.glazek_wilson_routes_establish_shared_unitary_similarity_decoupling
        similarity)

theorem unitary_similarity_model_inputs_establish_theory_model_grounding
    (paper : PaperFramework T)
    (localSetup : paper.SimilarityConstructionLocalSetup)
    (theoryUse : paper.theoryUsesSystem .cutoffHamiltonianTheory paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedHamiltonianSystem) :
    paper.selectedUnitarySimilarityContext.TheoryModelGroundingAt
      paper.selectedUnitarySimilarityInterpretation
      .cutoffHamiltonianTheory .selectedHamiltonianSystem
      paper.selectedUnitarySimilarityModel := by
  apply
    paper.selectedUnitarySimilarityContext
      |>.theory_model_inputs_establish_grounding
        paper.selectedUnitarySimilarityInterpretation
        (paper
          |>.similarity_local_setup_realizes_shared_qualified_transformation_setup
            localSetup)
        theoryUse worldRepresentation
  · intro claim shared
    exact ⟨theoryUse, shared⟩
  · intro claim shared
    exact ⟨worldRepresentation, shared⟩

theorem glazek_wilson_routes_establish_grounded_shared_decoupling
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction)
    (theoryUse : paper.theoryUsesSystem .cutoffHamiltonianTheory paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedHamiltonianSystem) :
    paper.selectedUnitarySimilarityContext
      |>.TheoryModelGroundedUnitarySimilarityDecouplingAt
        paper.selectedUnitarySimilarityInterpretation
        .cutoffHamiltonianTheory .selectedHamiltonianSystem
        paper.selectedUnitarySimilarityModel :=
  paper.selectedUnitarySimilarityContext
    |>.established_result_and_grounding_establish_grounded_result
      paper.selectedUnitarySimilarityInterpretation
      (paper.glazek_wilson_routes_establish_shared_unitary_similarity_decoupling
        similarity)
      (paper.unitary_similarity_model_inputs_establish_theory_model_grounding
        similarity.1.2 theoryUse worldRepresentation)

theorem grounded_glazek_wilson_decoupling_transfers_every_shared_claim
    (paper : PaperFramework T)
    (similarity : paper.EstablishedSimilarityConstruction)
    (theoryUse : paper.theoryUsesSystem .cutoffHamiltonianTheory paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedHamiltonianSystem) :
    ∀ claim,
      (paper.selectedUnitarySimilarityContext.toTheoryModelContext
          paper.selectedUnitarySimilarityInterpretation).theoryEntails
          (UnitarySimilarityDecouplingContext.unitarySimilarityTheoryAt
            .cutoffHamiltonianTheory
            paper.selectedUnitarySimilarityModel) claim () ∧
        (paper.selectedUnitarySimilarityContext.toTheoryModelContext
          paper.selectedUnitarySimilarityInterpretation).trueIn
          (UnitarySimilarityDecouplingContext.unitarySimilarityWorldAt
            .selectedHamiltonianSystem
            paper.selectedUnitarySimilarityModel) claim () :=
  paper.selectedUnitarySimilarityContext
    |>.grounded_unitary_similarity_decoupling_transfers_all_claims
      paper.selectedUnitarySimilarityInterpretation
      (paper.glazek_wilson_routes_establish_grounded_shared_decoupling
        similarity theoryUse worldRepresentation)


namespace Countermodels

structure ReducedSimilarityScopeReadout where
  unitaryResidualValue : Real
  initialSelectedSpectrumValue : Real
  transformedSelectedSpectrumValue : Real
  nonperturbativeResidualValue : Real

def ReducedSimilarityScopeReadout.HasSelectedUnitarySpectrumPreservation
    (readout : ReducedSimilarityScopeReadout) : Prop :=
  readout.unitaryResidualValue = 0 ∧
    readout.initialSelectedSpectrumValue =
      readout.transformedSelectedSpectrumValue

def ReducedSimilarityScopeReadout.HasControlledNonperturbativeDynamics
    (readout : ReducedSimilarityScopeReadout) : Prop :=
  readout.nonperturbativeResidualValue = 0

noncomputable def preservedSpectrumWithOpenNonperturbativeDynamics :
    ReducedSimilarityScopeReadout where
  unitaryResidualValue := 0
  initialSelectedSpectrumValue := 1
  transformedSelectedSpectrumValue := 1
  nonperturbativeResidualValue := 1

theorem selected_unitary_spectrum_does_not_control_nonperturbative_dynamics :
    preservedSpectrumWithOpenNonperturbativeDynamics.HasSelectedUnitarySpectrumPreservation ∧
      ¬preservedSpectrumWithOpenNonperturbativeDynamics.HasControlledNonperturbativeDynamics := by
  norm_num [
    ReducedSimilarityScopeReadout.HasSelectedUnitarySpectrumPreservation,
    ReducedSimilarityScopeReadout.HasControlledNonperturbativeDynamics,
    preservedSpectrumWithOpenNonperturbativeDynamics]

structure ReducedCountertermOrderReadout where
  controlledPerturbativeOrder : Nat
  selectedOrderCutoffResidual : Real
  higherOrderCutoffResidual : Real

def ReducedCountertermOrderReadout.HasSelectedOrderRenormalization
    (readout : ReducedCountertermOrderReadout) : Prop :=
  0 < readout.controlledPerturbativeOrder ∧
    readout.selectedOrderCutoffResidual = 0

def ReducedCountertermOrderReadout.HasAllOrderCutoffIndependence
    (readout : ReducedCountertermOrderReadout) : Prop :=
  readout.higherOrderCutoffResidual = 0

noncomputable def finiteOrderRenormalizationWithHigherOrderResidual :
    ReducedCountertermOrderReadout where
  controlledPerturbativeOrder := 1
  selectedOrderCutoffResidual := 0
  higherOrderCutoffResidual := 1

theorem finite_order_counterterms_do_not_establish_all_order_cutoff_independence :
    finiteOrderRenormalizationWithHigherOrderResidual.HasSelectedOrderRenormalization ∧
      ¬finiteOrderRenormalizationWithHigherOrderResidual.HasAllOrderCutoffIndependence := by
  norm_num [
    ReducedCountertermOrderReadout.HasSelectedOrderRenormalization,
    ReducedCountertermOrderReadout.HasAllOrderCutoffIndependence,
    finiteOrderRenormalizationWithHigherOrderResidual]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.GlazekWilson1993
