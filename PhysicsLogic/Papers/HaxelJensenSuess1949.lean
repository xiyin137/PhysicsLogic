import Mathlib.Data.Finset.Basic
import PhysicsLogic.Framework.SpinOrbitShellClosure
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Formal Logic of Haxel-Jensen-Suess 1949

This module parses the original one-page letter
*On the "Magic Numbers" in Nuclear Structure*. The paper classifies
single-nucleon levels through an isotropic oscillator, anharmonic orbital
splitting, and strong spin-orbit splitting. A multiplicity and filling
calculation then produces the displayed magic numbers, followed by a
qualified comparison with the observed magic-number pattern and odd-mass
nuclear spins and magnetic moments.

The oscillator spectrum, Yukawa spin-orbit interaction, level ordering, and
empirical comparison remain explicit proposition-valued hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.HaxelJensenSuess1949

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ExplanationModes

universe u

structure HJSTypes where
  NucleonSpecies : Type u
  LevelScheme : Type u
  OscillatorGroup : Type u
  OscillatorState : Type u
  OrbitalTerm : Type u
  JTerm : Type u
  Observation : Type u
  Regime : Type u

/-- The three orthogonal one-dimensional oscillator quantum numbers whose
sum is the paper's single oscillator label `r`. -/
structure CartesianOscillatorQuantumNumbers where
  first : Nat
  second : Nat
  third : Nat
deriving DecidableEq, Repr

inductive HJSShellTheory where
  | oscillatorSpinOrbitShellModel
deriving DecidableEq, Repr

inductive HJSShellWorld where
  | observedOddMassNuclei
deriving DecidableEq, Repr

inductive HJSStructuralConstraint where
  | oscillatorAnharmonicMarkedHighJFilling
deriving DecidableEq, Repr

/--
Typed witness naming the complete source route used by the shared structural
explanation. Whether this route obtains is represented separately below.
-/
inductive HJSSpinOrbitClosureDerivation where
  | oscillatorMarkedHighJClosureAndAssessment
deriving DecidableEq, Repr

def hjsDisplayedMagicClosures : Finset Nat :=
  {14, 28, 50, 82, 126}

def commonHigherMagicClosures : Finset Nat :=
  {28, 50, 82, 126}

/-- Paper-local physical and calculational vocabulary. -/
structure ShellFramework (T : HJSTypes) where
  nucleons : T.NucleonSpecies
  isotropicOscillatorScheme : T.LevelScheme
  anharmonicOrbitalScheme : T.LevelScheme
  spinOrbitScheme : T.LevelScheme

  firstGroup : T.OscillatorGroup
  secondGroup : T.OscillatorGroup
  thirdGroup : T.OscillatorGroup
  fourthGroup : T.OscillatorGroup
  fifthGroup : T.OscillatorGroup
  sixthGroup : T.OscillatorGroup
  seventhGroup : T.OscillatorGroup

  highestD : T.OrbitalTerm
  highestF : T.OrbitalTerm
  highestG : T.OrbitalTerm
  highestH : T.OrbitalTerm
  highestI : T.OrbitalTerm

  oscillatorQuantumNumberOfGroup : T.OscillatorGroup → Nat
  oscillatorPredecessorGroupAt : T.OscillatorGroup → T.OscillatorGroup
  spatialOscillatorMultiplicityValueAt : T.OscillatorGroup → Nat
  nucleonSpinStateMultiplicityValueAt : T.NucleonSpecies → Nat
  oscillatorGroupMultiplicityValueAt : T.OscillatorGroup → Nat
  cumulativeOscillatorMultiplicityValueAt : T.OscillatorGroup → Nat
  oscillatorCoordinatesOfState :
    T.OscillatorState → CartesianOscillatorQuantumNumbers
  physicalCartesianOccupationsOfState :
    T.OscillatorState → CartesianOscillatorQuantumNumbers
  physicalCartesianOccupationStatesAt :
    T.OscillatorGroup → Finset CartesianOscillatorQuantumNumbers
  orbitalAngularMomentumOfTerm : T.OrbitalTerm → Nat
  twiceTotalAngularMomentumOfJTerm : T.JTerm → Nat
  jTermMultiplicityValueAt : T.JTerm → Nat
  parentOrbitalTermOf : T.JTerm → T.OrbitalTerm
  centralOrbitalEnergyValueAt : T.LevelScheme → T.OrbitalTerm → Real
  spinOrbitCoefficientValueAt : T.LevelScheme → T.OrbitalTerm → Real
  completedGroupUpperEnergyValueAt :
    T.LevelScheme → T.OscillatorGroup → Real
  residualGroupLowerEnergyValueAt :
    T.LevelScheme → T.OscillatorGroup → Real

  dFiveHalf : T.JTerm
  fSevenHalf : T.JTerm
  gNineHalf : T.JTerm
  hElevenHalf : T.JTerm
  iThirteenHalf : T.JTerm

  oddMassSpinMomentData : T.Observation
  shellStabilityData : T.Observation
  nuclearShellRegime : T.Regime

  nuclearShellDescriptionValidAt :
    T.NucleonSpecies → T.Regime → Prop
  independentLastNucleonDescriptionAt :
    T.NucleonSpecies → T.Regime → Prop
  isotropicOscillatorApproximationAt :
    T.LevelScheme → T.NucleonSpecies → T.Regime → Prop
  oscillatorGroupCharacterizedByQuantumNumberAt :
    T.OscillatorGroup → T.LevelScheme → T.Regime → Prop
  oscillatorStateOccursInGroupAt :
    T.OscillatorState → T.OscillatorGroup →
      T.LevelScheme → T.Regime → Prop

  isotropicAnharmonicitySplitsGroupByOrbitalMomentumAt :
    T.LevelScheme → T.LevelScheme → T.Regime → Prop
  orbitalTermOccursInGroupAt :
    T.OrbitalTerm → T.OscillatorGroup → T.LevelScheme → T.Regime → Prop
  yukawaSpinOrbitInteractionUsedAt :
    T.NucleonSpecies → T.LevelScheme → T.Regime → Prop
  highestJTermMarkedlySeparatedAt :
    T.JTerm → T.OscillatorGroup → T.LevelScheme → T.Regime → Prop

  completedGroupPlusNextHighestJClosesShellAt :
    T.OscillatorGroup → T.JTerm → Nat → T.LevelScheme → T.Regime → Prop
  displayedMagicPatternCalculatedAt :
    T.LevelScheme → Finset Nat → T.Regime → Prop

  enhancedStabilityObservedAt :
    T.Observation → Finset Nat → T.Regime → Prop
  oddMassSpinsAndMomentsAgreeWithClassificationAt :
    T.Observation → T.LevelScheme → T.Regime → Prop
  calculatedClosuresMatchObservedAt :
    Finset Nat → Finset Nat → T.Observation → T.Regime → Prop
  spinOrbitClassificationAccountsForObservedMagicNumbersAt :
    T.LevelScheme → Finset Nat → Finset Nat →
      T.Observation → T.Regime → Prop
  anharmonicOscillatorPreferredToPotentialWellAt :
    T.LevelScheme → T.Regime → Prop
  nuclearForceRangeNotNotablySmallerThanRadiusAt :
    T.Regime → Prop
  detailedAccountDeferredAt :
    T.Regime → Prop

  theoryUsesSelectedShellModelAt :
    HJSShellTheory →
      T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
        Finset Nat → Finset Nat → T.Regime → Prop
  selectedShellModelRepresentsWorldAt :
    T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
      Finset Nat → Finset Nat → T.Regime → HJSShellWorld → Prop
  theoryAcceptsSharedClaimAt :
    HJSShellTheory →
      T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
        Finset Nat → Finset Nat → T.Regime →
          SpinOrbitShellClosureClaim → Prop
  worldRealizesSharedClaimAt :
    HJSShellWorld →
      T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
        Finset Nat → Finset Nat → T.Regime →
          SpinOrbitShellClosureClaim → Prop

namespace ShellFramework

variable {T : HJSTypes}

/-- Effective central-field doublet. This realizes the assumed splitting;
it does not calculate a radial Yukawa interaction from microscopic forces. -/
def centralFieldDoublet (framework : ShellFramework T)
    (scheme : T.LevelScheme) (orbital : T.OrbitalTerm) :
    SpinHalfCentralField.Doublet where
  orbitalL := framework.orbitalAngularMomentumOfTerm orbital
  centralEnergy := framework.centralOrbitalEnergyValueAt scheme orbital
  coefficient := framework.spinOrbitCoefficientValueAt scheme orbital

def jTermEnergyValueAt (framework : ShellFramework T)
    (scheme : T.LevelScheme) (term : T.JTerm) : Real :=
  SpinHalfCentralField.levelEnergy
    (framework.centralFieldDoublet scheme (framework.parentOrbitalTermOf term)).centralEnergy
    (framework.centralFieldDoublet scheme (framework.parentOrbitalTermOf term)).coefficient
    (framework.orbitalAngularMomentumOfTerm (framework.parentOrbitalTermOf term))
    (framework.twiceTotalAngularMomentumOfJTerm term)

def jTermComesFromOrbitalTermAt (framework : ShellFramework T)
    (term : T.JTerm) (orbital : T.OrbitalTerm)
    (scheme : T.LevelScheme) (regime : T.Regime) : Prop :=
  framework.parentOrbitalTermOf term = orbital ∧
    scheme = framework.spinOrbitScheme ∧ regime = framework.nuclearShellRegime ∧
      SpinHalfOrbitalPartnerRule (framework.twiceTotalAngularMomentumOfJTerm term)
        (framework.orbitalAngularMomentumOfTerm orbital)

def PhysicalSpinOrbitSplittingAt (framework : ShellFramework T)
    (scheme : T.LevelScheme) (orbital : T.OrbitalTerm) : Prop :=
  0 < framework.orbitalAngularMomentumOfTerm orbital ∧
    framework.spinOrbitCoefficientValueAt scheme orbital ≠ 0

def orbitalTermSplitIntoJPartnersAt (framework : ShellFramework T)
    (central spinOrbit : T.LevelScheme) (nucleons : T.NucleonSpecies)
    (regime : T.Regime) : Prop :=
  central = framework.anharmonicOrbitalScheme ∧ spinOrbit = framework.spinOrbitScheme ∧
    nucleons = framework.nucleons ∧ regime = framework.nuclearShellRegime ∧
      framework.PhysicalSpinOrbitSplittingAt spinOrbit framework.highestD ∧
        framework.PhysicalSpinOrbitSplittingAt spinOrbit framework.highestF ∧
          framework.PhysicalSpinOrbitSplittingAt spinOrbit framework.highestG ∧
            framework.PhysicalSpinOrbitSplittingAt spinOrbit framework.highestH ∧
              framework.PhysicalSpinOrbitSplittingAt spinOrbit framework.highestI

theorem physical_splitting_exhibits_nonvacuous_interaction_spectrum
    (framework : ShellFramework T) (scheme : T.LevelScheme) (orbital : T.OrbitalTerm)
    (splitting : framework.PhysicalSpinOrbitSplittingAt scheme orbital) :
    (framework.centralFieldDoublet scheme orbital).NonvacuousSpinOrbitDoublet :=
  (framework.centralFieldDoublet scheme orbital).nonzero_coupling_realizes_nonvacuous_doublet
    splitting.1 splitting.2

theorem calibrated_high_j_term_has_the_computed_doublet_energy
    (framework : ShellFramework T) (term : T.JTerm) (orbital : T.OrbitalTerm)
    (parent : framework.parentOrbitalTermOf term = orbital)
    (higherJ : framework.twiceTotalAngularMomentumOfJTerm term =
      2 * framework.orbitalAngularMomentumOfTerm orbital + 1) :
    framework.jTermEnergyValueAt framework.spinOrbitScheme term =
      (framework.centralFieldDoublet framework.spinOrbitScheme orbital).higherEnergy := by
  simp only [jTermEnergyValueAt, SpinHalfCentralField.Doublet.higherEnergy,
    SpinHalfCentralField.Doublet.higherTwiceJ, centralFieldDoublet, parent, higherJ]

/-- The source labels oscillator shells starting at one; the conventional
three-dimensional oscillator excitation number therefore starts at zero. -/
def zeroBasedOscillatorExcitationNumber
    (framework : ShellFramework T)
    (group : T.OscillatorGroup) : Nat :=
  framework.oscillatorQuantumNumberOfGroup group - 1

theorem positive_oscillator_shell_label_recovers_zero_based_excitation
    (framework : ShellFramework T)
    {group : T.OscillatorGroup}
    (positive : 0 < framework.oscillatorQuantumNumberOfGroup group) :
    framework.zeroBasedOscillatorExcitationNumber group + 1 =
      framework.oscillatorQuantumNumberOfGroup group := by
  simp only [zeroBasedOscillatorExcitationNumber]
  omega

/--
Table I's indexed three-dimensional oscillator group has a spatial
degeneracy and two independent nucleon spin states. Their product gives the
actual shell capacity `r (r + 1)` rather than a named multiplicity predicate.
-/
def oscillatorMultiplicityCalculatedAt
    (framework : ShellFramework T)
    (group : T.OscillatorGroup) (multiplicity : Nat)
    (scheme : T.LevelScheme) (regime : T.Regime) : Prop :=
  scheme = framework.isotropicOscillatorScheme ∧
    regime = framework.nuclearShellRegime ∧
      0 < framework.oscillatorQuantumNumberOfGroup group ∧
        framework.nucleonSpinStateMultiplicityValueAt framework.nucleons = 2 ∧
          2 * framework.spatialOscillatorMultiplicityValueAt group =
              framework.oscillatorQuantumNumberOfGroup group *
                (framework.oscillatorQuantumNumberOfGroup group + 1) ∧
            framework.oscillatorGroupMultiplicityValueAt group = multiplicity ∧
              multiplicity =
                framework.nucleonSpinStateMultiplicityValueAt
                    framework.nucleons *
                  framework.spatialOscillatorMultiplicityValueAt group

/--
Column 3 is a genuine cumulative occupancy: its closed form satisfies
`3 N_r = r (r + 1) (r + 2)`, and every noninitial group adds its actual
capacity to the physically indexed preceding group.
-/
def cumulativeMultiplicityCalculatedAt
    (framework : ShellFramework T)
    (group : T.OscillatorGroup) (multiplicity : Nat)
    (scheme : T.LevelScheme) (regime : T.Regime) : Prop :=
  scheme = framework.isotropicOscillatorScheme ∧
    regime = framework.nuclearShellRegime ∧
      framework.cumulativeOscillatorMultiplicityValueAt group = multiplicity ∧
        3 * multiplicity =
            framework.oscillatorQuantumNumberOfGroup group *
              (framework.oscillatorQuantumNumberOfGroup group + 1) *
                (framework.oscillatorQuantumNumberOfGroup group + 2) ∧
          (framework.oscillatorQuantumNumberOfGroup group = 1 →
            multiplicity = framework.oscillatorGroupMultiplicityValueAt group) ∧
            (1 < framework.oscillatorQuantumNumberOfGroup group →
              framework.oscillatorQuantumNumberOfGroup
                    (framework.oscillatorPredecessorGroupAt group) + 1 =
                  framework.oscillatorQuantumNumberOfGroup group ∧
                framework.cumulativeOscillatorMultiplicityValueAt
                    (framework.oscillatorPredecessorGroupAt group) +
                  framework.oscillatorGroupMultiplicityValueAt group =
                    multiplicity)

/-- Column 7 assigns an actual `2 j + 1` capacity to each spin-orbit term. -/
def jTermMultiplicityCalculatedAt
    (framework : ShellFramework T)
    (term : T.JTerm) (multiplicity : Nat)
    (scheme : T.LevelScheme) (regime : T.Regime) : Prop :=
  scheme = framework.spinOrbitScheme ∧
    regime = framework.nuclearShellRegime ∧
      framework.jTermMultiplicityValueAt term = multiplicity ∧
        multiplicity = framework.twiceTotalAngularMomentumOfJTerm term + 1

theorem oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
    (framework : ShellFramework T)
    {group : T.OscillatorGroup} {multiplicity : Nat}
    {scheme : T.LevelScheme} {regime : T.Regime}
    (calculation : framework.oscillatorMultiplicityCalculatedAt
      group multiplicity scheme regime) :
    framework.nucleonSpinStateMultiplicityValueAt framework.nucleons = 2 ∧
      multiplicity = 2 * framework.spatialOscillatorMultiplicityValueAt group ∧
        multiplicity =
            framework.oscillatorQuantumNumberOfGroup group *
              (framework.oscillatorQuantumNumberOfGroup group + 1) ∧
          framework.oscillatorGroupMultiplicityValueAt group = multiplicity := by
  obtain ⟨_, _, _, spin, spatial, retained, count⟩ := calculation
  rw [spin] at count
  exact ⟨spin, count, count.trans spatial, retained⟩

theorem oscillator_group_multiplicity_retains_zero_based_excitation_counting
    (framework : ShellFramework T)
    {group : T.OscillatorGroup} {multiplicity : Nat}
    {scheme : T.LevelScheme} {regime : T.Regime}
    (calculation : framework.oscillatorMultiplicityCalculatedAt
      group multiplicity scheme regime) :
    framework.zeroBasedOscillatorExcitationNumber group + 1 =
        framework.oscillatorQuantumNumberOfGroup group ∧
      2 * framework.spatialOscillatorMultiplicityValueAt group =
          (framework.zeroBasedOscillatorExcitationNumber group + 1) *
            (framework.zeroBasedOscillatorExcitationNumber group + 2) ∧
        multiplicity =
          (framework.zeroBasedOscillatorExcitationNumber group + 1) *
            (framework.zeroBasedOscillatorExcitationNumber group + 2) := by
  have shift :=
    framework.positive_oscillator_shell_label_recovers_zero_based_excitation
      calculation.2.2.1
  have next :
      framework.zeroBasedOscillatorExcitationNumber group + 2 =
        framework.oscillatorQuantumNumberOfGroup group + 1 := by
    omega
  have counting :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      calculation
  exact
    ⟨shift,
      by simpa only [shift, next] using counting.2.1.symm.trans counting.2.2.1,
      by simpa only [shift, next] using counting.2.2.1⟩

theorem cumulative_occupancy_retains_closed_form_and_predecessor_addition
    (framework : ShellFramework T)
    {group : T.OscillatorGroup} {multiplicity : Nat}
    {scheme : T.LevelScheme} {regime : T.Regime}
    (calculation : framework.cumulativeMultiplicityCalculatedAt
      group multiplicity scheme regime) :
    framework.cumulativeOscillatorMultiplicityValueAt group = multiplicity ∧
      3 * multiplicity =
          framework.oscillatorQuantumNumberOfGroup group *
            (framework.oscillatorQuantumNumberOfGroup group + 1) *
              (framework.oscillatorQuantumNumberOfGroup group + 2) ∧
        (1 < framework.oscillatorQuantumNumberOfGroup group →
          framework.oscillatorQuantumNumberOfGroup
                (framework.oscillatorPredecessorGroupAt group) + 1 =
              framework.oscillatorQuantumNumberOfGroup group ∧
            framework.cumulativeOscillatorMultiplicityValueAt
                (framework.oscillatorPredecessorGroupAt group) +
              framework.oscillatorGroupMultiplicityValueAt group =
                multiplicity) := by
  obtain ⟨_, _, retained, formula, _, predecessor⟩ := calculation
  exact ⟨retained, formula, predecessor⟩

theorem cumulative_occupancy_retains_zero_based_excitation_counting
    (framework : ShellFramework T)
    {group : T.OscillatorGroup} {multiplicity : Nat}
    {scheme : T.LevelScheme} {regime : T.Regime}
    (calculation : framework.cumulativeMultiplicityCalculatedAt
      group multiplicity scheme regime)
    (positive : 0 < framework.oscillatorQuantumNumberOfGroup group) :
    framework.zeroBasedOscillatorExcitationNumber group + 1 =
        framework.oscillatorQuantumNumberOfGroup group ∧
      3 * multiplicity =
        (framework.zeroBasedOscillatorExcitationNumber group + 1) *
          (framework.zeroBasedOscillatorExcitationNumber group + 2) *
            (framework.zeroBasedOscillatorExcitationNumber group + 3) := by
  have shift :=
    framework.positive_oscillator_shell_label_recovers_zero_based_excitation
      positive
  have next :
      framework.zeroBasedOscillatorExcitationNumber group + 2 =
        framework.oscillatorQuantumNumberOfGroup group + 1 := by
    omega
  have following :
      framework.zeroBasedOscillatorExcitationNumber group + 3 =
        framework.oscillatorQuantumNumberOfGroup group + 2 := by
    omega
  exact
    ⟨shift, by
      simpa only [shift, next, following] using
        (framework
          |>.cumulative_occupancy_retains_closed_form_and_predecessor_addition
            calculation).2.1⟩

theorem spin_orbit_term_capacity_is_twice_j_plus_one
    (framework : ShellFramework T)
    {term : T.JTerm} {multiplicity : Nat}
    {scheme : T.LevelScheme} {regime : T.Regime}
    (calculation : framework.jTermMultiplicityCalculatedAt
      term multiplicity scheme regime) :
    framework.jTermMultiplicityValueAt term = multiplicity ∧
      multiplicity = framework.twiceTotalAngularMomentumOfJTerm term + 1 :=
  calculation.2.2

/-- Arithmetic content of the letter's definition
`r = r₁ + r₂ + r₃`, kept independently of spectroscopic names. -/
def OscillatorQuantumNumberIsCoordinateSum
    (r : Nat)
    (coordinates : CartesianOscillatorQuantumNumbers) : Prop :=
  r = coordinates.first + coordinates.second + coordinates.third

/-- Actual Cartesian oscillator occupations start at zero, unlike Table I. -/
def PhysicalCartesianExcitationIsOccupationSum
    (excitation : Nat)
    (occupations : CartesianOscillatorQuantumNumbers) : Prop :=
  excitation = occupations.first + occupations.second + occupations.third

/--
The physical spatial degeneracy counts every actual zero-based Cartesian
occupation triple exactly once. Source-coordinate representatives remain
separate because the printed one-based shell label cannot equal the physical
occupation sum for the same triple.
-/
def PhysicalCartesianOccupationSpectrumAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (regime : T.Regime) : Prop :=
  (∀ group state,
    framework.oscillatorStateOccursInGroupAt state group scheme regime →
      0 < framework.oscillatorQuantumNumberOfGroup group ∧
        PhysicalCartesianExcitationIsOccupationSum
            (framework.zeroBasedOscillatorExcitationNumber group)
              (framework.physicalCartesianOccupationsOfState state) ∧
          framework.physicalCartesianOccupationsOfState state ∈
            framework.physicalCartesianOccupationStatesAt group) ∧
    (∀ group occupations,
      occupations ∈ framework.physicalCartesianOccupationStatesAt group ↔
        PhysicalCartesianExcitationIsOccupationSum
          (framework.zeroBasedOscillatorExcitationNumber group) occupations) ∧
      (∀ group occupations,
        occupations ∈ framework.physicalCartesianOccupationStatesAt group →
          ∃ state,
            framework.oscillatorStateOccursInGroupAt state group scheme regime ∧
              framework.physicalCartesianOccupationsOfState state =
                occupations) ∧
        ∀ group,
          (framework.physicalCartesianOccupationStatesAt group).card =
            framework.spatialOscillatorMultiplicityValueAt group

/-- The isotropic oscillator's one-label classification is not just a printed
group name: every group has an occurring state, and every occurring state has
three printed source coordinates summing to that group's `r`. Its distinct
physical occupations sum to the zero-based excitation `N = r - 1`. -/
def OscillatorLevelsCharacterizedByCoordinateSumAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (regime : T.Regime) : Prop :=
  (∀ group, ∃ state,
      framework.oscillatorStateOccursInGroupAt state group scheme regime) ∧
    (∀ group state,
      framework.oscillatorStateOccursInGroupAt state group scheme regime →
        OscillatorQuantumNumberIsCoordinateSum
          (framework.oscillatorQuantumNumberOfGroup group)
          (framework.oscillatorCoordinatesOfState state)) ∧
      framework.PhysicalCartesianOccupationSpectrumAt scheme regime

/-- Table I's printed coordinate sum is one above the physical occupation sum. -/
theorem source_coordinate_sum_is_one_above_physical_cartesian_occupations
    (framework : ShellFramework T)
    {scheme : T.LevelScheme} {regime : T.Regime}
    {group : T.OscillatorGroup} {state : T.OscillatorState}
    (characterization :
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt scheme regime)
    (occurs : framework.oscillatorStateOccursInGroupAt
      state group scheme regime) :
    (framework.oscillatorCoordinatesOfState state).first +
        (framework.oscillatorCoordinatesOfState state).second +
        (framework.oscillatorCoordinatesOfState state).third =
      (framework.physicalCartesianOccupationsOfState state).first +
        (framework.physicalCartesianOccupationsOfState state).second +
        (framework.physicalCartesianOccupationsOfState state).third + 1 := by
  have source := characterization.2.1 group state occurs
  have physical := characterization.2.2.1 group state occurs
  have shift :=
    framework.positive_oscillator_shell_label_recovers_zero_based_excitation
      physical.1
  simp only [OscillatorQuantumNumberIsCoordinateSum] at source
  simp only [PhysicalCartesianExcitationIsOccupationSum] at physical
  omega

/-- No actual oscillator state may identify its printed and physical triples. -/
theorem source_coordinate_triple_is_not_physical_cartesian_occupation_triple
    (framework : ShellFramework T)
    {scheme : T.LevelScheme} {regime : T.Regime}
    {group : T.OscillatorGroup} {state : T.OscillatorState}
    (characterization :
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt scheme regime)
    (occurs : framework.oscillatorStateOccursInGroupAt
      state group scheme regime) :
    framework.oscillatorCoordinatesOfState state ≠
      framework.physicalCartesianOccupationsOfState state := by
  intro identical
  have offset :=
    framework.source_coordinate_sum_is_one_above_physical_cartesian_occupations
      characterization occurs
  rw [identical] at offset
  omega

/-- Spatial multiplicity is the cardinality of actual Cartesian configurations. -/
theorem physical_spatial_degeneracy_counts_actual_cartesian_occupation_triples
    (framework : ShellFramework T)
    {scheme : T.LevelScheme} {regime : T.Regime}
    (characterization :
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt scheme regime)
    (group : T.OscillatorGroup) :
    (framework.physicalCartesianOccupationStatesAt group).card =
      framework.spatialOscillatorMultiplicityValueAt group :=
  characterization.2.2.2.2.2 group

/-- The letter's indexed oscillator table places orbital and oscillator
quantum numbers in opposite parity classes. -/
def OppositeParity (r l : Nat) : Prop :=
  r % 2 ≠ l % 2

/-- Every orbital term occurring in an oscillator group obeys the explicit
opposite-parity rule stated between the paper's r and l labels. -/
def orbitalAngularMomentumParityOpposesOscillatorQuantumNumberAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (regime : T.Regime) : Prop :=
  ∀ group term,
    framework.orbitalTermOccursInGroupAt term group scheme regime →
      OppositeParity
        (framework.oscillatorQuantumNumberOfGroup group)
        (framework.orbitalAngularMomentumOfTerm term)

/-- The source's opposite `r`/`l` parity becomes equal `N`/`l` parity
after converting its positive shell label to the zero-based excitation. -/
def OrbitalParityMatchesZeroBasedExcitationAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (regime : T.Regime) : Prop :=
  ∀ group term,
    framework.orbitalTermOccursInGroupAt term group scheme regime →
      0 < framework.oscillatorQuantumNumberOfGroup group →
        framework.zeroBasedOscillatorExcitationNumber group % 2 =
          framework.orbitalAngularMomentumOfTerm term % 2

theorem opposite_source_shell_parity_matches_zero_based_excitation_parity
    (framework : ShellFramework T)
    {scheme : T.LevelScheme} {regime : T.Regime}
    (parity : framework.orbitalAngularMomentumParityOpposesOscillatorQuantumNumberAt
      scheme regime) :
    framework.OrbitalParityMatchesZeroBasedExcitationAt scheme regime := by
  intro group term occurs positive
  have opposite := parity group term occurs
  simp only [OppositeParity] at opposite
  simp only [zeroBasedOscillatorExcitationNumber]
  omega

/-- The five marked orbital terms used later in the filling calculation
actually occur in the oscillator groups to which the letter assigns them. -/
def MarkedOrbitalTermsOccurInGroupsAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (regime : T.Regime) : Prop :=
  framework.orbitalTermOccursInGroupAt
      framework.highestD framework.thirdGroup scheme regime ∧
    framework.orbitalTermOccursInGroupAt
        framework.highestF framework.fourthGroup scheme regime ∧
      framework.orbitalTermOccursInGroupAt
          framework.highestG framework.fifthGroup scheme regime ∧
        framework.orbitalTermOccursInGroupAt
            framework.highestH framework.sixthGroup scheme regime ∧
          framework.orbitalTermOccursInGroupAt
            framework.highestI framework.seventhGroup scheme regime

/-- Table I names the five highest-orbital-momentum terms used by the
closure calculation as d, f, g, h, and i, i.e. l = 2 through 6. -/
def MarkedOrbitalAngularMomentaAt
    (framework : ShellFramework T) : Prop :=
  framework.orbitalAngularMomentumOfTerm framework.highestD = 2 ∧
    framework.orbitalAngularMomentumOfTerm framework.highestF = 3 ∧
      framework.orbitalAngularMomentumOfTerm framework.highestG = 4 ∧
        framework.orbitalAngularMomentumOfTerm framework.highestH = 5 ∧
          framework.orbitalAngularMomentumOfTerm framework.highestI = 6

/-- The half-integral j labels in Table I are represented by doubled total
angular momentum, avoiding any hidden rational-number convention. -/
def MarkedHigherJQuantumNumbersAt
    (framework : ShellFramework T) : Prop :=
  framework.twiceTotalAngularMomentumOfJTerm framework.dFiveHalf = 5 ∧
    framework.twiceTotalAngularMomentumOfJTerm framework.fSevenHalf = 7 ∧
      framework.twiceTotalAngularMomentumOfJTerm framework.gNineHalf = 9 ∧
        framework.twiceTotalAngularMomentumOfJTerm framework.hElevenHalf = 11 ∧
          framework.twiceTotalAngularMomentumOfJTerm
            framework.iThirteenHalf = 13

/-- Doubled-j form of the paper's j = l plus-or-minus 1/2 rule. The disjunction keeps
both partner branches visible; the marked terms below realize the plus
branch. -/
def JEqualsLPlusOrMinusHalf (twiceJ l : Nat) : Prop :=
  SpinHalfOrbitalPartnerRule twiceJ l

def MarkedHigherJTermsSatisfySpinOrbitRuleAt
    (framework : ShellFramework T) : Prop :=
  JEqualsLPlusOrMinusHalf
      (framework.twiceTotalAngularMomentumOfJTerm framework.dFiveHalf)
      (framework.orbitalAngularMomentumOfTerm framework.highestD) ∧
    JEqualsLPlusOrMinusHalf
        (framework.twiceTotalAngularMomentumOfJTerm framework.fSevenHalf)
        (framework.orbitalAngularMomentumOfTerm framework.highestF) ∧
      JEqualsLPlusOrMinusHalf
          (framework.twiceTotalAngularMomentumOfJTerm framework.gNineHalf)
          (framework.orbitalAngularMomentumOfTerm framework.highestG) ∧
        JEqualsLPlusOrMinusHalf
            (framework.twiceTotalAngularMomentumOfJTerm
              framework.hElevenHalf)
            (framework.orbitalAngularMomentumOfTerm framework.highestH) ∧
          JEqualsLPlusOrMinusHalf
              (framework.twiceTotalAngularMomentumOfJTerm
                framework.iThirteenHalf)
              (framework.orbitalAngularMomentumOfTerm framework.highestI)

/-- The completed-group edge bounds both physical branches of every
orbital in the completed oscillator prefix, not just a named energy value. -/
def CompletedOscillatorPrefixBoundAt (framework : ShellFramework T)
    (completedGroup : T.OscillatorGroup) : Prop :=
  ∀ group orbital,
    framework.oscillatorQuantumNumberOfGroup group ≤
      framework.oscillatorQuantumNumberOfGroup completedGroup →
    framework.orbitalTermOccursInGroupAt orbital group
      framework.anharmonicOrbitalScheme framework.nuclearShellRegime →
    (framework.centralFieldDoublet framework.spinOrbitScheme orbital).higherEnergy ≤
      framework.completedGroupUpperEnergyValueAt framework.spinOrbitScheme completedGroup ∧
    (0 < framework.orbitalAngularMomentumOfTerm orbital →
      (framework.centralFieldDoublet framework.spinOrbitScheme orbital).lowerEnergy ≤
        framework.completedGroupUpperEnergyValueAt framework.spinOrbitScheme completedGroup)

/-- Remove only the marked higher-j branch from the parent group. Other
orbitals, including an s level, still constrain its residual lower edge. -/
def ResidualParentGroupBoundAt (framework : ShellFramework T)
    (term : T.JTerm) (parentGroup : T.OscillatorGroup) : Prop :=
  ∀ orbital,
    framework.orbitalTermOccursInGroupAt orbital parentGroup
      framework.anharmonicOrbitalScheme framework.nuclearShellRegime →
    (orbital ≠ framework.parentOrbitalTermOf term →
      framework.residualGroupLowerEnergyValueAt framework.spinOrbitScheme parentGroup ≤
        (framework.centralFieldDoublet framework.spinOrbitScheme orbital).higherEnergy) ∧
    (0 < framework.orbitalAngularMomentumOfTerm orbital →
      framework.residualGroupLowerEnergyValueAt framework.spinOrbitScheme parentGroup ≤
        (framework.centralFieldDoublet framework.spinOrbitScheme orbital).lowerEnergy)

/-- The next group's marked high-j term must lie above the completed
predecessor while lying below the remaining levels of its own parent group. -/
def MarkedHighJEnergyBetweenGroupsAt
    (framework : ShellFramework T)
    (term : T.JTerm)
    (completedGroup parentGroup : T.OscillatorGroup) : Prop :=
  framework.completedGroupUpperEnergyValueAt
      framework.spinOrbitScheme completedGroup <
    framework.jTermEnergyValueAt framework.spinOrbitScheme term ∧
  framework.jTermEnergyValueAt framework.spinOrbitScheme term <
    framework.residualGroupLowerEnergyValueAt
      framework.spinOrbitScheme parentGroup ∧
  framework.residualGroupLowerEnergyValueAt framework.spinOrbitScheme parentGroup ≤
    (framework.centralFieldDoublet framework.spinOrbitScheme
      (framework.parentOrbitalTermOf term)).lowerEnergy ∧
  framework.CompletedOscillatorPrefixBoundAt completedGroup ∧
  framework.ResidualParentGroupBoundAt term parentGroup

theorem marked_term_is_below_every_other_parent_orbital
    (framework : ShellFramework T) (term : T.JTerm)
    (completedGroup parentGroup : T.OscillatorGroup)
    (placement : framework.MarkedHighJEnergyBetweenGroupsAt term completedGroup parentGroup)
    (orbital : T.OrbitalTerm)
    (occurs : framework.orbitalTermOccursInGroupAt orbital parentGroup
      framework.anharmonicOrbitalScheme framework.nuclearShellRegime)
    (other : orbital ≠ framework.parentOrbitalTermOf term) :
    framework.jTermEnergyValueAt framework.spinOrbitScheme term <
      (framework.centralFieldDoublet framework.spinOrbitScheme orbital).higherEnergy ∧
    (0 < framework.orbitalAngularMomentumOfTerm orbital →
      framework.jTermEnergyValueAt framework.spinOrbitScheme term <
        (framework.centralFieldDoublet framework.spinOrbitScheme orbital).lowerEnergy) := by
  obtain ⟨higher, lower⟩ := placement.2.2.2.2 orbital occurs
  exact ⟨lt_of_lt_of_le placement.2.1 (higher other),
    fun positive => lt_of_lt_of_le placement.2.1 (lower positive)⟩

theorem completed_prefix_orbitals_are_below_the_marked_term
    (framework : ShellFramework T) (term : T.JTerm)
    (completedGroup parentGroup group : T.OscillatorGroup)
    (placement : framework.MarkedHighJEnergyBetweenGroupsAt term completedGroup parentGroup)
    (orbital : T.OrbitalTerm)
    (earlier : framework.oscillatorQuantumNumberOfGroup group ≤
      framework.oscillatorQuantumNumberOfGroup completedGroup)
    (occurs : framework.orbitalTermOccursInGroupAt orbital group
      framework.anharmonicOrbitalScheme framework.nuclearShellRegime) :
    (framework.centralFieldDoublet framework.spinOrbitScheme orbital).higherEnergy <
      framework.jTermEnergyValueAt framework.spinOrbitScheme term ∧
    (0 < framework.orbitalAngularMomentumOfTerm orbital →
      (framework.centralFieldDoublet framework.spinOrbitScheme orbital).lowerEnergy <
        framework.jTermEnergyValueAt framework.spinOrbitScheme term) := by
  obtain ⟨higher, lower⟩ := placement.2.2.2.1 group orbital earlier occurs
  exact ⟨lt_of_le_of_lt higher placement.1,
    fun positive => lt_of_le_of_lt (lower positive) placement.1⟩

/-- The lower-j partner is among the residual parent-group states. Without
this bound, an assigned group edge could conceal a reversed doublet. -/
theorem regrouping_and_quantum_numbers_force_the_nuclear_coupling_sign
    (framework : ShellFramework T) (term : T.JTerm)
    (completedGroup parentGroup : T.OscillatorGroup)
    (positive : 0 < framework.orbitalAngularMomentumOfTerm
      (framework.parentOrbitalTermOf term))
    (higherJ : framework.twiceTotalAngularMomentumOfJTerm term =
      2 * framework.orbitalAngularMomentumOfTerm (framework.parentOrbitalTermOf term) + 1)
    (placement : framework.MarkedHighJEnergyBetweenGroupsAt term completedGroup parentGroup) :
    framework.spinOrbitCoefficientValueAt framework.spinOrbitScheme
      (framework.parentOrbitalTermOf term) < 0 := by
  have energy := framework.calibrated_high_j_term_has_the_computed_doublet_energy
    term (framework.parentOrbitalTermOf term) rfl higherJ
  have order := lt_of_lt_of_le placement.2.1 placement.2.2.1
  rw [energy] at order
  exact ((framework.centralFieldDoublet framework.spinOrbitScheme
    (framework.parentOrbitalTermOf term)).higher_j_is_lower_iff_negative_coupling positive).mp order

/-- Source p. 1766: the five marked terms are energetically inserted after
completed groups 2 through 6 and before the remaining levels of groups
3 through 7. -/
def SelectedMarkedHighJEnergyInequalitiesAt
    (framework : ShellFramework T) : Prop :=
  framework.MarkedHighJEnergyBetweenGroupsAt
      framework.dFiveHalf framework.secondGroup framework.thirdGroup ∧
    framework.MarkedHighJEnergyBetweenGroupsAt
        framework.fSevenHalf framework.thirdGroup framework.fourthGroup ∧
      framework.MarkedHighJEnergyBetweenGroupsAt
          framework.gNineHalf framework.fourthGroup framework.fifthGroup ∧
        framework.MarkedHighJEnergyBetweenGroupsAt
            framework.hElevenHalf framework.fifthGroup framework.sixthGroup ∧
          framework.MarkedHighJEnergyBetweenGroupsAt
            framework.iThirteenHalf framework.sixthGroup
              framework.seventhGroup

/-- Physical regrouping retains both the successor-group relation and the
strict energetic insertion; neither group labels nor a marked-level name
alone determines this ordering. -/
def MarkedHighJSuccessorGroupEnergyPlacementAt
    (framework : ShellFramework T)
    (term : T.JTerm)
    (completedGroup parentGroup : T.OscillatorGroup) : Prop :=
  framework.oscillatorQuantumNumberOfGroup completedGroup + 1 =
      framework.oscillatorQuantumNumberOfGroup parentGroup ∧
    framework.MarkedHighJEnergyBetweenGroupsAt
      term completedGroup parentGroup

def SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt
    (framework : ShellFramework T) : Prop :=
  framework.MarkedHighJSuccessorGroupEnergyPlacementAt
      framework.dFiveHalf framework.secondGroup framework.thirdGroup ∧
    framework.MarkedHighJSuccessorGroupEnergyPlacementAt
        framework.fSevenHalf framework.thirdGroup framework.fourthGroup ∧
      framework.MarkedHighJSuccessorGroupEnergyPlacementAt
          framework.gNineHalf framework.fourthGroup framework.fifthGroup ∧
        framework.MarkedHighJSuccessorGroupEnergyPlacementAt
            framework.hElevenHalf framework.fifthGroup framework.sixthGroup ∧
          framework.MarkedHighJSuccessorGroupEnergyPlacementAt
            framework.iThirteenHalf framework.sixthGroup
              framework.seventhGroup

/-- Table I prints oscillator groups r = 1 through 7. The seventh group is
needed to locate i_13/2, although the letter only prints complete oscillator
totals through r = 6. -/
def PrintedOscillatorGroupLabelsAt
    (framework : ShellFramework T) : Prop :=
  framework.oscillatorQuantumNumberOfGroup framework.firstGroup = 1 ∧
    framework.oscillatorQuantumNumberOfGroup framework.secondGroup = 2 ∧
      framework.oscillatorQuantumNumberOfGroup framework.thirdGroup = 3 ∧
        framework.oscillatorQuantumNumberOfGroup framework.fourthGroup = 4 ∧
          framework.oscillatorQuantumNumberOfGroup framework.fifthGroup = 5 ∧
            framework.oscillatorQuantumNumberOfGroup framework.sixthGroup = 6 ∧
              framework.oscillatorQuantumNumberOfGroup
                framework.seventhGroup = 7

def PrintedOscillatorGroupsCharacterizedAt
    (framework : ShellFramework T) : Prop :=
  framework.oscillatorGroupCharacterizedByQuantumNumberAt
      framework.firstGroup framework.isotropicOscillatorScheme
        framework.nuclearShellRegime ∧
    framework.oscillatorGroupCharacterizedByQuantumNumberAt
        framework.secondGroup framework.isotropicOscillatorScheme
          framework.nuclearShellRegime ∧
      framework.oscillatorGroupCharacterizedByQuantumNumberAt
          framework.thirdGroup framework.isotropicOscillatorScheme
            framework.nuclearShellRegime ∧
        framework.oscillatorGroupCharacterizedByQuantumNumberAt
            framework.fourthGroup framework.isotropicOscillatorScheme
              framework.nuclearShellRegime ∧
          framework.oscillatorGroupCharacterizedByQuantumNumberAt
              framework.fifthGroup framework.isotropicOscillatorScheme
                framework.nuclearShellRegime ∧
            framework.oscillatorGroupCharacterizedByQuantumNumberAt
                framework.sixthGroup framework.isotropicOscillatorScheme
                  framework.nuclearShellRegime ∧
              framework.oscillatorGroupCharacterizedByQuantumNumberAt
                framework.seventhGroup framework.isotropicOscillatorScheme
                  framework.nuclearShellRegime

/-- Column 2 of Table I: complete oscillator-group multiplicities through
r = 6. -/
def PrintedOscillatorMultiplicitiesAt
    (framework : ShellFramework T) : Prop :=
  framework.oscillatorMultiplicityCalculatedAt
      framework.firstGroup 2 framework.isotropicOscillatorScheme
        framework.nuclearShellRegime ∧
    framework.oscillatorMultiplicityCalculatedAt
        framework.secondGroup 6 framework.isotropicOscillatorScheme
          framework.nuclearShellRegime ∧
      framework.oscillatorMultiplicityCalculatedAt
          framework.thirdGroup 12 framework.isotropicOscillatorScheme
            framework.nuclearShellRegime ∧
        framework.oscillatorMultiplicityCalculatedAt
            framework.fourthGroup 20 framework.isotropicOscillatorScheme
              framework.nuclearShellRegime ∧
          framework.oscillatorMultiplicityCalculatedAt
              framework.fifthGroup 30 framework.isotropicOscillatorScheme
                framework.nuclearShellRegime ∧
            framework.oscillatorMultiplicityCalculatedAt
                framework.sixthGroup 42 framework.isotropicOscillatorScheme
                  framework.nuclearShellRegime

/-- Column 3 of Table I: sums of oscillator multiplicities through r = 6. -/
def PrintedCumulativeMultiplicitiesAt
    (framework : ShellFramework T) : Prop :=
  framework.cumulativeMultiplicityCalculatedAt
      framework.firstGroup 2 framework.isotropicOscillatorScheme
        framework.nuclearShellRegime ∧
    framework.cumulativeMultiplicityCalculatedAt
        framework.secondGroup 8 framework.isotropicOscillatorScheme
          framework.nuclearShellRegime ∧
      framework.cumulativeMultiplicityCalculatedAt
          framework.thirdGroup 20 framework.isotropicOscillatorScheme
            framework.nuclearShellRegime ∧
        framework.cumulativeMultiplicityCalculatedAt
            framework.fourthGroup 40 framework.isotropicOscillatorScheme
              framework.nuclearShellRegime ∧
          framework.cumulativeMultiplicityCalculatedAt
              framework.fifthGroup 70 framework.isotropicOscillatorScheme
                framework.nuclearShellRegime ∧
            framework.cumulativeMultiplicityCalculatedAt
                framework.sixthGroup 112 framework.isotropicOscillatorScheme
                  framework.nuclearShellRegime

/-- The printed oscillator table is kept as one paper-local calculation,
separate from the later anharmonic and spin-orbit reordering. -/
def OscillatorTableCalculation
    (framework : ShellFramework T) : Prop :=
  framework.PrintedOscillatorGroupLabelsAt ∧
    framework.PrintedOscillatorGroupsCharacterizedAt ∧
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt
          framework.isotropicOscillatorScheme framework.nuclearShellRegime ∧
        framework.PrintedOscillatorMultiplicitiesAt ∧
          framework.PrintedCumulativeMultiplicitiesAt

/-- The six spatial degeneracies are doubled by two nucleon spin states. -/
def PrintedSpatialOscillatorDegeneraciesAt
    (framework : ShellFramework T) : Prop :=
  framework.nucleonSpinStateMultiplicityValueAt framework.nucleons = 2 ∧
    framework.spatialOscillatorMultiplicityValueAt framework.firstGroup = 1 ∧
      framework.spatialOscillatorMultiplicityValueAt framework.secondGroup = 3 ∧
        framework.spatialOscillatorMultiplicityValueAt framework.thirdGroup = 6 ∧
          framework.spatialOscillatorMultiplicityValueAt framework.fourthGroup = 10 ∧
            framework.spatialOscillatorMultiplicityValueAt framework.fifthGroup = 15 ∧
              framework.spatialOscillatorMultiplicityValueAt framework.sixthGroup = 21

def PrintedZeroBasedOscillatorExcitationsAt
    (framework : ShellFramework T) : Prop :=
  framework.zeroBasedOscillatorExcitationNumber framework.firstGroup = 0 ∧
    framework.zeroBasedOscillatorExcitationNumber framework.secondGroup = 1 ∧
      framework.zeroBasedOscillatorExcitationNumber framework.thirdGroup = 2 ∧
        framework.zeroBasedOscillatorExcitationNumber framework.fourthGroup = 3 ∧
          framework.zeroBasedOscillatorExcitationNumber framework.fifthGroup = 4 ∧
            framework.zeroBasedOscillatorExcitationNumber framework.sixthGroup = 5 ∧
              framework.zeroBasedOscillatorExcitationNumber framework.seventhGroup = 6

def PrintedOscillatorGroupOccupanciesAt
    (framework : ShellFramework T) : Prop :=
  framework.oscillatorGroupMultiplicityValueAt framework.firstGroup = 2 ∧
    framework.oscillatorGroupMultiplicityValueAt framework.secondGroup = 6 ∧
      framework.oscillatorGroupMultiplicityValueAt framework.thirdGroup = 12 ∧
        framework.oscillatorGroupMultiplicityValueAt framework.fourthGroup = 20 ∧
          framework.oscillatorGroupMultiplicityValueAt framework.fifthGroup = 30 ∧
            framework.oscillatorGroupMultiplicityValueAt framework.sixthGroup = 42

def PrintedCumulativeOscillatorOccupanciesAt
    (framework : ShellFramework T) : Prop :=
  framework.cumulativeOscillatorMultiplicityValueAt framework.firstGroup = 2 ∧
    framework.cumulativeOscillatorMultiplicityValueAt framework.secondGroup = 8 ∧
      framework.cumulativeOscillatorMultiplicityValueAt framework.thirdGroup = 20 ∧
        framework.cumulativeOscillatorMultiplicityValueAt framework.fourthGroup = 40 ∧
          framework.cumulativeOscillatorMultiplicityValueAt framework.fifthGroup = 70 ∧
            framework.cumulativeOscillatorMultiplicityValueAt framework.sixthGroup = 112

def SelectedCumulativePredecessorAdditionAt
    (framework : ShellFramework T)
    (group : T.OscillatorGroup) : Prop :=
  1 < framework.oscillatorQuantumNumberOfGroup group ∧
    framework.oscillatorQuantumNumberOfGroup
          (framework.oscillatorPredecessorGroupAt group) + 1 =
        framework.oscillatorQuantumNumberOfGroup group ∧
      framework.cumulativeOscillatorMultiplicityValueAt
          (framework.oscillatorPredecessorGroupAt group) +
        framework.oscillatorGroupMultiplicityValueAt group =
          framework.cumulativeOscillatorMultiplicityValueAt group

def PrintedCumulativeSuccessorAdditionsAt
    (framework : ShellFramework T) : Prop :=
  framework.SelectedCumulativePredecessorAdditionAt framework.secondGroup ∧
    framework.SelectedCumulativePredecessorAdditionAt framework.thirdGroup ∧
      framework.SelectedCumulativePredecessorAdditionAt framework.fourthGroup ∧
        framework.SelectedCumulativePredecessorAdditionAt framework.fifthGroup ∧
          framework.SelectedCumulativePredecessorAdditionAt framework.sixthGroup

def SelectedMarkedJTermCapacityAt
    (framework : ShellFramework T)
    (term : T.JTerm) (capacity : Nat) : Prop :=
  framework.jTermMultiplicityValueAt term = capacity ∧
    capacity = framework.twiceTotalAngularMomentumOfJTerm term + 1

def PrintedMarkedJTermCapacityFormulaeAt
    (framework : ShellFramework T) : Prop :=
  framework.SelectedMarkedJTermCapacityAt framework.dFiveHalf 6 ∧
    framework.SelectedMarkedJTermCapacityAt framework.fSevenHalf 8 ∧
      framework.SelectedMarkedJTermCapacityAt framework.gNineHalf 10 ∧
        framework.SelectedMarkedJTermCapacityAt framework.hElevenHalf 12 ∧
          framework.SelectedMarkedJTermCapacityAt framework.iThirteenHalf 14

theorem oscillator_table_retains_spin_doubled_spatial_degeneracies
    (framework : ShellFramework T)
    (table : framework.OscillatorTableCalculation) :
    framework.PrintedSpatialOscillatorDegeneraciesAt := by
  obtain ⟨first, second, third, fourth, fifth, sixth⟩ := table.2.2.2.1
  have firstCount :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      first
  have secondCount :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      second
  have thirdCount :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      third
  have fourthCount :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      fourth
  have fifthCount :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      fifth
  have sixthCount :=
    framework.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
      sixth
  exact
    ⟨firstCount.1, by omega, by omega, by omega, by omega, by omega,
      by omega⟩

/-- The printed `r = 1` shell contains the unique physical `(0, 0, 0)` state. -/
theorem oscillator_table_ground_state_has_zero_physical_cartesian_occupations
    (framework : ShellFramework T)
    (table : framework.OscillatorTableCalculation)
    {state : T.OscillatorState}
    (occurs : framework.oscillatorStateOccursInGroupAt
      state framework.firstGroup framework.isotropicOscillatorScheme
        framework.nuclearShellRegime) :
    (framework.physicalCartesianOccupationsOfState state).first = 0 ∧
      (framework.physicalCartesianOccupationsOfState state).second = 0 ∧
        (framework.physicalCartesianOccupationsOfState state).third = 0 ∧
          (framework.oscillatorCoordinatesOfState state).first +
              (framework.oscillatorCoordinatesOfState state).second +
              (framework.oscillatorCoordinatesOfState state).third = 1 ∧
            (framework.physicalCartesianOccupationStatesAt
              framework.firstGroup).card = 1 := by
  have characterization := table.2.2.1
  have source := characterization.2.1 framework.firstGroup state occurs
  have physical := characterization.2.2.1 framework.firstGroup state occurs
  have firstLabel := table.1.1
  have counting :=
    framework.physical_spatial_degeneracy_counts_actual_cartesian_occupation_triples
      characterization framework.firstGroup
  have spatial :=
    (framework.oscillator_table_retains_spin_doubled_spatial_degeneracies
      table).2.1
  simp only [OscillatorQuantumNumberIsCoordinateSum] at source
  simp only [PhysicalCartesianExcitationIsOccupationSum,
    zeroBasedOscillatorExcitationNumber, firstLabel] at physical
  omega

theorem oscillator_table_retains_zero_based_excitation_indices
    (framework : ShellFramework T)
    (table : framework.OscillatorTableCalculation) :
    framework.PrintedZeroBasedOscillatorExcitationsAt := by
  obtain ⟨first, second, third, fourth, fifth, sixth, seventh⟩ := table.1
  simp [PrintedZeroBasedOscillatorExcitationsAt,
    zeroBasedOscillatorExcitationNumber, first, second, third, fourth,
    fifth, sixth, seventh]

theorem oscillator_table_retains_actual_group_occupancies
    (framework : ShellFramework T)
    (table : framework.OscillatorTableCalculation) :
    framework.PrintedOscillatorGroupOccupanciesAt := by
  obtain ⟨first, second, third, fourth, fifth, sixth⟩ := table.2.2.2.1
  exact
    ⟨(framework
        |>.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
          first).2.2.2,
      (framework
        |>.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
          second).2.2.2,
      (framework
        |>.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
          third).2.2.2,
      (framework
        |>.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
          fourth).2.2.2,
      (framework
        |>.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
          fifth).2.2.2,
      (framework
        |>.oscillator_group_multiplicity_derives_spin_doubled_spatial_degeneracy
          sixth).2.2.2⟩

theorem oscillator_table_retains_actual_cumulative_occupancies
    (framework : ShellFramework T)
    (table : framework.OscillatorTableCalculation) :
    framework.PrintedCumulativeOscillatorOccupanciesAt := by
  obtain ⟨first, second, third, fourth, fifth, sixth⟩ := table.2.2.2.2
  exact
    ⟨(framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
        first).1,
      (framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
        second).1,
      (framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
        third).1,
      (framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
        fourth).1,
      (framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
        fifth).1,
      (framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
        sixth).1⟩

theorem cumulative_formula_realizes_predecessor_group_addition
    (framework : ShellFramework T)
    {group : T.OscillatorGroup} {multiplicity : Nat}
    {scheme : T.LevelScheme} {regime : T.Regime}
    (calculation : framework.cumulativeMultiplicityCalculatedAt
      group multiplicity scheme regime)
    (noninitial : 1 < framework.oscillatorQuantumNumberOfGroup group) :
    framework.SelectedCumulativePredecessorAdditionAt group := by
  have retained :=
    framework.cumulative_occupancy_retains_closed_form_and_predecessor_addition
      calculation
  have predecessor := retained.2.2 noninitial
  exact ⟨noninitial, predecessor.1, predecessor.2.trans retained.1.symm⟩

theorem oscillator_table_retains_successive_cumulative_occupancy_addition
    (framework : ShellFramework T)
    (table : framework.OscillatorTableCalculation) :
    framework.PrintedCumulativeSuccessorAdditionsAt := by
  obtain ⟨_firstLabel, secondLabel, thirdLabel, fourthLabel, fifthLabel,
      sixthLabel, _seventhLabel⟩ := table.1
  obtain ⟨_first, second, third, fourth, fifth, sixth⟩ := table.2.2.2.2
  exact
    ⟨framework.cumulative_formula_realizes_predecessor_group_addition
        second (by omega),
      framework.cumulative_formula_realizes_predecessor_group_addition
        third (by omega),
      framework.cumulative_formula_realizes_predecessor_group_addition
        fourth (by omega),
      framework.cumulative_formula_realizes_predecessor_group_addition
        fifth (by omega),
      framework.cumulative_formula_realizes_predecessor_group_addition
        sixth (by omega)⟩

def LevelClassificationSetup (framework : ShellFramework T) : Prop :=
  framework.nuclearShellDescriptionValidAt
      framework.nucleons framework.nuclearShellRegime ∧
    framework.independentLastNucleonDescriptionAt
        framework.nucleons framework.nuclearShellRegime ∧
      framework.isotropicOscillatorApproximationAt
          framework.isotropicOscillatorScheme framework.nucleons
            framework.nuclearShellRegime

def OscillatorAndSpinOrbitCalculation
    (framework : ShellFramework T) : Prop :=
  framework.LevelClassificationSetup →
    framework.OscillatorTableCalculation →
      framework.isotropicAnharmonicitySplitsGroupByOrbitalMomentumAt
            framework.isotropicOscillatorScheme
              framework.anharmonicOrbitalScheme
                framework.nuclearShellRegime ∧
          framework.orbitalAngularMomentumParityOpposesOscillatorQuantumNumberAt
              framework.anharmonicOrbitalScheme
                framework.nuclearShellRegime ∧
            framework.MarkedOrbitalTermsOccurInGroupsAt
                framework.anharmonicOrbitalScheme
                  framework.nuclearShellRegime ∧
              framework.MarkedOrbitalAngularMomentaAt ∧
                framework.MarkedHigherJQuantumNumbersAt ∧
                  framework.yukawaSpinOrbitInteractionUsedAt
                      framework.nucleons framework.spinOrbitScheme
                        framework.nuclearShellRegime ∧
                    framework.orbitalTermSplitIntoJPartnersAt
                        framework.anharmonicOrbitalScheme
                          framework.spinOrbitScheme
                          framework.nucleons framework.nuclearShellRegime ∧
                      framework.jTermComesFromOrbitalTermAt
                          framework.dFiveHalf framework.highestD
                            framework.spinOrbitScheme
                              framework.nuclearShellRegime ∧
                        framework.jTermComesFromOrbitalTermAt
                            framework.fSevenHalf framework.highestF
                              framework.spinOrbitScheme
                                framework.nuclearShellRegime ∧
                          framework.jTermComesFromOrbitalTermAt
                              framework.gNineHalf framework.highestG
                                framework.spinOrbitScheme
                                  framework.nuclearShellRegime ∧
                            framework.jTermComesFromOrbitalTermAt
                                framework.hElevenHalf framework.highestH
                                  framework.spinOrbitScheme
                                    framework.nuclearShellRegime ∧
                              framework.jTermComesFromOrbitalTermAt
                                  framework.iThirteenHalf framework.highestI
                                    framework.spinOrbitScheme
                                      framework.nuclearShellRegime ∧
                                framework.jTermMultiplicityCalculatedAt
                                    framework.dFiveHalf 6
                                      framework.spinOrbitScheme
                                      framework.nuclearShellRegime ∧
                                  framework.jTermMultiplicityCalculatedAt
                                      framework.fSevenHalf 8
                                        framework.spinOrbitScheme
                                        framework.nuclearShellRegime ∧
                                    framework.jTermMultiplicityCalculatedAt
                                        framework.gNineHalf 10
                                          framework.spinOrbitScheme
                                          framework.nuclearShellRegime ∧
                                      framework.jTermMultiplicityCalculatedAt
                                          framework.hElevenHalf 12
                                            framework.spinOrbitScheme
                                            framework.nuclearShellRegime ∧
                                        framework.jTermMultiplicityCalculatedAt
                                        framework.iThirteenHalf 14
                                          framework.spinOrbitScheme
                                            framework.nuclearShellRegime

def EstablishedLevelClassification
    (framework : ShellFramework T) : Prop :=
  framework.LevelClassificationSetup ∧
    framework.OscillatorTableCalculation ∧
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt
          framework.isotropicOscillatorScheme framework.nuclearShellRegime ∧
        framework.isotropicAnharmonicitySplitsGroupByOrbitalMomentumAt
          framework.isotropicOscillatorScheme
            framework.anharmonicOrbitalScheme framework.nuclearShellRegime ∧
        framework.orbitalAngularMomentumParityOpposesOscillatorQuantumNumberAt
            framework.anharmonicOrbitalScheme framework.nuclearShellRegime ∧
          framework.MarkedOrbitalTermsOccurInGroupsAt
              framework.anharmonicOrbitalScheme
                framework.nuclearShellRegime ∧
            framework.MarkedOrbitalAngularMomentaAt ∧
              framework.MarkedHigherJQuantumNumbersAt ∧
                framework.yukawaSpinOrbitInteractionUsedAt
                    framework.nucleons framework.spinOrbitScheme
                      framework.nuclearShellRegime ∧
                  framework.orbitalTermSplitIntoJPartnersAt
                      framework.anharmonicOrbitalScheme framework.spinOrbitScheme
                        framework.nucleons framework.nuclearShellRegime ∧
                    framework.jTermComesFromOrbitalTermAt
                        framework.dFiveHalf framework.highestD
                          framework.spinOrbitScheme framework.nuclearShellRegime ∧
                      framework.jTermComesFromOrbitalTermAt
                          framework.fSevenHalf framework.highestF
                            framework.spinOrbitScheme framework.nuclearShellRegime ∧
                        framework.jTermComesFromOrbitalTermAt
                            framework.gNineHalf framework.highestG
                              framework.spinOrbitScheme
                                framework.nuclearShellRegime ∧
                          framework.jTermComesFromOrbitalTermAt
                              framework.hElevenHalf framework.highestH
                                framework.spinOrbitScheme
                                  framework.nuclearShellRegime ∧
                            framework.jTermComesFromOrbitalTermAt
                                framework.iThirteenHalf framework.highestI
                                  framework.spinOrbitScheme
                                    framework.nuclearShellRegime ∧
                              framework.jTermMultiplicityCalculatedAt
                                  framework.dFiveHalf 6 framework.spinOrbitScheme
                                    framework.nuclearShellRegime ∧
                                framework.jTermMultiplicityCalculatedAt
                                    framework.fSevenHalf 8 framework.spinOrbitScheme
                                      framework.nuclearShellRegime ∧
                                  framework.jTermMultiplicityCalculatedAt
                                      framework.gNineHalf 10 framework.spinOrbitScheme
                                        framework.nuclearShellRegime ∧
                                    framework.jTermMultiplicityCalculatedAt
                                        framework.hElevenHalf 12 framework.spinOrbitScheme
                                          framework.nuclearShellRegime ∧
                                      framework.jTermMultiplicityCalculatedAt
                                          framework.iThirteenHalf 14
                                            framework.spinOrbitScheme
                                              framework.nuclearShellRegime

theorem oscillator_anharmonicity_and_spin_orbit_split_classify_levels
    (framework : ShellFramework T)
    (setup : framework.LevelClassificationSetup)
    (table : framework.OscillatorTableCalculation)
    (calculation : framework.OscillatorAndSpinOrbitCalculation) :
    framework.EstablishedLevelClassification := by
  rcases calculation setup table with
    ⟨anharmonic, parity,
      markedOccurrences, orbitalMomenta, jQuantumNumbers, yukawa, partners,
      dFromL, fFromL, gFromL, hFromL, iFromL,
      dMultiplicity, fMultiplicity, gMultiplicity, hMultiplicity,
      iMultiplicity⟩
  have coordinateSum :
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt
        framework.isotropicOscillatorScheme framework.nuclearShellRegime :=
    table.2.2.1
  exact
    ⟨setup, table, coordinateSum, anharmonic, parity,
      markedOccurrences, orbitalMomenta, jQuantumNumbers, yukawa, partners,
      dFromL, fFromL, gFromL, hFromL, iFromL,
      dMultiplicity, fMultiplicity, gMultiplicity,
      hMultiplicity, iMultiplicity⟩

theorem classified_levels_retain_the_printed_oscillator_table
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.OscillatorTableCalculation :=
  classification.2.1

theorem classified_levels_retain_spin_doubled_oscillator_counting
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.PrintedSpatialOscillatorDegeneraciesAt ∧
      framework.PrintedOscillatorGroupOccupanciesAt ∧
        framework.PrintedCumulativeOscillatorOccupanciesAt ∧
          framework.PrintedCumulativeSuccessorAdditionsAt := by
  have table := framework.classified_levels_retain_the_printed_oscillator_table
    classification
  exact
    ⟨framework.oscillator_table_retains_spin_doubled_spatial_degeneracies table,
      framework.oscillator_table_retains_actual_group_occupancies table,
      framework.oscillator_table_retains_actual_cumulative_occupancies table,
      framework.oscillator_table_retains_successive_cumulative_occupancy_addition
        table⟩

theorem classified_levels_retain_marked_two_j_plus_one_capacities
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.PrintedMarkedJTermCapacityFormulaeAt := by
  rcases classification with
    ⟨_setup, _table, _coordinateSum, _anharmonic, _parity,
      _markedOccurrences, _orbitalMomenta, _jQuantumNumbers,
      _yukawa, _partners,
      _dFromOrbital, _fFromOrbital, _gFromOrbital,
      _hFromOrbital, _iFromOrbital,
      dMultiplicity, fMultiplicity, gMultiplicity,
      hMultiplicity, iMultiplicity⟩
  exact
    ⟨framework.spin_orbit_term_capacity_is_twice_j_plus_one dMultiplicity,
      framework.spin_orbit_term_capacity_is_twice_j_plus_one fMultiplicity,
      framework.spin_orbit_term_capacity_is_twice_j_plus_one gMultiplicity,
      framework.spin_orbit_term_capacity_is_twice_j_plus_one hMultiplicity,
      framework.spin_orbit_term_capacity_is_twice_j_plus_one iMultiplicity⟩

theorem classified_levels_retain_nonvacuous_three_coordinate_quantum_number_rule
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.OscillatorLevelsCharacterizedByCoordinateSumAt
      framework.isotropicOscillatorScheme framework.nuclearShellRegime := by
  rcases classification with ⟨_setup, _table, coordinateSum, _rest⟩
  exact coordinateSum

theorem classified_levels_retain_physical_cartesian_occupation_spectrum
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.PhysicalCartesianOccupationSpectrumAt
      framework.isotropicOscillatorScheme framework.nuclearShellRegime :=
  (framework
    |>.classified_levels_retain_nonvacuous_three_coordinate_quantum_number_rule
      classification).2.2

theorem coordinate_sum_characterization_supplies_a_state_witness_for_every_group
    (framework : ShellFramework T)
    (characterization :
      framework.OscillatorLevelsCharacterizedByCoordinateSumAt
        framework.isotropicOscillatorScheme framework.nuclearShellRegime) :
    ∀ group, ∃ state,
      framework.oscillatorStateOccursInGroupAt
          state group framework.isotropicOscillatorScheme
            framework.nuclearShellRegime ∧
        OscillatorQuantumNumberIsCoordinateSum
          (framework.oscillatorQuantumNumberOfGroup group)
          (framework.oscillatorCoordinatesOfState state) := by
  intro group
  rcases characterization.1 group with ⟨state, occurs⟩
  exact ⟨state, occurs, characterization.2.1 group state occurs⟩

theorem classified_levels_retain_the_opposite_r_l_parity_rule
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.orbitalAngularMomentumParityOpposesOscillatorQuantumNumberAt
      framework.anharmonicOrbitalScheme framework.nuclearShellRegime :=
  classification.2.2.2.2.1

theorem classified_levels_retain_zero_based_excitation_indices_and_orbital_parity
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.PrintedZeroBasedOscillatorExcitationsAt ∧
      framework.OrbitalParityMatchesZeroBasedExcitationAt
        framework.anharmonicOrbitalScheme framework.nuclearShellRegime := by
  exact
    ⟨framework.oscillator_table_retains_zero_based_excitation_indices
        (framework.classified_levels_retain_the_printed_oscillator_table
          classification),
      framework.opposite_source_shell_parity_matches_zero_based_excitation_parity
        (framework.classified_levels_retain_the_opposite_r_l_parity_rule
          classification)⟩

theorem classified_levels_retain_orbital_to_j_provenance
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.jTermComesFromOrbitalTermAt
        framework.dFiveHalf framework.highestD
          framework.spinOrbitScheme framework.nuclearShellRegime ∧
      framework.jTermComesFromOrbitalTermAt
          framework.fSevenHalf framework.highestF
            framework.spinOrbitScheme framework.nuclearShellRegime ∧
        framework.jTermComesFromOrbitalTermAt
            framework.gNineHalf framework.highestG
              framework.spinOrbitScheme framework.nuclearShellRegime ∧
          framework.jTermComesFromOrbitalTermAt
              framework.hElevenHalf framework.highestH
                framework.spinOrbitScheme framework.nuclearShellRegime ∧
            framework.jTermComesFromOrbitalTermAt
                framework.iThirteenHalf framework.highestI
                  framework.spinOrbitScheme framework.nuclearShellRegime := by
  rcases classification with
    ⟨_setup, _table, _coordinateSum, _anharmonic, _parity,
      _markedOccurrences, _orbitalMomenta, _jQuantumNumbers,
      _yukawa, _partners,
      dFromOrbital, fFromOrbital, gFromOrbital,
      hFromOrbital, iFromOrbital,
      _dMultiplicity, _fMultiplicity, _gMultiplicity,
      _hMultiplicity, _iMultiplicity⟩
  exact
    ⟨dFromOrbital, fFromOrbital, gFromOrbital,
      hFromOrbital, iFromOrbital⟩

theorem marked_high_j_quantum_numbers_realize_j_equals_l_plus_half
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    framework.MarkedHigherJTermsSatisfySpinOrbitRuleAt := by
  rcases classification with
    ⟨_setup, _table, _coordinateSum, _anharmonic, _parity,
      _markedOccurrences, orbitalMomenta, jQuantumNumbers,
      _yukawa, _partners,
      _dFromOrbital, _fFromOrbital, _gFromOrbital,
      _hFromOrbital, _iFromOrbital,
      _dMultiplicity, _fMultiplicity, _gMultiplicity,
      _hMultiplicity, _iMultiplicity⟩
  rcases orbitalMomenta with ⟨dL, fL, gL, hL, iL⟩
  rcases jQuantumNumbers with ⟨dJ, fJ, gJ, hJ, iJ⟩
  simp [MarkedHigherJTermsSatisfySpinOrbitRuleAt,
    JEqualsLPlusOrMinusHalf, SpinHalfOrbitalPartnerRule,
    dL, fL, gL, hL, iL,
    dJ, fJ, gJ, hJ, iJ]

theorem marked_orbital_terms_realize_the_opposite_r_l_parity_rule
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification) :
    OppositeParity
        (framework.oscillatorQuantumNumberOfGroup framework.thirdGroup)
        (framework.orbitalAngularMomentumOfTerm framework.highestD) ∧
      OppositeParity
          (framework.oscillatorQuantumNumberOfGroup framework.fourthGroup)
          (framework.orbitalAngularMomentumOfTerm framework.highestF) ∧
        OppositeParity
            (framework.oscillatorQuantumNumberOfGroup framework.fifthGroup)
            (framework.orbitalAngularMomentumOfTerm framework.highestG) ∧
          OppositeParity
              (framework.oscillatorQuantumNumberOfGroup framework.sixthGroup)
              (framework.orbitalAngularMomentumOfTerm framework.highestH) ∧
            OppositeParity
                (framework.oscillatorQuantumNumberOfGroup
                  framework.seventhGroup)
                (framework.orbitalAngularMomentumOfTerm
                  framework.highestI) := by
  rcases classification with
    ⟨_setup, _table, _coordinateSum, _anharmonic, parity,
      markedOccurrences, _orbitalMomenta, _jQuantumNumbers,
      _yukawa, _partners,
      _dFromOrbital, _fFromOrbital, _gFromOrbital,
      _hFromOrbital, _iFromOrbital,
      _dMultiplicity, _fMultiplicity, _gMultiplicity,
      _hMultiplicity, _iMultiplicity⟩
  rcases markedOccurrences with
    ⟨dOccurs, fOccurs, gOccurs, hOccurs, iOccurs⟩
  exact
    ⟨parity framework.thirdGroup framework.highestD dOccurs,
      parity framework.fourthGroup framework.highestF fOccurs,
        parity framework.fifthGroup framework.highestG gOccurs,
          parity framework.sixthGroup framework.highestH hOccurs,
            parity framework.seventhGroup framework.highestI iOccurs⟩

/-- A displayed magic closure is not only a shell label: Table I supplies a
completed-group total, the marked high-j term supplies its multiplicity, the
closed arithmetic equality fixes the printed number, and the physical filling
rule identifies that sum as a closed shell. -/
def ClosedShellCountFromTableAt
    (framework : ShellFramework T)
    (completedGroup : T.OscillatorGroup)
    (highestJ : T.JTerm)
    (cumulativeMultiplicity highestJMultiplicity closure : Nat) : Prop :=
  framework.cumulativeMultiplicityCalculatedAt
      completedGroup cumulativeMultiplicity framework.isotropicOscillatorScheme
        framework.nuclearShellRegime ∧
    framework.jTermMultiplicityCalculatedAt
        highestJ highestJMultiplicity framework.spinOrbitScheme
          framework.nuclearShellRegime ∧
      cumulativeMultiplicity + highestJMultiplicity = closure ∧
        framework.completedGroupPlusNextHighestJClosesShellAt
          completedGroup highestJ closure framework.spinOrbitScheme
            framework.nuclearShellRegime

/-- The five arithmetic rows actually used by the letter's magic-number
argument: 8+6=14, 20+8=28, 40+10=50, 70+12=82, and 112+14=126. -/
def ExplicitMagicClosureCounts
    (framework : ShellFramework T) : Prop :=
  framework.ClosedShellCountFromTableAt
      framework.secondGroup framework.dFiveHalf 8 6 14 ∧
    framework.ClosedShellCountFromTableAt
        framework.thirdGroup framework.fSevenHalf 20 8 28 ∧
      framework.ClosedShellCountFromTableAt
          framework.fourthGroup framework.gNineHalf 40 10 50 ∧
        framework.ClosedShellCountFromTableAt
            framework.fifthGroup framework.hElevenHalf 70 12 82 ∧
          framework.ClosedShellCountFromTableAt
              framework.sixthGroup framework.iThirteenHalf 112 14 126

/-- The paper's phrase "follow at once" is retained as an explicit assembly
bridge from the five closed-shell counts to the displayed five-number
pattern. The pattern is therefore a conclusion of the count route, not a
second untracked premise. -/
def ExplicitMagicClosureCountsAssembleDisplayedPatternAt
    (framework : ShellFramework T) : Prop :=
  framework.ExplicitMagicClosureCounts →
    framework.displayedMagicPatternCalculatedAt
      framework.spinOrbitScheme hjsDisplayedMagicClosures
        framework.nuclearShellRegime

theorem five_closed_shell_counts_assemble_displayed_magic_pattern
    (framework : ShellFramework T)
    (counts : framework.ExplicitMagicClosureCounts)
    (assembly :
      framework.ExplicitMagicClosureCountsAssembleDisplayedPatternAt) :
    framework.displayedMagicPatternCalculatedAt
      framework.spinOrbitScheme hjsDisplayedMagicClosures
        framework.nuclearShellRegime :=
  assembly counts

/-- The shared Mayer/HJS interface uses only the four higher closures. For
HJS they are a literal projection of the paper's displayed five-number
pattern, not an additional source-level calculation. -/
def ProjectedCommonHigherClosurePatternAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (pattern : Finset Nat)
    (regime : T.Regime) : Prop :=
  framework.displayedMagicPatternCalculatedAt
      scheme hjsDisplayedMagicClosures regime ∧
    hjsDisplayedMagicClosures.erase 14 = pattern

def MagicClosureCalculation (framework : ShellFramework T) : Prop :=
  framework.EstablishedLevelClassification →
    framework.highestJTermMarkedlySeparatedAt
        framework.dFiveHalf framework.thirdGroup framework.spinOrbitScheme
          framework.nuclearShellRegime ∧
      framework.highestJTermMarkedlySeparatedAt
          framework.fSevenHalf framework.fourthGroup framework.spinOrbitScheme
            framework.nuclearShellRegime ∧
        framework.highestJTermMarkedlySeparatedAt
            framework.gNineHalf framework.fifthGroup framework.spinOrbitScheme
              framework.nuclearShellRegime ∧
          framework.highestJTermMarkedlySeparatedAt
              framework.hElevenHalf framework.sixthGroup
                framework.spinOrbitScheme framework.nuclearShellRegime ∧
            framework.highestJTermMarkedlySeparatedAt
                framework.iThirteenHalf framework.seventhGroup
                  framework.spinOrbitScheme framework.nuclearShellRegime ∧
              framework.completedGroupPlusNextHighestJClosesShellAt
                  framework.secondGroup framework.dFiveHalf 14
                    framework.spinOrbitScheme framework.nuclearShellRegime ∧
                framework.completedGroupPlusNextHighestJClosesShellAt
                    framework.thirdGroup framework.fSevenHalf 28
                      framework.spinOrbitScheme framework.nuclearShellRegime ∧
                  framework.completedGroupPlusNextHighestJClosesShellAt
                      framework.fourthGroup framework.gNineHalf 50
                        framework.spinOrbitScheme framework.nuclearShellRegime ∧
                    framework.completedGroupPlusNextHighestJClosesShellAt
                        framework.fifthGroup framework.hElevenHalf 82
                          framework.spinOrbitScheme framework.nuclearShellRegime ∧
                      framework.completedGroupPlusNextHighestJClosesShellAt
                          framework.sixthGroup framework.iThirteenHalf 126
                            framework.spinOrbitScheme framework.nuclearShellRegime ∧
                        framework.ExplicitMagicClosureCountsAssembleDisplayedPatternAt ∧
                          framework.SelectedMarkedHighJEnergyInequalitiesAt

/-- The printed oscillator labels and the imported energy inequalities
derive all five actual next-group-to-completed-group placements. -/
theorem marked_high_j_energy_inequalities_derive_successive_shell_regrouping
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification)
    (calculation : framework.MagicClosureCalculation) :
    framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt := by
  have labels := (framework.classified_levels_retain_the_printed_oscillator_table
    classification).1
  rcases labels with
    ⟨_firstGroup, secondGroup, thirdGroup, fourthGroup,
      fifthGroup, sixthGroup, seventhGroup⟩
  rcases calculation classification with
    ⟨_dSeparated, _fSeparated, _gSeparated, _hSeparated, _iSeparated,
      _closure14, _closure28, _closure50, _closure82, _closure126,
      _assembly, energyInequalities⟩
  rcases energyInequalities with
    ⟨dEnergy, fEnergy, gEnergy, hEnergy, iEnergy⟩
  exact
    ⟨⟨by omega, dEnergy⟩, ⟨by omega, fEnergy⟩,
      ⟨by omega, gEnergy⟩, ⟨by omega, hEnergy⟩,
      ⟨by omega, iEnergy⟩⟩

def EstablishedMagicClosures (framework : ShellFramework T) : Prop :=
  framework.EstablishedLevelClassification ∧
    framework.highestJTermMarkedlySeparatedAt
        framework.dFiveHalf framework.thirdGroup framework.spinOrbitScheme
          framework.nuclearShellRegime ∧
      framework.highestJTermMarkedlySeparatedAt
          framework.fSevenHalf framework.fourthGroup framework.spinOrbitScheme
            framework.nuclearShellRegime ∧
        framework.highestJTermMarkedlySeparatedAt
            framework.gNineHalf framework.fifthGroup framework.spinOrbitScheme
              framework.nuclearShellRegime ∧
          framework.highestJTermMarkedlySeparatedAt
              framework.hElevenHalf framework.sixthGroup
                framework.spinOrbitScheme framework.nuclearShellRegime ∧
            framework.highestJTermMarkedlySeparatedAt
                framework.iThirteenHalf framework.seventhGroup
                  framework.spinOrbitScheme framework.nuclearShellRegime ∧
              framework.ExplicitMagicClosureCounts ∧
                framework.displayedMagicPatternCalculatedAt
                  framework.spinOrbitScheme hjsDisplayedMagicClosures
                    framework.nuclearShellRegime ∧
                framework.ProjectedCommonHigherClosurePatternAt
                  framework.spinOrbitScheme commonHigherMagicClosures
                    framework.nuclearShellRegime ∧
                  framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt

theorem established_shell_closure_exhibits_actual_spin_orbit_spectra
    (framework : ShellFramework T) (closure : framework.EstablishedMagicClosures) :
    (framework.centralFieldDoublet framework.spinOrbitScheme framework.highestD).NonvacuousSpinOrbitDoublet ∧
      (framework.centralFieldDoublet framework.spinOrbitScheme framework.highestF).NonvacuousSpinOrbitDoublet ∧
        (framework.centralFieldDoublet framework.spinOrbitScheme framework.highestG).NonvacuousSpinOrbitDoublet ∧
          (framework.centralFieldDoublet framework.spinOrbitScheme framework.highestH).NonvacuousSpinOrbitDoublet ∧
            (framework.centralFieldDoublet framework.spinOrbitScheme framework.highestI).NonvacuousSpinOrbitDoublet := by
  rcases closure.1 with
    ⟨_, _, _, _, _, _, _, _, _, partners, _, _, _, _, _, _, _, _, _, _⟩
  rcases partners with ⟨_, _, _, _, dSplit, fSplit, gSplit, hSplit, iSplit⟩
  exact
    ⟨framework.physical_splitting_exhibits_nonvacuous_interaction_spectrum _ _ dSplit,
      framework.physical_splitting_exhibits_nonvacuous_interaction_spectrum _ _ fSplit,
      framework.physical_splitting_exhibits_nonvacuous_interaction_spectrum _ _ gSplit,
      framework.physical_splitting_exhibits_nonvacuous_interaction_spectrum _ _ hSplit,
      framework.physical_splitting_exhibits_nonvacuous_interaction_spectrum _ _ iSplit⟩

theorem established_shell_closure_requires_negative_spin_orbit_coefficients
    (framework : ShellFramework T) (closure : framework.EstablishedMagicClosures) :
    framework.spinOrbitCoefficientValueAt framework.spinOrbitScheme framework.highestD < 0 ∧
      framework.spinOrbitCoefficientValueAt framework.spinOrbitScheme framework.highestF < 0 ∧
        framework.spinOrbitCoefficientValueAt framework.spinOrbitScheme framework.highestG < 0 ∧
          framework.spinOrbitCoefficientValueAt framework.spinOrbitScheme framework.highestH < 0 ∧
            framework.spinOrbitCoefficientValueAt framework.spinOrbitScheme framework.highestI < 0 := by
  rcases closure with ⟨classification, _, _, _, _, _, _, _, _, placements⟩
  rcases classification with
    ⟨_, _, _, _, _, _, momenta, jValues, _, partners,
      dParent, fParent, gParent, hParent, iParent, _, _, _, _, _⟩
  rcases momenta with ⟨dL, fL, gL, hL, iL⟩
  rcases jValues with ⟨dJ, fJ, gJ, hJ, iJ⟩
  rcases partners with ⟨_, _, _, _, dSplit, fSplit, gSplit, hSplit, iSplit⟩
  rcases placements with ⟨dPlacement, fPlacement, gPlacement, hPlacement, iPlacement⟩
  have dSign := framework.regrouping_and_quantum_numbers_force_the_nuclear_coupling_sign
    framework.dFiveHalf framework.secondGroup framework.thirdGroup
    (by simpa [dParent.1] using dSplit.1) (by simp [dParent.1, dL, dJ]) dPlacement.2
  have fSign := framework.regrouping_and_quantum_numbers_force_the_nuclear_coupling_sign
    framework.fSevenHalf framework.thirdGroup framework.fourthGroup
    (by simpa [fParent.1] using fSplit.1) (by simp [fParent.1, fL, fJ]) fPlacement.2
  have gSign := framework.regrouping_and_quantum_numbers_force_the_nuclear_coupling_sign
    framework.gNineHalf framework.fourthGroup framework.fifthGroup
    (by simpa [gParent.1] using gSplit.1) (by simp [gParent.1, gL, gJ]) gPlacement.2
  have hSign := framework.regrouping_and_quantum_numbers_force_the_nuclear_coupling_sign
    framework.hElevenHalf framework.fifthGroup framework.sixthGroup
    (by simpa [hParent.1] using hSplit.1) (by simp [hParent.1, hL, hJ]) hPlacement.2
  have iSign := framework.regrouping_and_quantum_numbers_force_the_nuclear_coupling_sign
    framework.iThirteenHalf framework.sixthGroup framework.seventhGroup
    (by simpa [iParent.1] using iSplit.1) (by simp [iParent.1, iL, iJ]) iPlacement.2
  simpa only [dParent.1, fParent.1, gParent.1, hParent.1, iParent.1] using
    And.intro dSign (And.intro fSign (And.intro gSign (And.intro hSign iSign)))

theorem table_totals_and_high_j_multiplicities_fix_magic_closure_arithmetic
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification)
    (closure14 :
      framework.completedGroupPlusNextHighestJClosesShellAt
        framework.secondGroup framework.dFiveHalf 14
          framework.spinOrbitScheme framework.nuclearShellRegime)
    (closure28 :
      framework.completedGroupPlusNextHighestJClosesShellAt
        framework.thirdGroup framework.fSevenHalf 28
          framework.spinOrbitScheme framework.nuclearShellRegime)
    (closure50 :
      framework.completedGroupPlusNextHighestJClosesShellAt
        framework.fourthGroup framework.gNineHalf 50
          framework.spinOrbitScheme framework.nuclearShellRegime)
    (closure82 :
      framework.completedGroupPlusNextHighestJClosesShellAt
        framework.fifthGroup framework.hElevenHalf 82
          framework.spinOrbitScheme framework.nuclearShellRegime)
    (closure126 :
      framework.completedGroupPlusNextHighestJClosesShellAt
        framework.sixthGroup framework.iThirteenHalf 126
          framework.spinOrbitScheme framework.nuclearShellRegime) :
    framework.ExplicitMagicClosureCounts := by
  rcases classification with
    ⟨_setup, table, _coordinateSum, _anharmonic, _parity,
      _markedOccurrences, _orbitalMomenta, _jQuantumNumbers,
      _yukawa, _partners,
      _dFromOrbital, _fFromOrbital, _gFromOrbital,
      _hFromOrbital, _iFromOrbital,
      dMultiplicity, fMultiplicity, gMultiplicity, hMultiplicity,
      iMultiplicity⟩
  rcases table with
    ⟨_labels, _groups, _coordinateSum,
      _oscillatorMultiplicities, cumulatives⟩
  rcases cumulatives with
    ⟨_cumulative2, cumulative8, cumulative20, cumulative40,
      cumulative70, cumulative112⟩
  exact
    ⟨⟨cumulative8, dMultiplicity, by decide, closure14⟩,
      ⟨cumulative20, fMultiplicity, by decide, closure28⟩,
        ⟨cumulative40, gMultiplicity, by decide, closure50⟩,
          ⟨cumulative70, hMultiplicity, by decide, closure82⟩,
            ⟨cumulative112, iMultiplicity, by decide, closure126⟩⟩

theorem marked_high_j_splitting_and_filling_yield_magic_numbers
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification)
    (energyPlacement :
      framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt)
    (calculation : framework.MagicClosureCalculation) :
    framework.EstablishedMagicClosures := by
  rcases calculation classification with
    ⟨dSeparated, fSeparated, gSeparated, hSeparated, iSeparated,
      closure14, closure28, closure50, closure82, closure126,
      assembly, _energyInequalities⟩
  have explicitCounts :=
    framework.table_totals_and_high_j_multiplicities_fix_magic_closure_arithmetic
      classification closure14 closure28 closure50 closure82 closure126
  have displayed :=
    framework.five_closed_shell_counts_assemble_displayed_magic_pattern
      explicitCounts assembly
  have projected :
      framework.ProjectedCommonHigherClosurePatternAt
        framework.spinOrbitScheme commonHigherMagicClosures
          framework.nuclearShellRegime :=
    ⟨displayed, by decide⟩
  exact
    ⟨classification, dSeparated, fSeparated, gSeparated,
      hSeparated, iSeparated, explicitCounts, displayed,
      projected, energyPlacement⟩

theorem displayed_magic_pattern_projects_common_higher_closures
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures) :
    framework.ProjectedCommonHigherClosurePatternAt
      framework.spinOrbitScheme commonHigherMagicClosures
        framework.nuclearShellRegime :=
  closures.2.2.2.2.2.2.2.2.1

theorem established_magic_closures_retain_physical_successor_energy_placement
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures) :
    framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt :=
  closures.2.2.2.2.2.2.2.2.2

theorem established_magic_closures_retain_complete_oscillator_counting_physics
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures) :
    framework.PrintedSpatialOscillatorDegeneraciesAt ∧
      framework.PrintedOscillatorGroupOccupanciesAt ∧
        framework.PrintedCumulativeOscillatorOccupanciesAt ∧
          framework.PrintedCumulativeSuccessorAdditionsAt ∧
            framework.PrintedMarkedJTermCapacityFormulaeAt := by
  have counting :=
    framework.classified_levels_retain_spin_doubled_oscillator_counting
      closures.1
  exact
    ⟨counting.1, counting.2.1, counting.2.2.1, counting.2.2.2,
      framework.classified_levels_retain_marked_two_j_plus_one_capacities
        closures.1⟩

theorem established_magic_closures_retain_physical_cartesian_occupation_spectrum
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures) :
    framework.PhysicalCartesianOccupationSpectrumAt
      framework.isotropicOscillatorScheme framework.nuclearShellRegime :=
  framework.classified_levels_retain_physical_cartesian_occupation_spectrum
    closures.1

theorem established_magic_closures_retain_zero_based_excitation_indexing
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures) :
    framework.PrintedZeroBasedOscillatorExcitationsAt ∧
      framework.OrbitalParityMatchesZeroBasedExcitationAt
        framework.anharmonicOrbitalScheme framework.nuclearShellRegime :=
  framework
    |>.classified_levels_retain_zero_based_excitation_indices_and_orbital_parity
      closures.1

def EmpiricalAndScopeAssessment (framework : ShellFramework T) : Prop :=
  framework.EstablishedMagicClosures →
    framework.enhancedStabilityObservedAt
        framework.shellStabilityData commonHigherMagicClosures
          framework.nuclearShellRegime ∧
      framework.oddMassSpinsAndMomentsAgreeWithClassificationAt
          framework.oddMassSpinMomentData framework.spinOrbitScheme
            framework.nuclearShellRegime ∧
        framework.calculatedClosuresMatchObservedAt
            commonHigherMagicClosures commonHigherMagicClosures
              framework.shellStabilityData framework.nuclearShellRegime ∧
          framework.spinOrbitClassificationAccountsForObservedMagicNumbersAt
              framework.spinOrbitScheme commonHigherMagicClosures
                commonHigherMagicClosures framework.shellStabilityData
                  framework.nuclearShellRegime ∧
            framework.nuclearForceRangeNotNotablySmallerThanRadiusAt
                framework.nuclearShellRegime ∧
              framework.anharmonicOscillatorPreferredToPotentialWellAt
                  framework.anharmonicOrbitalScheme
                    framework.nuclearShellRegime ∧
                framework.detailedAccountDeferredAt
                    framework.nuclearShellRegime

def CompleteScopedResult (framework : ShellFramework T) : Prop :=
  framework.EstablishedMagicClosures ∧
    framework.enhancedStabilityObservedAt
        framework.shellStabilityData commonHigherMagicClosures
          framework.nuclearShellRegime ∧
      framework.oddMassSpinsAndMomentsAgreeWithClassificationAt
          framework.oddMassSpinMomentData framework.spinOrbitScheme
            framework.nuclearShellRegime ∧
        framework.calculatedClosuresMatchObservedAt
            commonHigherMagicClosures commonHigherMagicClosures
              framework.shellStabilityData framework.nuclearShellRegime ∧
          framework.spinOrbitClassificationAccountsForObservedMagicNumbersAt
              framework.spinOrbitScheme commonHigherMagicClosures
                commonHigherMagicClosures framework.shellStabilityData
                  framework.nuclearShellRegime ∧
            framework.nuclearForceRangeNotNotablySmallerThanRadiusAt
                framework.nuclearShellRegime ∧
              framework.anharmonicOscillatorPreferredToPotentialWellAt
                  framework.anharmonicOrbitalScheme
                    framework.nuclearShellRegime ∧
                framework.detailedAccountDeferredAt
                    framework.nuclearShellRegime

theorem magic_number_calculation_supports_a_qualified_shell_classification
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (assessment : framework.EmpiricalAndScopeAssessment) :
    framework.CompleteScopedResult := by
  exact ⟨closures, assessment closures⟩

theorem qualified_assessment_accounts_for_observed_magic_numbers
    (framework : ShellFramework T)
    (complete : framework.CompleteScopedResult) :
    framework.spinOrbitClassificationAccountsForObservedMagicNumbersAt
      framework.spinOrbitScheme commonHigherMagicClosures
        commonHigherMagicClosures framework.shellStabilityData
          framework.nuclearShellRegime :=
  complete.2.2.2.2.1

/-!
## Structural-explanation adapter

The original letter says that the magic-number pattern follows from the
oscillator classification plus particularly marked high-j splitting. The
adapter therefore explains the calculated pattern inside the selected shell
model. Empirical agreement and an exact many-body derivation remain separate.
-/

def StructuralMagicNumberPremises
    (framework : ShellFramework T)
    (scheme : T.LevelScheme) (regime : T.Regime) : Prop :=
  scheme = framework.spinOrbitScheme ∧
    regime = framework.nuclearShellRegime ∧
      framework.LevelClassificationSetup ∧
        framework.OscillatorTableCalculation ∧
          framework.OscillatorLevelsCharacterizedByCoordinateSumAt
              framework.isotropicOscillatorScheme regime ∧
            framework.isotropicAnharmonicitySplitsGroupByOrbitalMomentumAt
                framework.isotropicOscillatorScheme
                  framework.anharmonicOrbitalScheme regime ∧
              framework.orbitalAngularMomentumParityOpposesOscillatorQuantumNumberAt
                  framework.anharmonicOrbitalScheme regime ∧
                framework.MarkedOrbitalTermsOccurInGroupsAt
                    framework.anharmonicOrbitalScheme regime ∧
                  framework.MarkedOrbitalAngularMomentaAt ∧
                    framework.MarkedHigherJQuantumNumbersAt ∧
                      framework.MarkedHigherJTermsSatisfySpinOrbitRuleAt ∧
                        framework.yukawaSpinOrbitInteractionUsedAt
                            framework.nucleons scheme regime ∧
                          framework.orbitalTermSplitIntoJPartnersAt
                              framework.anharmonicOrbitalScheme scheme
                                framework.nucleons regime ∧
                            framework.jTermComesFromOrbitalTermAt
                                framework.dFiveHalf framework.highestD scheme regime ∧
                              framework.jTermComesFromOrbitalTermAt
                                  framework.fSevenHalf framework.highestF scheme regime ∧
                                framework.jTermComesFromOrbitalTermAt
                                    framework.gNineHalf framework.highestG scheme regime ∧
                                  framework.jTermComesFromOrbitalTermAt
                                      framework.hElevenHalf framework.highestH
                                        scheme regime ∧
                                    framework.jTermComesFromOrbitalTermAt
                                        framework.iThirteenHalf framework.highestI
                                          scheme regime ∧
                                      framework.jTermMultiplicityCalculatedAt
                                          framework.dFiveHalf 6 scheme regime ∧
                                        framework.jTermMultiplicityCalculatedAt
                                            framework.fSevenHalf 8 scheme regime ∧
                                          framework.jTermMultiplicityCalculatedAt
                                              framework.gNineHalf 10 scheme regime ∧
                                            framework.jTermMultiplicityCalculatedAt
                                                framework.hElevenHalf 12 scheme regime ∧
                                              framework.jTermMultiplicityCalculatedAt
                                                  framework.iThirteenHalf 14
                                                    scheme regime ∧
                                                framework.highestJTermMarkedlySeparatedAt
                                                    framework.dFiveHalf
                                                      framework.thirdGroup
                                                      scheme regime ∧
                                                  framework.highestJTermMarkedlySeparatedAt
                                                      framework.fSevenHalf
                                                        framework.fourthGroup
                                                        scheme regime ∧
                                                    framework.highestJTermMarkedlySeparatedAt
                                                        framework.gNineHalf
                                                          framework.fifthGroup
                                                          scheme regime ∧
                                                      framework.highestJTermMarkedlySeparatedAt
                                                          framework.hElevenHalf
                                                            framework.sixthGroup
                                                            scheme regime ∧
                                                        framework.highestJTermMarkedlySeparatedAt
                                                            framework.iThirteenHalf
                                                              framework.seventhGroup
                                                              scheme regime ∧
                                                          framework.ExplicitMagicClosureCounts ∧
                                                            framework.ExplicitMagicClosureCountsAssembleDisplayedPatternAt ∧
                                                              framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt

def toStructuralMagicNumberExplanationContext
    (framework : ShellFramework T) :
    StructuralExplanationContext
      T.LevelScheme HJSStructuralConstraint (Finset Nat) T.Regime where
  satisfies := fun scheme constraint regime =>
    constraint = .oscillatorAnharmonicMarkedHighJFilling ∧
      framework.StructuralMagicNumberPremises scheme regime
  phenomenonObtains :=
    framework.displayedMagicPatternCalculatedAt

theorem established_level_classification_and_marked_high_j_filling_realize_structural_magic_number_explanation
    (framework : ShellFramework T)
    (classification : framework.EstablishedLevelClassification)
    (closureCalculation : framework.MagicClosureCalculation) :
    framework.toStructuralMagicNumberExplanationContext
      |>.StructurallyExplains
        framework.spinOrbitScheme hjsDisplayedMagicClosures
          framework.nuclearShellRegime := by
  rcases classification with
    ⟨setup, table, coordinateSum, anharmonic, parity,
      markedOccurrences, orbitalMomenta, jQuantumNumbers, yukawa, partners,
      dFromOrbital, fFromOrbital, gFromOrbital, hFromOrbital,
      iFromOrbital, dMultiplicity, fMultiplicity, gMultiplicity,
      hMultiplicity, iMultiplicity⟩
  have retainedClassification : framework.EstablishedLevelClassification :=
    ⟨setup, table, coordinateSum, anharmonic, parity,
      markedOccurrences, orbitalMomenta, jQuantumNumbers, yukawa, partners,
      dFromOrbital, fFromOrbital, gFromOrbital, hFromOrbital,
      iFromOrbital,
      dMultiplicity, fMultiplicity, gMultiplicity, hMultiplicity,
      iMultiplicity⟩
  have spinOrbitRule :=
    framework.marked_high_j_quantum_numbers_realize_j_equals_l_plus_half
      retainedClassification
  have retainedCoordinateSum :=
    framework.classified_levels_retain_nonvacuous_three_coordinate_quantum_number_rule
      retainedClassification
  have energyPlacement :=
    framework.marked_high_j_energy_inequalities_derive_successive_shell_regrouping
      retainedClassification closureCalculation
  rcases closureCalculation retainedClassification with
    ⟨dSeparated, fSeparated, gSeparated, hSeparated, iSeparated,
      closure14, closure28, closure50, closure82, closure126,
      assembly, _energyInequalities⟩
  have explicitCounts :=
    framework.table_totals_and_high_j_multiplicities_fix_magic_closure_arithmetic
      retainedClassification closure14 closure28 closure50 closure82
        closure126
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      framework.toStructuralMagicNumberExplanationContext
        framework.spinOrbitScheme
          .oscillatorAnharmonicMarkedHighJFilling
            hjsDisplayedMagicClosures framework.nuclearShellRegime
  · exact
      ⟨rfl, rfl, rfl, setup, table, retainedCoordinateSum,
        anharmonic, parity, markedOccurrences, orbitalMomenta,
          jQuantumNumbers, spinOrbitRule, yukawa, partners,
          dFromOrbital, fFromOrbital, gFromOrbital, hFromOrbital,
            iFromOrbital, dMultiplicity, fMultiplicity, gMultiplicity,
              hMultiplicity, iMultiplicity, dSeparated, fSeparated,
                gSeparated, hSeparated, iSeparated, explicitCounts,
                  assembly, energyPlacement⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨_constraint, selectedScheme, _selectedRegime,
        candidateSetup, candidateTable, _candidateCoordinateSum,
          candidateAnharmonic, candidateParity,
            candidateMarkedOccurrences, candidateOrbitalMomenta,
              candidateJQuantumNumbers, _candidateSpinOrbitRule,
                candidateYukawa, candidatePartners,
            _dFromOrbital, _fFromOrbital, _gFromOrbital,
              _hFromOrbital, _iFromOrbital, candidateDMultiplicity,
                candidateFMultiplicity, candidateGMultiplicity,
                  candidateHMultiplicity, candidateIMultiplicity,
                    _dSeparated, _fSeparated, _gSeparated,
                      _hSeparated, _iSeparated, candidateExplicitCounts,
                        candidateAssembly, _candidateEnergyPlacement⟩
    subst candidate
    exact
      framework.five_closed_shell_counts_assemble_displayed_magic_pattern
        candidateExplicitCounts candidateAssembly

theorem marked_high_j_filling_realizes_structural_magic_number_explanation
    (framework : ShellFramework T)
    (setup : framework.LevelClassificationSetup)
    (table : framework.OscillatorTableCalculation)
    (classificationCalculation :
      framework.OscillatorAndSpinOrbitCalculation)
    (closureCalculation : framework.MagicClosureCalculation) :
    framework.toStructuralMagicNumberExplanationContext
      |>.StructurallyExplains
        framework.spinOrbitScheme hjsDisplayedMagicClosures
          framework.nuclearShellRegime := by
  exact
    framework
      |>.established_level_classification_and_marked_high_j_filling_realize_structural_magic_number_explanation
        (framework
          |>.oscillator_anharmonicity_and_spin_orbit_split_classify_levels
            setup table classificationCalculation)
        closureCalculation

theorem structural_magic_number_explanation_entails_displayed_pattern
    (framework : ShellFramework T)
    (explanation :
      framework.toStructuralMagicNumberExplanationContext
        |>.StructurallyExplains
          framework.spinOrbitScheme hjsDisplayedMagicClosures
            framework.nuclearShellRegime) :
    framework.displayedMagicPatternCalculatedAt
      framework.spinOrbitScheme hjsDisplayedMagicClosures
        framework.nuclearShellRegime :=
  structural_explanation_entails_explained_phenomenon
    framework.toStructuralMagicNumberExplanationContext
      framework.spinOrbitScheme hjsDisplayedMagicClosures
        framework.nuclearShellRegime explanation

theorem structural_calculation_and_empirical_assessment_yield_qualified_shell_result
    (framework : ShellFramework T)
    (setup : framework.LevelClassificationSetup)
    (table : framework.OscillatorTableCalculation)
    (classificationCalculation :
      framework.OscillatorAndSpinOrbitCalculation)
    (closureCalculation : framework.MagicClosureCalculation)
    (assessment : framework.EmpiricalAndScopeAssessment) :
    framework.CompleteScopedResult := by
  have explanation :=
    framework.marked_high_j_filling_realizes_structural_magic_number_explanation
      setup table classificationCalculation closureCalculation
  have displayed :=
    framework.structural_magic_number_explanation_entails_displayed_pattern
      explanation
  have classification :=
    framework.oscillator_anharmonicity_and_spin_orbit_split_classify_levels
      setup table classificationCalculation
  rcases closureCalculation classification with
    ⟨dSeparated, fSeparated, gSeparated, hSeparated, iSeparated,
      closure14, closure28, closure50, closure82, closure126,
        _assembly, _energyInequalities⟩
  have explicitCounts :=
    framework.table_totals_and_high_j_multiplicities_fix_magic_closure_arithmetic
      classification closure14 closure28 closure50 closure82 closure126
  have projected :
      framework.ProjectedCommonHigherClosurePatternAt
        framework.spinOrbitScheme commonHigherMagicClosures
          framework.nuclearShellRegime :=
    ⟨displayed, by decide⟩
  have closures : framework.EstablishedMagicClosures :=
    ⟨classification, dSeparated, fSeparated, gSeparated, hSeparated,
      iSeparated, explicitCounts, displayed, projected,
      framework.marked_high_j_energy_inequalities_derive_successive_shell_regrouping
        classification closureCalculation⟩
  exact
    framework.magic_number_calculation_supports_a_qualified_shell_classification
      closures assessment

def toSpinOrbitShellClosureContext
    (framework : ShellFramework T) :
    SpinOrbitShellClosureContext
      T.NucleonSpecies T.LevelScheme (Finset Nat) T.Regime where
  selectedSpecies := framework.nucleons
  selectedCentralScheme := framework.anharmonicOrbitalScheme
  selectedSpinOrbitScheme := framework.spinOrbitScheme
  selectedCalculatedClosurePattern := commonHigherMagicClosures
  selectedObservedClosurePattern := commonHigherMagicClosures
  selectedRegime := framework.nuclearShellRegime
  validity.validAt := framework.nuclearShellDescriptionValidAt
  independentParticleShellDescriptionAt :=
    framework.independentLastNucleonDescriptionAt
  centralFieldLevelSchemeAt :=
    fun scheme species regime =>
      framework.isotropicOscillatorApproximationAt
          framework.isotropicOscillatorScheme species regime ∧
        framework.isotropicAnharmonicitySplitsGroupByOrbitalMomentumAt
          framework.isotropicOscillatorScheme scheme regime
  observedEnhancedStabilityPatternAt :=
    fun pattern _species regime =>
      framework.enhancedStabilityObservedAt
        framework.shellStabilityData pattern regime
  spinOrbitCouplingIncludedAt :=
    fun scheme species regime =>
      framework.yukawaSpinOrbitInteractionUsedAt species scheme regime
  spinOrbitPartnersSplitAt :=
    fun central split species regime =>
      framework.orbitalTermSplitIntoJPartnersAt
          central split species regime ∧
        framework.MarkedHigherJTermsSatisfySpinOrbitRuleAt
  higherJPartnersReorderedIntoPrecedingShellAt :=
    fun central split species regime =>
      framework.orbitalTermSplitIntoJPartnersAt
          central split species regime ∧
        framework.highestJTermMarkedlySeparatedAt
            framework.fSevenHalf framework.fourthGroup split regime ∧
          framework.highestJTermMarkedlySeparatedAt
              framework.gNineHalf framework.fifthGroup split regime ∧
            framework.highestJTermMarkedlySeparatedAt
                framework.hElevenHalf framework.sixthGroup split regime ∧
              framework.highestJTermMarkedlySeparatedAt
                  framework.iThirteenHalf framework.seventhGroup split regime ∧
                framework.completedGroupPlusNextHighestJClosesShellAt
                    framework.thirdGroup framework.fSevenHalf 28
                      split regime ∧
                  framework.completedGroupPlusNextHighestJClosesShellAt
                      framework.fourthGroup framework.gNineHalf 50
                        split regime ∧
                    framework.completedGroupPlusNextHighestJClosesShellAt
                        framework.fifthGroup framework.hElevenHalf 82
                          split regime ∧
                      framework.completedGroupPlusNextHighestJClosesShellAt
                        framework.sixthGroup framework.iThirteenHalf 126
                          split regime ∧
                        framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt
  splitLevelMultiplicitiesCalculatedAt :=
    fun scheme _species regime =>
      framework.jTermMultiplicityCalculatedAt
          framework.fSevenHalf 8 scheme regime ∧
        framework.jTermMultiplicityCalculatedAt
            framework.gNineHalf 10 scheme regime ∧
          framework.jTermMultiplicityCalculatedAt
              framework.hElevenHalf 12 scheme regime ∧
            framework.jTermMultiplicityCalculatedAt
              framework.iThirteenHalf 14 scheme regime
  shellFillingCalculatedAt :=
    fun scheme pattern _species regime =>
      scheme = framework.spinOrbitScheme ∧
        framework.ExplicitMagicClosureCounts ∧
          framework.ProjectedCommonHigherClosurePatternAt
            scheme pattern regime
  calculatedClosurePatternAt :=
    fun pattern _species regime =>
      framework.ProjectedCommonHigherClosurePatternAt
        framework.spinOrbitScheme pattern regime
  calculatedPatternMatchesObservedAt :=
    fun calculatedPattern observedPattern _species regime =>
      framework.calculatedClosuresMatchObservedAt
        calculatedPattern observedPattern framework.shellStabilityData regime
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun _central split calculatedPattern observedPattern _species regime =>
      framework.spinOrbitClassificationAccountsForObservedMagicNumbersAt
        split calculatedPattern observedPattern
          framework.shellStabilityData regime

def spinOrbitShellClosureModel
    (framework : ShellFramework T) :
    SpinOrbitShellClosureModel
      T.NucleonSpecies T.LevelScheme (Finset Nat) T.Regime :=
  framework.toSpinOrbitShellClosureContext.selectedModel

theorem spin_orbit_shell_closure_model_retains_paper_semantics
    (framework : ShellFramework T) :
    framework.toSpinOrbitShellClosureContext
      |>.SelectedSpinOrbitShellClosureSemanticsAt
        framework.spinOrbitShellClosureModel :=
  rfl

theorem hjs_inputs_realize_selected_spin_orbit_shell_closure_setup
    (framework : ShellFramework T)
    (setup : framework.spinOrbitShellClosureModel.ShellModelSetup) :
    framework.toSpinOrbitShellClosureContext
      |>.SelectedSpinOrbitShellClosureSetupAt
        framework.spinOrbitShellClosureModel :=
  ⟨framework.spin_orbit_shell_closure_model_retains_paper_semantics, setup⟩

def toSpinOrbitShellClosureInterpretation
    (framework : ShellFramework T) :
    SpinOrbitShellClosureInterpretation
      HJSShellTheory HJSShellWorld T.NucleonSpecies
        T.LevelScheme (Finset Nat) T.Regime where
  theoryUsesShellClosureModel theory model :=
    model = framework.spinOrbitShellClosureModel ∧
      framework.theoryUsesSelectedShellModelAt
        theory model.species model.centralScheme model.spinOrbitScheme
          model.calculatedClosurePattern model.observedClosurePattern
            model.regime
  shellClosureModelRepresentsWorld model world :=
    model = framework.spinOrbitShellClosureModel ∧
      framework.selectedShellModelRepresentsWorldAt
        model.species model.centralScheme model.spinOrbitScheme
          model.calculatedClosurePattern model.observedClosurePattern
            model.regime world
  theoryClaim theory model claim :=
    framework.theoryAcceptsSharedClaimAt
      theory model.species model.centralScheme model.spinOrbitScheme
        model.calculatedClosurePattern model.observedClosurePattern
          model.regime claim
  physicalClaim world model claim :=
    framework.worldRealizesSharedClaimAt
      world model.species model.centralScheme model.spinOrbitScheme
        model.calculatedClosurePattern model.observedClosurePattern
          model.regime claim

theorem established_magic_closures_make_shared_route_applicable
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (complete : framework.CompleteScopedResult) :
    framework.toSpinOrbitShellClosureContext
      |>.SpinOrbitShellClosureRouteApplicableAt
        framework.spinOrbitShellClosureModel := by
  let model := framework.spinOrbitShellClosureModel
  rcases closures with
    ⟨classification, _dSeparated, fSeparated, gSeparated, hSeparated,
      iSeparated, explicitCounts, _displayed, projected, energyPlacement⟩
  have spinOrbitRule :=
    framework.marked_high_j_quantum_numbers_realize_j_equals_l_plus_half
      classification
  have retainedExplicitCounts := explicitCounts
  rcases explicitCounts with
    ⟨_count14, count28, count50, count82, count126⟩
  rcases count28 with ⟨_cumulative20, _fMultiplicity, _sum28, closure28⟩
  rcases count50 with ⟨_cumulative40, _gMultiplicity, _sum50, closure50⟩
  rcases count82 with ⟨_cumulative70, _hMultiplicity, _sum82, closure82⟩
  rcases count126 with
    ⟨_cumulative112, _iMultiplicity, _sum126, closure126⟩
  rcases classification with
    ⟨setup, _table, _coordinateSum, anharmonic, _parity,
      _markedOccurrences, _orbitalMomenta, _jQuantumNumbers,
      yukawa, partners,
      _dFromOrbital, _fFromOrbital, _gFromOrbital,
      _hFromOrbital, _iFromOrbital,
      _dMultiplicity, fMultiplicity, gMultiplicity,
      hMultiplicity, iMultiplicity⟩
  have sharedSetup : model.ShellModelSetup :=
    ⟨setup.1, setup.2.1, ⟨setup.2.2, anharmonic⟩⟩
  have selectedSetup :=
    framework.hjs_inputs_realize_selected_spin_orbit_shell_closure_setup
      sharedSetup
  have observed :
      model.observedEnhancedStabilityPatternAt
        model.observedClosurePattern model.species model.regime :=
    complete.2.1
  have higherJReordered :
      model.higherJPartnersReorderedIntoPrecedingShellAt
        model.centralScheme model.spinOrbitScheme model.species
          model.regime :=
    ⟨partners, fSeparated, gSeparated, hSeparated, iSeparated,
      closure28, closure50, closure82, closure126, energyPlacement⟩
  have partnersWithRule :
      model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme model.species
          model.regime :=
    ⟨partners, spinOrbitRule⟩
  have multiplicities :
      model.splitLevelMultiplicitiesCalculatedAt
        model.spinOrbitScheme model.species model.regime :=
    ⟨fMultiplicity, gMultiplicity, hMultiplicity, iMultiplicity⟩
  have filling :
      model.shellFillingCalculatedAt
        model.spinOrbitScheme model.calculatedClosurePattern
          model.species model.regime :=
    ⟨rfl, retainedExplicitCounts, projected⟩
  have identified :
      model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime :=
    projected
  have matchesObservation :
      model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime :=
    complete.2.2.2.1
  have explains :
      model.spinOrbitSplittingAccountsForObservedClosuresAt
        model.centralScheme model.spinOrbitScheme
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime :=
    framework.qualified_assessment_accounts_for_observed_magic_numbers
      complete
  exact
    ⟨selectedSetup.1, selectedSetup.2, observed,
      fun _ => ⟨yukawa, partnersWithRule, higherJReordered⟩,
      fun _ _ _ => ⟨multiplicities, filling, identified⟩,
      fun _ _ => matchesObservation,
      fun _ _ _ => explains⟩

/--
The original letter's source route is not identified with the shared closure
output. It requires the oscillator setup and table, the anharmonic and
spin-orbit classification calculation, the marked-high-j filling calculation,
and the separate empirical and scope assessment.
-/
def hjsSpinOrbitClosureDerivationObtains
    (framework : ShellFramework T) :
    HJSSpinOrbitClosureDerivation → Prop
  | .oscillatorMarkedHighJClosureAndAssessment =>
      framework.LevelClassificationSetup ∧
        framework.OscillatorTableCalculation ∧
          framework.OscillatorAndSpinOrbitCalculation ∧
            framework.MagicClosureCalculation ∧
              framework.EmpiricalAndScopeAssessment

/--
Journal p. 1766: the oscillator table and anharmonic orbital classification
are followed by spin-orbit partner splitting, marked high-j separation,
multiplicity/filling arithmetic, and a qualified empirical assessment. These
inputs execute the shared route to give the ordinary structural explanation
without requiring paper provenance or an established shared endpoint.
-/
theorem hjs_source_inputs_realize_structural_spin_orbit_closure_explanation
    (framework : ShellFramework T)
    (setup : framework.LevelClassificationSetup)
    (table : framework.OscillatorTableCalculation)
    (classificationCalculation :
      framework.OscillatorAndSpinOrbitCalculation)
    (closureCalculation : framework.MagicClosureCalculation)
    (assessment : framework.EmpiricalAndScopeAssessment) :
    framework.toSpinOrbitShellClosureContext
      |>.DirectStructuralSpinOrbitShellClosureExplanationAt
        framework.spinOrbitShellClosureModel := by
  have classification :=
    framework.oscillator_anharmonicity_and_spin_orbit_split_classify_levels
      setup table classificationCalculation
  have closures :=
    framework.marked_high_j_splitting_and_filling_yield_magic_numbers
      classification
        (framework.marked_high_j_energy_inequalities_derive_successive_shell_regrouping
          classification closureCalculation)
        closureCalculation
  have complete :=
    framework.magic_number_calculation_supports_a_qualified_shell_classification
      closures assessment
  have applicable :=
    framework.established_magic_closures_make_shared_route_applicable
      closures complete
  exact
    framework.toSpinOrbitShellClosureContext
      |>.applicable_route_realizes_structural_spin_orbit_shell_closure_explanation
        applicable

/--
The typed Haxel-Jensen-Suess oscillator-table, high-j splitting, filling, and
assessment derivation refines the ordinary explanation without identifying it
with Mayer's square-well route.
-/
theorem
    hjs_source_inputs_realize_source_structural_spin_orbit_closure_explanation
    (framework : ShellFramework T)
    (setup : framework.LevelClassificationSetup)
    (table : framework.OscillatorTableCalculation)
    (classificationCalculation :
      framework.OscillatorAndSpinOrbitCalculation)
    (closureCalculation : framework.MagicClosureCalculation)
    (assessment : framework.EmpiricalAndScopeAssessment) :
    framework.toSpinOrbitShellClosureContext
      |>.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
        framework.spinOrbitShellClosureModel
          .oscillatorMarkedHighJClosureAndAssessment
            framework.hjsSpinOrbitClosureDerivationObtains := by
  have classification :=
    framework.oscillator_anharmonicity_and_spin_orbit_split_classify_levels
      setup table classificationCalculation
  have closures :=
    framework.marked_high_j_splitting_and_filling_yield_magic_numbers
      classification
        (framework.marked_high_j_energy_inequalities_derive_successive_shell_regrouping
          classification closureCalculation)
        closureCalculation
  have complete :=
    framework.magic_number_calculation_supports_a_qualified_shell_classification
      closures assessment
  have applicable :=
    framework.established_magic_closures_make_shared_route_applicable
      closures complete
  exact
    SpinOrbitShellClosureContext.source_derivation_and_applicable_route_realize_source_structural_spin_orbit_shell_closure_explanation
        framework.toSpinOrbitShellClosureContext
          HJSSpinOrbitClosureDerivation.oscillatorMarkedHighJClosureAndAssessment
            framework.hjsSpinOrbitClosureDerivationObtains
              ⟨setup, table, classificationCalculation, closureCalculation,
                assessment⟩ applicable

theorem established_magic_closures_establish_shared_spin_orbit_closure
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (complete : framework.CompleteScopedResult) :
    framework.toSpinOrbitShellClosureContext
      |>.EstablishedSpinOrbitShellClosureAt
        framework.spinOrbitShellClosureModel := by
  apply
    SpinOrbitShellClosureContext.applicable_route_establishes_spin_orbit_shell_closure
      framework.toSpinOrbitShellClosureContext
  exact
    framework.established_magic_closures_make_shared_route_applicable
      closures complete

/--
Primary-source anchor: journal p. 1766 first classifies oscillator and
anharmonically split orbital groups, then applies Yukawa spin-orbit splitting
into j = l plus or minus 1/2 terms. Table I and the marked next-group
highest-j term give the closure sequence, after which the authors report
agreement with odd-mass spin data and defer a more detailed account. This
projection retains that inhabited classification/filling/explanation route
without identifying it with Mayer's square-well construction or an exact
many-body derivation.
-/
theorem
    established_magic_closures_exhibit_nonvacuous_shared_spin_orbit_shell_closure
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (complete : framework.CompleteScopedResult) :
    framework.spinOrbitShellClosureModel
      |>.NonvacuousSpinOrbitShellClosureAt :=
  framework.toSpinOrbitShellClosureContext
    |>.established_closure_exhibits_nonvacuous_spin_orbit_shell_closure
      (framework.established_magic_closures_establish_shared_spin_orbit_closure
        closures complete)

/--
The Haxel-Jensen-Suess empirical spin-orbit account realizes the shared
mechanistic explanation of the observed pattern. This does not identify it
with the paper's separate structural explanation of the calculated pattern.
-/
theorem hjs_magic_closures_realize_shared_mechanistic_explanation
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (complete : framework.CompleteScopedResult) :
    framework.spinOrbitShellClosureModel
      |>.DirectMechanisticSpinOrbitExplanationAt :=
  framework.toSpinOrbitShellClosureContext
    |>.established_closure_realizes_mechanistic_explanation
      (framework.established_magic_closures_establish_shared_spin_orbit_closure
        closures complete)

theorem established_hjs_closure_realizes_every_shared_claim
    (framework : ShellFramework T)
    (established :
      framework.toSpinOrbitShellClosureContext
        |>.EstablishedSpinOrbitShellClosureAt
          framework.spinOrbitShellClosureModel) :
    ∀ claim,
      framework.toSpinOrbitShellClosureContext
        |>.ClaimHoldsAt framework.spinOrbitShellClosureModel claim :=
  framework.toSpinOrbitShellClosureContext
    |>.established_closure_realizes_every_shared_claim established

def SharedGroundingPremises
    (framework : ShellFramework T) : Prop :=
  let shared := framework.toSpinOrbitShellClosureContext
  let interpretation := framework.toSpinOrbitShellClosureInterpretation
  let model := framework.spinOrbitShellClosureModel
  model.ShellModelSetup ∧
    interpretation.theoryUsesShellClosureModel
        .oscillatorSpinOrbitShellModel model ∧
      interpretation.shellClosureModelRepresentsWorld
          model .observedOddMassNuclei ∧
        (∀ claim, shared.ClaimHoldsAt model claim →
          interpretation.theoryClaim
            .oscillatorSpinOrbitShellModel model claim) ∧
          (∀ claim, shared.ClaimHoldsAt model claim →
            interpretation.physicalClaim
              .observedOddMassNuclei model claim)

theorem hjs_shell_model_inputs_establish_theory_model_grounding
    (framework : ShellFramework T)
    (premises : framework.SharedGroundingPremises) :
    framework.toSpinOrbitShellClosureContext
      |>.TheoryModelGroundingAt
        framework.toSpinOrbitShellClosureInterpretation
          .oscillatorSpinOrbitShellModel
            .observedOddMassNuclei framework.spinOrbitShellClosureModel := by
  let shared := framework.toSpinOrbitShellClosureContext
  let interpretation := framework.toSpinOrbitShellClosureInterpretation
  let model := framework.spinOrbitShellClosureModel
  rcases premises with
    ⟨setup, theoryUses, representsWorld, theoryClaims, worldClaims⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .oscillatorSpinOrbitShellModel
        .observedOddMassNuclei model
  · exact
      framework.hjs_inputs_realize_selected_spin_orbit_shell_closure_setup
        setup
  · exact theoryUses
  · exact representsWorld
  · exact theoryClaims
  · exact worldClaims

theorem established_magic_closures_establish_grounded_shared_closure
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (complete : framework.CompleteScopedResult)
    (premises : framework.SharedGroundingPremises) :
    framework.toSpinOrbitShellClosureContext
      |>.TheoryModelGroundedSpinOrbitShellClosureAt
        framework.toSpinOrbitShellClosureInterpretation
          .oscillatorSpinOrbitShellModel
            .observedOddMassNuclei framework.spinOrbitShellClosureModel := by
  let established :=
    framework.established_magic_closures_establish_shared_spin_orbit_closure
      closures complete
  have grounding :=
    framework.hjs_shell_model_inputs_establish_theory_model_grounding
      premises
  exact
    SpinOrbitShellClosureContext.established_closure_and_grounding_establish_grounded_closure
      framework.toSpinOrbitShellClosureContext
        framework.toSpinOrbitShellClosureInterpretation
          established grounding

theorem grounded_hjs_closure_transfers_every_shared_claim
    (framework : ShellFramework T)
    (closures : framework.EstablishedMagicClosures)
    (complete : framework.CompleteScopedResult)
    (premises : framework.SharedGroundingPremises) :
    ∀ claim,
      (framework.toSpinOrbitShellClosureContext
        |>.toTheoryModelContext
          framework.toSpinOrbitShellClosureInterpretation
        |>.theoryEntails
          (SpinOrbitShellClosureContext.theoryAt
            HJSShellTheory.oscillatorSpinOrbitShellModel
              framework.spinOrbitShellClosureModel)
          claim ()) ∧
        (framework.toSpinOrbitShellClosureContext
          |>.toTheoryModelContext
            framework.toSpinOrbitShellClosureInterpretation
          |>.trueIn
          (SpinOrbitShellClosureContext.worldAt
            HJSShellWorld.observedOddMassNuclei
              framework.spinOrbitShellClosureModel)
          claim ()) := by
  have grounded :=
    framework.established_magic_closures_establish_grounded_shared_closure
      closures complete premises
  exact
    framework.toSpinOrbitShellClosureContext
      |>.grounded_closure_transfers_all_claims_to_theory_and_world
        framework.toSpinOrbitShellClosureInterpretation grounded

namespace Countermodels

/-- The physical oscillator ground state has exactly one Cartesian triple. -/
def physicalGroundCartesianOccupationStates :
    Finset CartesianOscillatorQuantumNumbers :=
  {⟨0, 0, 0⟩}

/-- The three one-quantum states belong to the second, not the first, shell. -/
def physicalFirstExcitedCartesianOccupationStates :
    Finset CartesianOscillatorQuantumNumbers :=
  {⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩}

/-- The actual ten spatial configurations at zero-based excitation `N = 3`. -/
def physicalThirdExcitedCartesianOccupationStates :
    Finset CartesianOscillatorQuantumNumbers :=
  {⟨3, 0, 0⟩, ⟨0, 3, 0⟩, ⟨0, 0, 3⟩,
    ⟨2, 1, 0⟩, ⟨2, 0, 1⟩, ⟨1, 2, 0⟩,
    ⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨0, 1, 2⟩,
    ⟨1, 1, 1⟩}

theorem physical_ground_cartesian_occupation_set_is_complete :
    ∀ occupations,
      occupations ∈ physicalGroundCartesianOccupationStates ↔
        PhysicalCartesianExcitationIsOccupationSum 0 occupations := by
  rintro ⟨first, second, third⟩
  simp [physicalGroundCartesianOccupationStates,
    PhysicalCartesianExcitationIsOccupationSum]
  omega

theorem physical_first_excited_cartesian_occupation_set_is_complete :
    ∀ occupations,
      occupations ∈ physicalFirstExcitedCartesianOccupationStates ↔
        PhysicalCartesianExcitationIsOccupationSum 1 occupations := by
  rintro ⟨first, second, third⟩
  simp [physicalFirstExcitedCartesianOccupationStates,
    PhysicalCartesianExcitationIsOccupationSum]
  omega

theorem physical_third_excited_cartesian_occupation_set_is_complete :
    ∀ occupations,
      occupations ∈ physicalThirdExcitedCartesianOccupationStates ↔
        PhysicalCartesianExcitationIsOccupationSum 3 occupations := by
  rintro ⟨first, second, third⟩
  constructor
  · intro member
    simp [physicalThirdExcitedCartesianOccupationStates] at member
    simp only [PhysicalCartesianExcitationIsOccupationSum]
    omega
  · intro excitation
    simp only [PhysicalCartesianExcitationIsOccupationSum] at excitation
    have firstBound : first ≤ 3 := by omega
    have secondBound : second ≤ 3 := by omega
    interval_cases first <;>
      interval_cases second <;>
        simp [physicalThirdExcitedCartesianOccupationStates] <;>
          omega

/-- Physical and source-coordinate conventions for one concrete shell row. -/
structure ReducedCartesianOccupationReadout where
  sourceShellLabel : Nat
  zeroBasedExcitation : Nat
  sourcePrintedCoordinates : CartesianOscillatorQuantumNumbers
  physicalCartesianOccupations : CartesianOscillatorQuantumNumbers
  physicalOccupationStates : Finset CartesianOscillatorQuantumNumbers
  spatialMultiplicity : Nat

def ReducedCartesianOccupationReadout.SourcePrintedCoordinateEquationAt
    (readout : ReducedCartesianOccupationReadout) : Prop :=
  OscillatorQuantumNumberIsCoordinateSum
    readout.sourceShellLabel readout.sourcePrintedCoordinates

def ReducedCartesianOccupationReadout.PhysicalCartesianExcitationAt
    (readout : ReducedCartesianOccupationReadout) : Prop :=
  PhysicalCartesianExcitationIsOccupationSum
    readout.zeroBasedExcitation readout.physicalCartesianOccupations

def ReducedCartesianOccupationReadout.OneBasedSourceShellOffsetAt
    (readout : ReducedCartesianOccupationReadout) : Prop :=
  readout.zeroBasedExcitation + 1 = readout.sourceShellLabel

def ReducedCartesianOccupationReadout.SelectedPhysicalOccupationOccursAt
    (readout : ReducedCartesianOccupationReadout) : Prop :=
  readout.physicalCartesianOccupations ∈ readout.physicalOccupationStates

def ReducedCartesianOccupationReadout.CompletePhysicalOccupationSpectrumAt
    (readout : ReducedCartesianOccupationReadout) : Prop :=
  (∀ occupations,
    occupations ∈ readout.physicalOccupationStates ↔
      PhysicalCartesianExcitationIsOccupationSum
        readout.zeroBasedExcitation occupations) ∧
    readout.physicalOccupationStates.card = readout.spatialMultiplicity

def sourceGroundCartesianOccupationReadout :
    ReducedCartesianOccupationReadout where
  sourceShellLabel := 1
  zeroBasedExcitation := 0
  sourcePrintedCoordinates := ⟨1, 0, 0⟩
  physicalCartesianOccupations := ⟨0, 0, 0⟩
  physicalOccupationStates := physicalGroundCartesianOccupationStates
  spatialMultiplicity := 1

def sourceFourthShellCartesianOccupationReadout :
    ReducedCartesianOccupationReadout where
  sourceShellLabel := 4
  zeroBasedExcitation := 3
  sourcePrintedCoordinates := ⟨4, 0, 0⟩
  physicalCartesianOccupations := ⟨3, 0, 0⟩
  physicalOccupationStates := physicalThirdExcitedCartesianOccupationStates
  spatialMultiplicity := 10

theorem source_ground_cartesian_conventions_are_nonvacuously_realized :
    sourceGroundCartesianOccupationReadout.SourcePrintedCoordinateEquationAt ∧
      sourceGroundCartesianOccupationReadout.PhysicalCartesianExcitationAt ∧
        sourceGroundCartesianOccupationReadout.OneBasedSourceShellOffsetAt ∧
          sourceGroundCartesianOccupationReadout.CompletePhysicalOccupationSpectrumAt ∧
            sourceGroundCartesianOccupationReadout.SelectedPhysicalOccupationOccursAt ∧
              sourceGroundCartesianOccupationReadout.spatialMultiplicity = 1 ∧
                sourceGroundCartesianOccupationReadout.sourcePrintedCoordinates ≠
                  sourceGroundCartesianOccupationReadout.physicalCartesianOccupations := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [ReducedCartesianOccupationReadout.SourcePrintedCoordinateEquationAt,
      OscillatorQuantumNumberIsCoordinateSum,
      sourceGroundCartesianOccupationReadout]
  · norm_num [ReducedCartesianOccupationReadout.PhysicalCartesianExcitationAt,
      PhysicalCartesianExcitationIsOccupationSum,
      sourceGroundCartesianOccupationReadout]
  · norm_num [ReducedCartesianOccupationReadout.OneBasedSourceShellOffsetAt,
      sourceGroundCartesianOccupationReadout]
  · refine ⟨physical_ground_cartesian_occupation_set_is_complete, ?_⟩
    norm_num [sourceGroundCartesianOccupationReadout,
      physicalGroundCartesianOccupationStates]
  · norm_num [ReducedCartesianOccupationReadout.SelectedPhysicalOccupationOccursAt,
      sourceGroundCartesianOccupationReadout,
      physicalGroundCartesianOccupationStates]
  · rfl
  · decide

theorem source_fourth_shell_has_ten_actual_cartesian_occupation_states :
    sourceFourthShellCartesianOccupationReadout.SourcePrintedCoordinateEquationAt ∧
      sourceFourthShellCartesianOccupationReadout.PhysicalCartesianExcitationAt ∧
        sourceFourthShellCartesianOccupationReadout.OneBasedSourceShellOffsetAt ∧
          sourceFourthShellCartesianOccupationReadout.CompletePhysicalOccupationSpectrumAt ∧
            sourceFourthShellCartesianOccupationReadout.SelectedPhysicalOccupationOccursAt ∧
              sourceFourthShellCartesianOccupationReadout.spatialMultiplicity = 10 ∧
                sourceFourthShellCartesianOccupationReadout.sourcePrintedCoordinates ≠
                  sourceFourthShellCartesianOccupationReadout.physicalCartesianOccupations := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [ReducedCartesianOccupationReadout.SourcePrintedCoordinateEquationAt,
      OscillatorQuantumNumberIsCoordinateSum,
      sourceFourthShellCartesianOccupationReadout]
  · norm_num [ReducedCartesianOccupationReadout.PhysicalCartesianExcitationAt,
      PhysicalCartesianExcitationIsOccupationSum,
      sourceFourthShellCartesianOccupationReadout]
  · norm_num [ReducedCartesianOccupationReadout.OneBasedSourceShellOffsetAt,
      sourceFourthShellCartesianOccupationReadout]
  · refine ⟨physical_third_excited_cartesian_occupation_set_is_complete, ?_⟩
    norm_num [sourceFourthShellCartesianOccupationReadout,
      physicalThirdExcitedCartesianOccupationStates]
  · norm_num [ReducedCartesianOccupationReadout.SelectedPhysicalOccupationOccursAt,
      sourceFourthShellCartesianOccupationReadout,
      physicalThirdExcitedCartesianOccupationStates]
  · rfl
  · decide

def printedGroundCoordinatesMistakenForPhysicalOccupations :
    ReducedCartesianOccupationReadout :=
  { sourceGroundCartesianOccupationReadout with
    physicalCartesianOccupations := ⟨1, 0, 0⟩ }

/-- The printed source coordinate `(1,0,0)` is not the physical ground state. -/
theorem printed_ground_coordinates_do_not_supply_physical_ground_occupations :
    (printedGroundCoordinatesMistakenForPhysicalOccupations.SourcePrintedCoordinateEquationAt ∧
      printedGroundCoordinatesMistakenForPhysicalOccupations.OneBasedSourceShellOffsetAt ∧
        printedGroundCoordinatesMistakenForPhysicalOccupations.CompletePhysicalOccupationSpectrumAt) ∧
      ¬printedGroundCoordinatesMistakenForPhysicalOccupations.PhysicalCartesianExcitationAt := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact source_ground_cartesian_conventions_are_nonvacuously_realized.1
    · exact
        source_ground_cartesian_conventions_are_nonvacuously_realized.2.2.1
    · exact
        source_ground_cartesian_conventions_are_nonvacuously_realized.2.2.2.1
  · norm_num [ReducedCartesianOccupationReadout.PhysicalCartesianExcitationAt,
      PhysicalCartesianExcitationIsOccupationSum,
      printedGroundCoordinatesMistakenForPhysicalOccupations,
      sourceGroundCartesianOccupationReadout]

def physicalGroundOccupationsMistakenForPrintedCoordinates :
    ReducedCartesianOccupationReadout :=
  { sourceGroundCartesianOccupationReadout with
    sourcePrintedCoordinates := ⟨0, 0, 0⟩ }

/-- The physical ground triple does not satisfy the paper's printed `r = 1`. -/
theorem physical_ground_occupations_do_not_supply_printed_source_coordinates :
    (physicalGroundOccupationsMistakenForPrintedCoordinates.PhysicalCartesianExcitationAt ∧
      physicalGroundOccupationsMistakenForPrintedCoordinates.OneBasedSourceShellOffsetAt ∧
        physicalGroundOccupationsMistakenForPrintedCoordinates.CompletePhysicalOccupationSpectrumAt) ∧
      ¬physicalGroundOccupationsMistakenForPrintedCoordinates.SourcePrintedCoordinateEquationAt := by
  constructor
  · exact
      ⟨source_ground_cartesian_conventions_are_nonvacuously_realized.2.1,
        source_ground_cartesian_conventions_are_nonvacuously_realized.2.2.1,
        source_ground_cartesian_conventions_are_nonvacuously_realized.2.2.2.1⟩
  · norm_num [ReducedCartesianOccupationReadout.SourcePrintedCoordinateEquationAt,
      OscillatorQuantumNumberIsCoordinateSum,
      physicalGroundOccupationsMistakenForPrintedCoordinates,
      sourceGroundCartesianOccupationReadout]

def fourthShellWithMissingCartesianOccupation :
    ReducedCartesianOccupationReadout :=
  { sourceFourthShellCartesianOccupationReadout with
    physicalOccupationStates :=
      physicalThirdExcitedCartesianOccupationStates.erase ⟨1, 1, 1⟩ }

/-- A correct shell index and one real state do not enumerate all ten states. -/
theorem physical_cartesian_assignment_does_not_supply_complete_occupation_spectrum :
    (fourthShellWithMissingCartesianOccupation.SourcePrintedCoordinateEquationAt ∧
      fourthShellWithMissingCartesianOccupation.PhysicalCartesianExcitationAt ∧
        fourthShellWithMissingCartesianOccupation.OneBasedSourceShellOffsetAt ∧
          fourthShellWithMissingCartesianOccupation.SelectedPhysicalOccupationOccursAt ∧
            fourthShellWithMissingCartesianOccupation.spatialMultiplicity = 10) ∧
      ¬fourthShellWithMissingCartesianOccupation.CompletePhysicalOccupationSpectrumAt := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · exact source_fourth_shell_has_ten_actual_cartesian_occupation_states.1
    · exact source_fourth_shell_has_ten_actual_cartesian_occupation_states.2.1
    · exact source_fourth_shell_has_ten_actual_cartesian_occupation_states.2.2.1
    · norm_num [ReducedCartesianOccupationReadout.SelectedPhysicalOccupationOccursAt,
        fourthShellWithMissingCartesianOccupation,
        sourceFourthShellCartesianOccupationReadout,
        physicalThirdExcitedCartesianOccupationStates]
  · intro complete
    have missing :=
      (complete.1 ⟨1, 1, 1⟩).2 (by
        norm_num [PhysicalCartesianExcitationIsOccupationSum,
          fourthShellWithMissingCartesianOccupation,
          sourceFourthShellCartesianOccupationReadout])
    simp [fourthShellWithMissingCartesianOccupation] at missing

def fourthShellWithIncorrectSpatialMultiplicity :
    ReducedCartesianOccupationReadout :=
  { sourceFourthShellCartesianOccupationReadout with
    spatialMultiplicity := 9 }

/-- Even a complete actual occupation spectrum does not license a false count. -/
theorem complete_cartesian_occupation_set_does_not_supply_false_spatial_count :
    ((∀ occupations,
        occupations ∈ fourthShellWithIncorrectSpatialMultiplicity.physicalOccupationStates ↔
          PhysicalCartesianExcitationIsOccupationSum
            fourthShellWithIncorrectSpatialMultiplicity.zeroBasedExcitation
              occupations) ∧
      fourthShellWithIncorrectSpatialMultiplicity.SourcePrintedCoordinateEquationAt ∧
        fourthShellWithIncorrectSpatialMultiplicity.PhysicalCartesianExcitationAt) ∧
      ¬fourthShellWithIncorrectSpatialMultiplicity.CompletePhysicalOccupationSpectrumAt := by
  constructor
  · exact
      ⟨physical_third_excited_cartesian_occupation_set_is_complete,
        source_fourth_shell_has_ten_actual_cartesian_occupation_states.1,
        source_fourth_shell_has_ten_actual_cartesian_occupation_states.2.1⟩
  · intro complete
    have wrongCount := complete.2
    norm_num [fourthShellWithIncorrectSpatialMultiplicity,
      sourceFourthShellCartesianOccupationReadout,
      physicalThirdExcitedCartesianOccupationStates] at wrongCount

def printedGroundLabelMisreadAsThreePhysicalGroundStates :
    ReducedCartesianOccupationReadout :=
  { sourceGroundCartesianOccupationReadout with
    physicalOccupationStates := physicalFirstExcitedCartesianOccupationStates
    spatialMultiplicity := 3 }

/-- Reading the one-based ground label as an excitation creates three fake states. -/
theorem printed_one_based_ground_label_does_not_create_three_ground_states :
    (printedGroundLabelMisreadAsThreePhysicalGroundStates.SourcePrintedCoordinateEquationAt ∧
      printedGroundLabelMisreadAsThreePhysicalGroundStates.PhysicalCartesianExcitationAt ∧
        printedGroundLabelMisreadAsThreePhysicalGroundStates.OneBasedSourceShellOffsetAt ∧
          printedGroundLabelMisreadAsThreePhysicalGroundStates.physicalOccupationStates.card = 3) ∧
      ¬printedGroundLabelMisreadAsThreePhysicalGroundStates.CompletePhysicalOccupationSpectrumAt := by
  constructor
  · refine
      ⟨source_ground_cartesian_conventions_are_nonvacuously_realized.1,
        source_ground_cartesian_conventions_are_nonvacuously_realized.2.1,
        source_ground_cartesian_conventions_are_nonvacuously_realized.2.2.1,
        ?_⟩
    norm_num [printedGroundLabelMisreadAsThreePhysicalGroundStates,
      physicalFirstExcitedCartesianOccupationStates]
  · intro complete
    have ground :=
      (complete.1 ⟨0, 0, 0⟩).2 (by
        norm_num [PhysicalCartesianExcitationIsOccupationSum,
          printedGroundLabelMisreadAsThreePhysicalGroundStates,
          sourceGroundCartesianOccupationReadout])
    simp [printedGroundLabelMisreadAsThreePhysicalGroundStates,
      physicalFirstExcitedCartesianOccupationStates] at ground

/-- Table I's actual `r = 4` oscillator and marked `f_7/2` closure row. -/
structure ReducedOscillatorCountingReadout where
  oscillatorQuantumNumber : Nat
  zeroBasedExcitationNumber : Nat
  spatialDegeneracy : Nat
  nucleonSpinStateCount : Nat
  oscillatorGroupOccupancy : Nat
  predecessorQuantumNumber : Nat
  predecessorCumulativeOccupancy : Nat
  cumulativeOccupancy : Nat
  markedOrbitalAngularMomentum : Nat
  markedTwiceJ : Nat
  markedJCapacity : Nat
  markedMagicClosure : Nat

def ReducedOscillatorCountingReadout.HasPrintedFourthGroupLabelAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.oscillatorQuantumNumber = 4

def ReducedOscillatorCountingReadout.HasZeroBasedExcitationShiftAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.zeroBasedExcitationNumber + 1 = readout.oscillatorQuantumNumber

def ReducedOscillatorCountingReadout.HasZeroBasedSpatialDegeneracyAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  2 * readout.spatialDegeneracy =
    (readout.zeroBasedExcitationNumber + 1) *
      (readout.zeroBasedExcitationNumber + 2)

def ReducedOscillatorCountingReadout.HasThreeDimensionalSpatialDegeneracyAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  2 * readout.spatialDegeneracy =
    readout.oscillatorQuantumNumber * (readout.oscillatorQuantumNumber + 1)

def ReducedOscillatorCountingReadout.HasTwoNucleonSpinStatesAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.nucleonSpinStateCount = 2

def ReducedOscillatorCountingReadout.HasSpinDoubledGroupOccupancyAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.oscillatorGroupOccupancy =
    readout.nucleonSpinStateCount * readout.spatialDegeneracy

def ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.oscillatorGroupOccupancy = 20

def ReducedOscillatorCountingReadout.HasPrintedFourthGroupCumulativeOccupancyAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.cumulativeOccupancy = 40

def ReducedOscillatorCountingReadout.HasSuccessivePhysicalPredecessorAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.predecessorQuantumNumber + 1 = readout.oscillatorQuantumNumber

def ReducedOscillatorCountingReadout.HasCumulativeShellAdditionAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.predecessorCumulativeOccupancy + readout.oscillatorGroupOccupancy =
    readout.cumulativeOccupancy

def ReducedOscillatorCountingReadout.HasMarkedFSevenHalfAssignmentAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.markedTwiceJ = 7

def ReducedOscillatorCountingReadout.HasMarkedFOrbitalAssignmentAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.markedOrbitalAngularMomentum = 3

def ReducedOscillatorCountingReadout.HasZeroBasedOrbitalParityAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.zeroBasedExcitationNumber % 2 =
    readout.markedOrbitalAngularMomentum % 2

def ReducedOscillatorCountingReadout.HasTwoJPlusOneMarkedCapacityAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.markedJCapacity = readout.markedTwiceJ + 1

def ReducedOscillatorCountingReadout.HasPhysicalTwentyEightClosureAt
    (readout : ReducedOscillatorCountingReadout) : Prop :=
  readout.predecessorCumulativeOccupancy + readout.markedJCapacity =
      readout.markedMagicClosure ∧
    readout.markedMagicClosure = 28

def sourceFourthOscillatorAndMarkedFClosure :
    ReducedOscillatorCountingReadout where
  oscillatorQuantumNumber := 4
  zeroBasedExcitationNumber := 3
  spatialDegeneracy := 10
  nucleonSpinStateCount := 2
  oscillatorGroupOccupancy := 20
  predecessorQuantumNumber := 3
  predecessorCumulativeOccupancy := 20
  cumulativeOccupancy := 40
  markedOrbitalAngularMomentum := 3
  markedTwiceJ := 7
  markedJCapacity := 8
  markedMagicClosure := 28

theorem source_fourth_oscillator_and_marked_f_closure_are_nonvacuously_realized :
    sourceFourthOscillatorAndMarkedFClosure.HasPrintedFourthGroupLabelAt ∧
      sourceFourthOscillatorAndMarkedFClosure.HasZeroBasedExcitationShiftAt ∧
        sourceFourthOscillatorAndMarkedFClosure.HasZeroBasedSpatialDegeneracyAt ∧
          sourceFourthOscillatorAndMarkedFClosure.HasThreeDimensionalSpatialDegeneracyAt ∧
            sourceFourthOscillatorAndMarkedFClosure.HasTwoNucleonSpinStatesAt ∧
              sourceFourthOscillatorAndMarkedFClosure.HasSpinDoubledGroupOccupancyAt ∧
                sourceFourthOscillatorAndMarkedFClosure.HasPrintedFourthGroupOccupancyAt ∧
                  sourceFourthOscillatorAndMarkedFClosure.HasPrintedFourthGroupCumulativeOccupancyAt ∧
                    sourceFourthOscillatorAndMarkedFClosure.HasSuccessivePhysicalPredecessorAt ∧
                      sourceFourthOscillatorAndMarkedFClosure.HasCumulativeShellAdditionAt ∧
                        sourceFourthOscillatorAndMarkedFClosure.HasMarkedFOrbitalAssignmentAt ∧
                          sourceFourthOscillatorAndMarkedFClosure.HasZeroBasedOrbitalParityAt ∧
                            sourceFourthOscillatorAndMarkedFClosure.HasMarkedFSevenHalfAssignmentAt ∧
                              sourceFourthOscillatorAndMarkedFClosure.HasTwoJPlusOneMarkedCapacityAt ∧
                                sourceFourthOscillatorAndMarkedFClosure.HasPhysicalTwentyEightClosureAt := by
  norm_num [ReducedOscillatorCountingReadout.HasPrintedFourthGroupLabelAt,
    ReducedOscillatorCountingReadout.HasZeroBasedExcitationShiftAt,
    ReducedOscillatorCountingReadout.HasZeroBasedSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasThreeDimensionalSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasTwoNucleonSpinStatesAt,
    ReducedOscillatorCountingReadout.HasSpinDoubledGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupCumulativeOccupancyAt,
    ReducedOscillatorCountingReadout.HasSuccessivePhysicalPredecessorAt,
    ReducedOscillatorCountingReadout.HasCumulativeShellAdditionAt,
    ReducedOscillatorCountingReadout.HasMarkedFOrbitalAssignmentAt,
    ReducedOscillatorCountingReadout.HasZeroBasedOrbitalParityAt,
    ReducedOscillatorCountingReadout.HasMarkedFSevenHalfAssignmentAt,
    ReducedOscillatorCountingReadout.HasTwoJPlusOneMarkedCapacityAt,
    ReducedOscillatorCountingReadout.HasPhysicalTwentyEightClosureAt,
    sourceFourthOscillatorAndMarkedFClosure]

def sourceShellLabelMistakenForZeroBasedExcitation :
    ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with
    zeroBasedExcitationNumber := 4 }

theorem source_shell_label_is_not_zero_based_oscillator_excitation :
    sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupLabelAt ∧
      sourceShellLabelMistakenForZeroBasedExcitation.HasPrintedFourthGroupOccupancyAt ∧
        sourceShellLabelMistakenForZeroBasedExcitation.HasThreeDimensionalSpatialDegeneracyAt ∧
          sourceShellLabelMistakenForZeroBasedExcitation.HasMarkedFOrbitalAssignmentAt ∧
            ¬sourceShellLabelMistakenForZeroBasedExcitation.HasZeroBasedExcitationShiftAt ∧
              ¬sourceShellLabelMistakenForZeroBasedExcitation.HasZeroBasedSpatialDegeneracyAt ∧
                ¬sourceShellLabelMistakenForZeroBasedExcitation.HasZeroBasedOrbitalParityAt := by
  norm_num [ReducedOscillatorCountingReadout.HasPrintedFourthGroupLabelAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasThreeDimensionalSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasMarkedFOrbitalAssignmentAt,
    ReducedOscillatorCountingReadout.HasZeroBasedExcitationShiftAt,
    ReducedOscillatorCountingReadout.HasZeroBasedSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasZeroBasedOrbitalParityAt,
    sourceShellLabelMistakenForZeroBasedExcitation,
    sourceFourthOscillatorAndMarkedFClosure]

def printedOccupancyWithoutTwoSpinStates : ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with nucleonSpinStateCount := 1 }

theorem printed_oscillator_occupancy_does_not_supply_two_spin_states :
    printedOccupancyWithoutTwoSpinStates.HasPrintedFourthGroupLabelAt ∧
      printedOccupancyWithoutTwoSpinStates.HasPrintedFourthGroupOccupancyAt ∧
        printedOccupancyWithoutTwoSpinStates.HasThreeDimensionalSpatialDegeneracyAt ∧
          ¬printedOccupancyWithoutTwoSpinStates.HasTwoNucleonSpinStatesAt ∧
            ¬printedOccupancyWithoutTwoSpinStates.HasSpinDoubledGroupOccupancyAt := by
  norm_num [ReducedOscillatorCountingReadout.HasPrintedFourthGroupLabelAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasThreeDimensionalSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasTwoNucleonSpinStatesAt,
    ReducedOscillatorCountingReadout.HasSpinDoubledGroupOccupancyAt,
    printedOccupancyWithoutTwoSpinStates,
    sourceFourthOscillatorAndMarkedFClosure]

def spinStatesWithoutCorrectSpatialDegeneracy :
    ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with spatialDegeneracy := 9 }

theorem two_spin_states_do_not_supply_three_dimensional_spatial_degeneracy :
    spinStatesWithoutCorrectSpatialDegeneracy.HasPrintedFourthGroupLabelAt ∧
      spinStatesWithoutCorrectSpatialDegeneracy.HasTwoNucleonSpinStatesAt ∧
        spinStatesWithoutCorrectSpatialDegeneracy.HasPrintedFourthGroupOccupancyAt ∧
          ¬spinStatesWithoutCorrectSpatialDegeneracy.HasThreeDimensionalSpatialDegeneracyAt ∧
            ¬spinStatesWithoutCorrectSpatialDegeneracy.HasSpinDoubledGroupOccupancyAt := by
  norm_num [ReducedOscillatorCountingReadout.HasPrintedFourthGroupLabelAt,
    ReducedOscillatorCountingReadout.HasTwoNucleonSpinStatesAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasThreeDimensionalSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasSpinDoubledGroupOccupancyAt,
    spinStatesWithoutCorrectSpatialDegeneracy,
    sourceFourthOscillatorAndMarkedFClosure]

def correctGroupOccupancyWithoutCumulativeAddition :
    ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with cumulativeOccupancy := 41 }

theorem spin_doubled_group_occupancy_does_not_supply_cumulative_filling :
    correctGroupOccupancyWithoutCumulativeAddition.HasThreeDimensionalSpatialDegeneracyAt ∧
      correctGroupOccupancyWithoutCumulativeAddition.HasTwoNucleonSpinStatesAt ∧
        correctGroupOccupancyWithoutCumulativeAddition.HasSpinDoubledGroupOccupancyAt ∧
          correctGroupOccupancyWithoutCumulativeAddition.HasSuccessivePhysicalPredecessorAt ∧
            ¬correctGroupOccupancyWithoutCumulativeAddition.HasCumulativeShellAdditionAt ∧
              ¬correctGroupOccupancyWithoutCumulativeAddition.HasPrintedFourthGroupCumulativeOccupancyAt := by
  norm_num [ReducedOscillatorCountingReadout.HasThreeDimensionalSpatialDegeneracyAt,
    ReducedOscillatorCountingReadout.HasTwoNucleonSpinStatesAt,
    ReducedOscillatorCountingReadout.HasSpinDoubledGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasSuccessivePhysicalPredecessorAt,
    ReducedOscillatorCountingReadout.HasCumulativeShellAdditionAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupCumulativeOccupancyAt,
    correctGroupOccupancyWithoutCumulativeAddition,
    sourceFourthOscillatorAndMarkedFClosure]

def correctCumulativeSumWithoutSuccessivePredecessor :
    ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with predecessorQuantumNumber := 2 }

theorem cumulative_arithmetic_does_not_supply_actual_predecessor_group :
    correctCumulativeSumWithoutSuccessivePredecessor.HasPrintedFourthGroupOccupancyAt ∧
      correctCumulativeSumWithoutSuccessivePredecessor.HasPrintedFourthGroupCumulativeOccupancyAt ∧
        correctCumulativeSumWithoutSuccessivePredecessor.HasCumulativeShellAdditionAt ∧
          ¬correctCumulativeSumWithoutSuccessivePredecessor.HasSuccessivePhysicalPredecessorAt := by
  norm_num [ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupCumulativeOccupancyAt,
    ReducedOscillatorCountingReadout.HasCumulativeShellAdditionAt,
    ReducedOscillatorCountingReadout.HasSuccessivePhysicalPredecessorAt,
    correctCumulativeSumWithoutSuccessivePredecessor,
    sourceFourthOscillatorAndMarkedFClosure]

def correctJAssignmentWithoutMarkedCapacity :
    ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with markedJCapacity := 6 }

theorem marked_j_assignment_does_not_supply_two_j_plus_one_capacity :
    correctJAssignmentWithoutMarkedCapacity.HasMarkedFSevenHalfAssignmentAt ∧
      correctJAssignmentWithoutMarkedCapacity.HasPrintedFourthGroupOccupancyAt ∧
        ¬correctJAssignmentWithoutMarkedCapacity.HasTwoJPlusOneMarkedCapacityAt ∧
          ¬correctJAssignmentWithoutMarkedCapacity.HasPhysicalTwentyEightClosureAt := by
  norm_num [ReducedOscillatorCountingReadout.HasMarkedFSevenHalfAssignmentAt,
    ReducedOscillatorCountingReadout.HasPrintedFourthGroupOccupancyAt,
    ReducedOscillatorCountingReadout.HasTwoJPlusOneMarkedCapacityAt,
    ReducedOscillatorCountingReadout.HasPhysicalTwentyEightClosureAt,
    correctJAssignmentWithoutMarkedCapacity,
    sourceFourthOscillatorAndMarkedFClosure]

def correctMarkedCapacityWithoutMagicClosure :
    ReducedOscillatorCountingReadout :=
  { sourceFourthOscillatorAndMarkedFClosure with markedMagicClosure := 30 }

theorem marked_j_capacity_does_not_supply_completed_magic_shell :
    correctMarkedCapacityWithoutMagicClosure.HasMarkedFSevenHalfAssignmentAt ∧
      correctMarkedCapacityWithoutMagicClosure.HasTwoJPlusOneMarkedCapacityAt ∧
        correctMarkedCapacityWithoutMagicClosure.HasCumulativeShellAdditionAt ∧
          ¬correctMarkedCapacityWithoutMagicClosure.HasPhysicalTwentyEightClosureAt := by
  norm_num [ReducedOscillatorCountingReadout.HasMarkedFSevenHalfAssignmentAt,
    ReducedOscillatorCountingReadout.HasTwoJPlusOneMarkedCapacityAt,
    ReducedOscillatorCountingReadout.HasCumulativeShellAdditionAt,
    ReducedOscillatorCountingReadout.HasPhysicalTwentyEightClosureAt,
    correctMarkedCapacityWithoutMagicClosure,
    sourceFourthOscillatorAndMarkedFClosure]

structure ReducedMarkedHighJEnergyReadout where
  completedGroupIndex : Nat
  parentGroupIndex : Nat
  completedGroupUpperEnergy : Real
  shiftedHighJEnergy : Real
  residualParentLowerEnergy : Real

def hasSuccessiveOscillatorGroupLabels
    (readout : ReducedMarkedHighJEnergyReadout) : Prop :=
  readout.completedGroupIndex + 1 = readout.parentGroupIndex

def hasPhysicalMarkedHighJEnergyPlacement
    (readout : ReducedMarkedHighJEnergyReadout) : Prop :=
  readout.completedGroupUpperEnergy < readout.shiftedHighJEnergy ∧
    readout.shiftedHighJEnergy < readout.residualParentLowerEnergy

def correctlyLabeledUnshiftedHighJEnergyReadout :
    ReducedMarkedHighJEnergyReadout where
  completedGroupIndex := 3
  parentGroupIndex := 4
  completedGroupUpperEnergy := 1
  shiftedHighJEnergy := 3
  residualParentLowerEnergy := 2

theorem successive_group_labels_do_not_supply_marked_high_j_energy_placement :
    hasSuccessiveOscillatorGroupLabels
        correctlyLabeledUnshiftedHighJEnergyReadout ∧
      ¬hasPhysicalMarkedHighJEnergyPlacement
        correctlyLabeledUnshiftedHighJEnergyReadout := by
  norm_num [hasSuccessiveOscillatorGroupLabels,
    hasPhysicalMarkedHighJEnergyPlacement,
    correctlyLabeledUnshiftedHighJEnergyReadout]

structure ReducedHJSStructuralModel where
  dClosure : Nat
  fClosure : Nat
  gClosure : Nat
  hClosure : Nat
  iClosure : Nat
  calculatedClosures : List Nat
  observedClosures : List Nat
  manyBodyParticleCount : Nat
  oneBodyShellEnergyValue : Real
  residualInteractionEnergyValue : Real
  claimedExactManyBodyEnergyValue : Real

def structuralClosureConstraint
    (model : ReducedHJSStructuralModel) : Prop :=
  8 + 6 = model.dClosure ∧
    20 + 8 = model.fClosure ∧
      40 + 10 = model.gClosure ∧
        70 + 12 = model.hClosure ∧
          112 + 14 = model.iClosure ∧
            model.calculatedClosures =
              [model.dClosure, model.fClosure, model.gClosure,
                model.hClosure, model.iClosure]

def structuralPatternWithoutEmpiricalOrManyBodyEstablishment :
    StructuralExplanationContext ReducedHJSStructuralModel Unit Unit Unit where
  satisfies := fun model _ _ => structuralClosureConstraint model
  phenomenonObtains := fun model _ _ =>
    model.calculatedClosures = [14, 28, 50, 82, 126]

def structuralClosureWithoutEmpiricalOrManyBodyEstablishment :
    ReducedHJSStructuralModel where
  dClosure := 14
  fClosure := 28
  gClosure := 50
  hClosure := 82
  iClosure := 126
  calculatedClosures := [14, 28, 50, 82, 126]
  observedClosures := [14, 28, 50, 82]
  manyBodyParticleCount := 126
  oneBodyShellEnergyValue := 1
  residualInteractionEnergyValue := 1
  claimedExactManyBodyEnergyValue := 1

def structuralCountermodelEmpiricalAgreement
    (model : ReducedHJSStructuralModel) : Prop :=
  model.calculatedClosures = model.observedClosures

def structuralCountermodelExactManyBodyDerivation
    (model : ReducedHJSStructuralModel) : Prop :=
  model.claimedExactManyBodyEnergyValue =
    model.oneBodyShellEnergyValue + model.residualInteractionEnergyValue

theorem structural_explanation_does_not_supply_empirical_or_exact_many_body_establishment :
    (structuralPatternWithoutEmpiricalOrManyBodyEstablishment
      |>.StructurallyExplains
        structuralClosureWithoutEmpiricalOrManyBodyEstablishment () ()) ∧
      ¬structuralCountermodelEmpiricalAgreement
          structuralClosureWithoutEmpiricalOrManyBodyEstablishment ∧
        ¬structuralCountermodelExactManyBodyDerivation
          structuralClosureWithoutEmpiricalOrManyBodyEstablishment := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(), ?_, ?_⟩
    · norm_num [structuralPatternWithoutEmpiricalOrManyBodyEstablishment,
        structuralClosureConstraint,
        structuralClosureWithoutEmpiricalOrManyBodyEstablishment]
    · intro candidate satisfies
      change structuralClosureConstraint candidate at satisfies
      change candidate.calculatedClosures = [14, 28, 50, 82, 126]
      rcases satisfies with
        ⟨dClosure, fClosure, gClosure, hClosure, iClosure, pattern⟩
      have dValue : candidate.dClosure = 14 := by omega
      have fValue : candidate.fClosure = 28 := by omega
      have gValue : candidate.gClosure = 50 := by omega
      have hValue : candidate.hClosure = 82 := by omega
      have iValue : candidate.iClosure = 126 := by omega
      simpa [dValue, fValue, gValue, hValue, iValue] using pattern
  · norm_num [structuralCountermodelEmpiricalAgreement,
      structuralClosureWithoutEmpiricalOrManyBodyEstablishment]
  · norm_num [structuralCountermodelExactManyBodyDerivation,
      structuralClosureWithoutEmpiricalOrManyBodyEstablishment]

structure ReducedHJSTableReadout where
  oscillatorR : Nat
  completedOscillatorGroupR : Nat
  markedHighJSourceGroupR : Nat
  markedHighJDestinationGroupR : Nat
  firstCoordinate : Nat
  secondCoordinate : Nat
  thirdCoordinate : Nat
  orbitalAngularMomentum : Nat
  twiceJ : Nat
  jTermMultiplicity : Nat
  completedGroupTotal : Nat
  highestJMultiplicity : Nat
  closure : Nat
  displayedClosures : List Nat
  observedClosures : List Nat
  manyBodyParticleCount : Nat
  nuclearForceRangeValue : Real
  nuclearRadiusValue : Real
  oneBodyShellEnergyValue : Real
  residualInteractionEnergyValue : Real
  claimedExactManyBodyEnergyValue : Real

def completeHJSTableReadout : ReducedHJSTableReadout where
  oscillatorR := 4
  completedOscillatorGroupR := 3
  markedHighJSourceGroupR := 4
  markedHighJDestinationGroupR := 3
  firstCoordinate := 2
  secondCoordinate := 1
  thirdCoordinate := 1
  orbitalAngularMomentum := 3
  twiceJ := 7
  jTermMultiplicity := 8
  completedGroupTotal := 20
  highestJMultiplicity := 8
  closure := 28
  displayedClosures := [14, 28, 50, 82, 126]
  observedClosures := [14, 28, 50, 82, 126]
  manyBodyParticleCount := 28
  nuclearForceRangeValue := 1
  nuclearRadiusValue := 1
  oneBodyShellEnergyValue := 1
  residualInteractionEnergyValue := 1
  claimedExactManyBodyEnergyValue := 1

def hasPrintedOscillatorMultiplicity
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.completedGroupTotal = 20 ∧
    readout.highestJMultiplicity = 8 ∧
      readout.closure = 28 ∧
        readout.completedGroupTotal + readout.highestJMultiplicity =
          readout.closure

def hasMarkedHighJReordering
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.markedHighJSourceGroupR = readout.oscillatorR ∧
    readout.completedOscillatorGroupR + 1 =
        readout.markedHighJSourceGroupR ∧
      readout.markedHighJDestinationGroupR =
          readout.completedOscillatorGroupR ∧
        SpinHalfOrbitalPartnerRule
            readout.twiceJ readout.orbitalAngularMomentum ∧
          readout.jTermMultiplicity = readout.highestJMultiplicity

def hjsMultiplicityWithoutReordering : ReducedHJSTableReadout :=
  { completeHJSTableReadout with
      markedHighJDestinationGroupR := 4 }

theorem oscillator_multiplicities_do_not_supply_spin_orbit_reordering :
    hasPrintedOscillatorMultiplicity hjsMultiplicityWithoutReordering ∧
      ¬hasMarkedHighJReordering hjsMultiplicityWithoutReordering := by
  norm_num [hasPrintedOscillatorMultiplicity, hasMarkedHighJReordering,
    hjsMultiplicityWithoutReordering, completeHJSTableReadout]

def hasListedJTermMultiplicity
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.twiceJ + 1 = readout.jTermMultiplicity

def hjsJTermWithWrongOrbitalAssignment : ReducedHJSTableReadout :=
  { completeHJSTableReadout with orbitalAngularMomentum := 2 }

theorem named_j_terms_do_not_supply_the_spin_orbit_quantum_number_rule :
    hasListedJTermMultiplicity hjsJTermWithWrongOrbitalAssignment ∧
      ¬SpinHalfOrbitalPartnerRule
        hjsJTermWithWrongOrbitalAssignment.twiceJ
          hjsJTermWithWrongOrbitalAssignment.orbitalAngularMomentum := by
  norm_num [hasListedJTermMultiplicity, SpinHalfOrbitalPartnerRule,
    hjsJTermWithWrongOrbitalAssignment, completeHJSTableReadout]

def hasPrintedRLabel
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.oscillatorR = 4

def hasThreeCoordinateQuantumNumberRule
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.oscillatorR =
    readout.firstCoordinate + readout.secondCoordinate +
      readout.thirdCoordinate

def hjsPrintedRWithoutCoordinateSum : ReducedHJSTableReadout :=
  { completeHJSTableReadout with thirdCoordinate := 2 }

theorem printed_r_labels_do_not_supply_three_coordinate_quantum_number_rule :
    hasPrintedRLabel hjsPrintedRWithoutCoordinateSum ∧
      ¬hasThreeCoordinateQuantumNumberRule
        hjsPrintedRWithoutCoordinateSum := by
  norm_num [hasPrintedRLabel, hasThreeCoordinateQuantumNumberRule,
    hjsPrintedRWithoutCoordinateSum, completeHJSTableReadout]

def hasClosedShellCount
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.completedGroupTotal + readout.highestJMultiplicity = readout.closure

def hasDisplayedMagicPattern
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.displayedClosures = [14, 28, 50, 82, 126]

def hjsClosedCountWithoutAssembly : ReducedHJSTableReadout :=
  { completeHJSTableReadout with
      displayedClosures := [14, 28, 50, 82] }

theorem closed_shell_counts_without_assembly_do_not_supply_displayed_pattern :
    hasClosedShellCount hjsClosedCountWithoutAssembly ∧
      ¬hasDisplayedMagicPattern hjsClosedCountWithoutAssembly := by
  norm_num [hasClosedShellCount, hasDisplayedMagicPattern,
    hjsClosedCountWithoutAssembly, completeHJSTableReadout]

def hasHJSEmpiricalAgreement
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.displayedClosures = readout.observedClosures

def hjsClosedCountWithoutEmpiricalAgreement : ReducedHJSTableReadout :=
  { completeHJSTableReadout with
      observedClosures := [14, 28, 50, 82] }

theorem a_closed_shell_count_does_not_supply_empirical_agreement :
    hasClosedShellCount hjsClosedCountWithoutEmpiricalAgreement ∧
      ¬hasHJSEmpiricalAgreement hjsClosedCountWithoutEmpiricalAgreement := by
  norm_num [hasClosedShellCount, hasHJSEmpiricalAgreement,
    hjsClosedCountWithoutEmpiricalAgreement, completeHJSTableReadout]

def hasPreferredAnharmonicPotential
    (readout : ReducedHJSTableReadout) : Prop :=
  0 < readout.nuclearForceRangeValue ∧
    0 < readout.nuclearRadiusValue ∧
      readout.nuclearRadiusValue ≤ 2 * readout.nuclearForceRangeValue

def hasExactManyBodyDerivation
    (readout : ReducedHJSTableReadout) : Prop :=
  readout.manyBodyParticleCount = readout.closure ∧
    readout.claimedExactManyBodyEnergyValue =
      readout.oneBodyShellEnergyValue + readout.residualInteractionEnergyValue

theorem a_preferred_schematic_potential_is_not_an_exact_many_body_derivation :
    hasPreferredAnharmonicPotential completeHJSTableReadout ∧
      ¬hasExactManyBodyDerivation completeHJSTableReadout := by
  norm_num [hasPreferredAnharmonicPotential, hasExactManyBodyDerivation,
    completeHJSTableReadout]

/-- The printed `f7/2` count realizes a genuine next-to-preceding-group
reordering. Equal positive force and radius scales witness the source's
nonshort-range potential qualification without claiming measured values. -/
theorem reported_f_shell_reordering_and_force_range_are_realized :
    hasPrintedOscillatorMultiplicity completeHJSTableReadout ∧
      hasMarkedHighJReordering completeHJSTableReadout ∧
        hasPreferredAnharmonicPotential completeHJSTableReadout := by
  norm_num [hasPrintedOscillatorMultiplicity, hasMarkedHighJReordering,
    hasPreferredAnharmonicPotential, completeHJSTableReadout,
    SpinHalfOrbitalPartnerRule]

namespace InteractionControls

open PhysicsLogic.Framework.SpinHalfCentralField

set_option backward.isDefEq.respectTransparency false

/-- A completed eight-state core and the d and s terms of a next group.
These finite spectra test the effective inference, not a Yukawa-force solution. -/
structure ShellFragment where
  coreEnergy : Real
  dDoublet : Doublet
  sEnergy : Real

def ShellFragment.residualEnergy (data : ShellFragment) : Real :=
  min data.dDoublet.lowerEnergy data.sEnergy

def ShellFragment.IsolatedHigherJ (data : ShellFragment) : Prop :=
  data.dDoublet.PhysicalPartners ∧
    data.coreEnergy < data.dDoublet.higherEnergy ∧
      data.dDoublet.higherEnergy < data.residualEnergy

def ShellFragment.occupation (data : ShellFragment) (chemicalPotential : Real) : Nat :=
  (if data.coreEnergy < chemicalPotential then 8 else 0) +
    data.dDoublet.occupiedStateCount chemicalPotential +
      if data.sEnergy < chemicalPotential then 2 else 0

def isolatedD : ShellFragment := ⟨0, ⟨2, 2, -1⟩, 4⟩

def weaklySplitD : ShellFragment := ⟨0, ⟨2, 2, -(1 / 10)⟩, 3 / 2⟩

def reversedD : Doublet := ⟨2, 4, 1⟩

theorem an_actual_isolated_d_five_half_term_produces_the_fourteen_count :
    isolatedD.IsolatedHigherJ ∧ isolatedD.occupation 2 = 14 := by
  refine ⟨⟨Doublet.positive_l_realizes_distinct_physical_partners _ (by decide), ?_⟩, ?_⟩ <;>
    norm_num [ShellFragment.residualEnergy, ShellFragment.occupation, isolatedD,
      Doublet.occupiedStateCount, Doublet.higherCapacity, Doublet.lowerCapacity,
      Doublet.lowerTwiceJ, Doublet.higherTwiceJ,
      Doublet.higher_energy_formula, Doublet.lower_energy_formula]

theorem independently_assigned_bounds_do_not_locate_the_actual_lower_partner :
    (reversedD.NonvacuousSpinOrbitDoublet ∧
      (0 : Real) < reversedD.higherEnergy ∧ reversedD.higherEnergy < 6) ∧
      ¬(6 : Real) ≤ reversedD.lowerEnergy := by
  refine ⟨⟨Doublet.nonzero_coupling_realizes_nonvacuous_doublet _
    (by decide) (by norm_num [reversedD]), ?_⟩, ?_⟩ <;>
    norm_num [reversedD, Doublet.higher_energy_formula, Doublet.lower_energy_formula]

theorem negative_coupling_does_not_isolate_high_j_from_other_orbitals :
    (weaklySplitD.dDoublet.NonvacuousSpinOrbitDoublet ∧
      weaklySplitD.dDoublet.coefficient < 0) ∧ ¬weaklySplitD.IsolatedHigherJ := by
  refine ⟨⟨Doublet.nonzero_coupling_realizes_nonvacuous_doublet _
    (by decide) (by norm_num [weaklySplitD]), by norm_num [weaklySplitD]⟩, ?_⟩
  intro isolated
  have order := isolated.2.2
  norm_num [ShellFragment.residualEnergy, weaklySplitD,
    Doublet.higher_energy_formula, Doublet.lower_energy_formula] at order

theorem a_competing_s_level_changes_the_actual_occupation_to_sixteen :
    weaklySplitD.dDoublet.higherCapacity = 6 ∧ weaklySplitD.occupation 2 = 16 := by
  norm_num [ShellFragment.occupation, weaklySplitD, Doublet.occupiedStateCount,
    Doublet.higherCapacity, Doublet.lowerCapacity, Doublet.lowerTwiceJ,
    Doublet.higherTwiceJ, Doublet.higher_energy_formula, Doublet.lower_energy_formula]

theorem a_fourteen_state_core_plus_high_j_capacity_does_not_supply_fourteen_filling :
    (weaklySplitD.dDoublet.NonvacuousSpinOrbitDoublet ∧
      8 + weaklySplitD.dDoublet.higherCapacity = 14) ∧
      ¬weaklySplitD.occupation 2 = 14 := by
  refine ⟨⟨negative_coupling_does_not_isolate_high_j_from_other_orbitals.1.1,
    by rw [a_competing_s_level_changes_the_actual_occupation_to_sixteen.1]⟩, ?_⟩
  rw [a_competing_s_level_changes_the_actual_occupation_to_sixteen.2]
  decide

end InteractionControls

end Countermodels

end ShellFramework

end PhysicsLogic.Papers.HaxelJensenSuess1949
