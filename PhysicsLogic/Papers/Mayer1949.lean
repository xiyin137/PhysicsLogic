import Mathlib.Data.Finset.Basic
import PhysicsLogic.Framework.SpinOrbitShellClosure

/-!
# Formal Logic of Mayer's 1949 Nuclear Shell Letter

This module parses Maria Goeppert Mayer's original paper
*On Closed Shells in Nuclei. II*. The paper uses spins and magnetic moments
of odd-mass nuclei to motivate a strong spin-orbit level ordering, calculates
shell closures from that ordering, compares the calculated closure pattern
with the observed stability pattern, gives a qualified spin-orbit account of
that agreement, and retains the stated evidence and level-ordering
qualifications before interpreting shell-end isomerism.

The preceding Feenberg-Hammack-Nordheim letter shares journal page 1969.
Its discussion of competing schemes, Coulomb corrections, many-body theory,
and an unresolved spin-orbit mechanism is not part of Mayer's argument.

An effective central-field realization computes partner energies from a
common L.S coefficient. This reconstructs the assumed splitting, not a
microscopic force or radial calculation performed in the letter. The potential,
applicability, magnetic-moment extraction, and filling remain explicit inputs.
Lean checks their logical consequences and the qualified scope of the result.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Mayer1949

open PhysicsLogic.Framework

universe u

/-- Nuclear spin and an optional orbital assignment extracted from magnetic
moments are different observations. Absence of the latter is not an l-value. -/
structure SpinMomentRecord where
  protonNumber : Nat
  massNumber : Nat
  twiceNuclearSpin : Nat
  momentOrbitalL : Option Nat
  spinConfirmed : Bool
deriving DecidableEq, Repr

namespace SpinMomentRecord

/-- Conditional single-particle interpretation: the odd particle carries the
measured nuclear spin. A supplied moment assignment further restricts l. -/
def AllowsSpinHalfOrbital (record : SpinMomentRecord) (orbitalL : Nat) : Prop :=
  SpinHalfOrbitalPartnerRule record.twiceNuclearSpin orbitalL ∧
    ∀ assignedL, record.momentOrbitalL = some assignedL → orbitalL = assignedL

def DeterminesSpinHalfOrbital (record : SpinMomentRecord) (orbitalL : Nat) : Prop :=
  record.AllowsSpinHalfOrbital orbitalL ∧
    ∀ candidate, record.AllowsSpinHalfOrbital candidate → candidate = orbitalL

def sodium23Report : SpinMomentRecord := ⟨11, 23, 3, none, true⟩
def manganese55Report : SpinMomentRecord := ⟨25, 55, 5, none, true⟩
def cobalt59Report : SpinMomentRecord := ⟨27, 59, 7, some 4, true⟩
def niobium93Report : SpinMomentRecord := ⟨41, 93, 9, some 4, true⟩
def europium153Report : SpinMomentRecord := ⟨63, 153, 5, some 3, true⟩
def molybdenum95Report : SpinMomentRecord := ⟨42, 95, 1, none, false⟩

def HasReportedSpinDiscrepancy (record : SpinMomentRecord) (expectedTwiceJ : Nat) : Prop :=
  record.twiceNuclearSpin ≠ expectedTwiceJ

def HasConfirmedSpinDiscrepancy (record : SpinMomentRecord) (expectedTwiceJ : Nat) : Prop :=
  record.spinConfirmed = true ∧ record.HasReportedSpinDiscrepancy expectedTwiceJ

theorem a_supplied_moment_assignment_fixes_the_orbital_label
    (record : SpinMomentRecord) (assignedL candidate : Nat)
    (reported : record.momentOrbitalL = some assignedL)
    (compatible : record.AllowsSpinHalfOrbital candidate) : candidate = assignedL :=
  compatible.2 assignedL reported

theorem manganese_spin_allows_both_d_and_f_orbitals :
    manganese55Report.AllowsSpinHalfOrbital 2 ∧
      manganese55Report.AllowsSpinHalfOrbital 3 ∧
        (-1 : Int) ^ 2 ≠ (-1 : Int) ^ 3 := by
  refine ⟨⟨by norm_num [manganese55Report, SpinHalfOrbitalPartnerRule], ?_⟩,
    ⟨by norm_num [manganese55Report, SpinHalfOrbitalPartnerRule], ?_⟩, by decide⟩ <;>
    intro assignedL impossible <;> cases impossible

theorem manganese_spin_does_not_establish_an_f_five_half_assignment :
    manganese55Report.AllowsSpinHalfOrbital 3 ∧
      ¬manganese55Report.DeterminesSpinHalfOrbital 3 := by
  refine ⟨manganese_spin_allows_both_d_and_f_orbitals.2.1, ?_⟩
  intro determined
  have impossible := determined.2 2 manganese_spin_allows_both_d_and_f_orbitals.1
  omega

theorem cobalt_spin_agreement_does_not_supply_the_expected_f_orbital :
    cobalt59Report.twiceNuclearSpin = 7 ∧
      SpinHalfOrbitalPartnerRule 7 3 ∧
        cobalt59Report.AllowsSpinHalfOrbital 4 ∧
          ¬cobalt59Report.AllowsSpinHalfOrbital 3 := by
  norm_num [AllowsSpinHalfOrbital, cobalt59Report, SpinHalfOrbitalPartnerRule]

theorem europium_spin_agreement_does_not_supply_the_expected_d_orbital :
    europium153Report.twiceNuclearSpin = 5 ∧
      SpinHalfOrbitalPartnerRule 5 2 ∧
        europium153Report.AllowsSpinHalfOrbital 3 ∧
          ¬europium153Report.AllowsSpinHalfOrbital 2 := by
  norm_num [AllowsSpinHalfOrbital, europium153Report, SpinHalfOrbitalPartnerRule]

theorem niobium_report_selects_the_higher_j_g_partner :
    niobium93Report.DeterminesSpinHalfOrbital 4 ∧
      niobium93Report.twiceNuclearSpin = 2 * 4 + 1 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · norm_num [AllowsSpinHalfOrbital, niobium93Report, SpinHalfOrbitalPartnerRule]
  · intro candidate compatible
    exact compatible.2 4 rfl

theorem doubtful_molybdenum_spin_is_not_a_confirmed_assignment_exception :
    molybdenum95Report.HasReportedSpinDiscrepancy 5 ∧
      ¬molybdenum95Report.HasConfirmedSpinDiscrepancy 5 := by
  norm_num [HasReportedSpinDiscrepancy, HasConfirmedSpinDiscrepancy, molybdenum95Report]

end SpinMomentRecord

structure MayerTypes where
  NucleonSpecies : Type u
  LevelScheme : Type u
  CentralLevel : Type u
  Orbital : Type u
  Nucleus : Type u
  Observation : Type u
  Regime : Type u

inductive MayerShellTheory where
  | strongSpinOrbitIndependentParticleModel
deriving DecidableEq, Repr

inductive MayerShellWorld where
  | observedOddMassNuclei
deriving DecidableEq, Repr

/--
Typed witness naming Mayer's square-well, strong-spin-orbit, filling, and
empirical-assessment route. Its realization remains a proposition below.
-/
inductive MayerSpinOrbitClosureDerivation where
  | squareWellStrongSpinOrbitFillingAndAssessment
deriving DecidableEq, Repr

def commonHigherMagicClosures : Finset Nat :=
  {28, 50, 82, 126}

def mayerDisplayedClosures : Finset Nat :=
  {2, 8, 20, 28, 50, 82, 126}

/--
Paper-local physical vocabulary. Data fields identify levels, nuclei, and
schemes; physical, calculational, empirical, and interpretive assertions are
proposition-valued relations.
-/
structure ShellFramework (T : MayerTypes) where
  nucleons : T.NucleonSpecies
  squareWellScheme : T.LevelScheme
  strongSpinOrbitScheme : T.LevelScheme

  orbitalAngularMomentumOfLevel : T.Orbital → Nat
  twiceTotalAngularMomentumOfLevel : T.Orbital → Nat
  parentCentralLevelOf : T.Orbital → T.CentralLevel
  centralLevelBindingEnergyValueAt : T.LevelScheme → T.CentralLevel → Real
  spinOrbitCoefficientValueAt : T.LevelScheme → T.CentralLevel → Real

  fSevenHalf : T.Orbital
  fFiveHalf : T.Orbital
  pThreeHalf : T.Orbital
  pOneHalf : T.Orbital
  gNineHalf : T.Orbital
  gSevenHalf : T.Orbital
  dFiveHalf : T.Orbital
  dThreeHalf : T.Orbital
  threeSOneHalf : T.Orbital
  hElevenHalf : T.Orbital
  hNineHalf : T.Orbital
  iThirteenHalf : T.Orbital
  iElevenHalf : T.Orbital

  calcium48 : T.Nucleus
  sodium23 : T.Nucleus
  manganese55 : T.Nucleus
  cobalt59 : T.Nucleus
  niobium93 : T.Nucleus
  antimony121 : T.Nucleus
  antimony123 : T.Nucleus
  europium153 : T.Nucleus
  molybdenum95 : T.Nucleus
  thallium203 : T.Nucleus
  thallium205 : T.Nucleus
  bismuth209 : T.Nucleus
  lead207 : T.Nucleus

  spinMomentCompilation : T.Observation
  shellStabilityData : T.Observation
  nuclearShellRegime : T.Regime
  reportedSpinMomentRecordAt : T.Observation → T.Nucleus → Option SpinMomentRecord

  nuclearShellDescriptionValidAt :
    T.NucleonSpecies → T.Regime → Prop
  individualParticleDescriptionUsedAt :
    T.NucleonSpecies → T.Regime → Prop
  squareWellLevelOrderingAt :
    T.LevelScheme → T.NucleonSpecies → T.Regime → Prop
  spinAndMomentDataFavorHigherJAt :
    T.Observation → T.NucleonSpecies → T.Regime → Prop

  sameRadialNodeLevelsDoNotCrossWithoutSpinOrbitAt :
    T.LevelScheme → T.Regime → Prop
  noMajorNonSpinOrbitCrossingRequiredAt :
    T.LevelScheme → T.LevelScheme → T.Regime → Prop
  withinShellLevelsCloseInEnergyAt :
    T.LevelScheme → T.Regime → Prop
  exactTableOrderRequiredWithinShellAt :
    T.LevelScheme → T.Regime → Prop
  sameOrbitalAngularMomentumPartnerOrderMaintainedAt :
    T.LevelScheme → T.Regime → Prop
  highJLevelSeparatedFromParentGroupAt :
    T.Orbital → T.LevelScheme → T.Regime → Prop
  orbitalCapacityCalculatedAt :
    T.Orbital → Nat → T.LevelScheme → T.Regime → Prop
  orderedLevelFillingCalculatedAt :
    T.LevelScheme → Finset Nat → T.Regime → Prop
  displayedClosurePatternCalculatedAt :
    T.LevelScheme → Finset Nat → T.Regime → Prop
  higherMagicClosuresOccurAtSpinOrbitBreaksAt :
    T.LevelScheme → Finset Nat → T.Regime → Prop

  enhancedStabilityObservedAt :
    T.Observation → Finset Nat → T.Regime → Prop
  knownUnambiguousAssignmentsListedThroughAt :
    T.Observation → Nat → T.Regime → Prop
  assignmentDataBeyondBoundaryLimitedAt :
    T.Observation → Nat → T.Regime → Prop
  noAssignmentExceptionsReportedBeyondAt :
    T.Observation → Nat → T.Regime → Prop
  fSevenHalfAppearsAtTwentyOneAndTwentyThreeAt :
    T.Observation → T.Orbital → T.Regime → Prop
  fSevenHalfFilledAtTwentyEightAt :
    T.Orbital → T.LevelScheme → T.Regime → Prop
  calcium48StabilitySupportedBySubshellAt :
    T.Nucleus → T.Orbital → T.Regime → Prop
  firstGNineHalfAssignmentAtFortyOneAt :
    T.Observation → T.Nucleus → T.Orbital → T.Regime → Prop
  gNineHalfAssignmentsAtFortyNineAt :
    T.Observation → T.Orbital → T.Regime → Prop
  forbiddenOrbitalAbsenceSupportedAt :
    T.Observation → Finset Nat → T.Regime → Prop
  nearDegenerateCrossingIndicatedAt :
    T.Observation → T.Nucleus → T.Nucleus →
      T.Orbital → T.Orbital → T.LevelScheme → T.Regime → Prop
  highJLevelAppearsOnlyInPairsAt :
    T.Observation → T.Orbital → T.LevelScheme → T.Regime → Prop
  pairedFillingQualificationAcceptedAt :
    T.Orbital → T.LevelScheme → T.Regime → Prop
  shellAssignmentAgreementSatisfactoryAt :
    T.Observation → T.LevelScheme → T.Regime → Prop
  calculatedClosuresMatchObservedAt :
    Finset Nat → Finset Nat → T.Observation → T.Regime → Prop
  spinOrbitSchemeAccountsForObservedClosuresAt :
    T.LevelScheme → Finset Nat → Finset Nat →
      T.Observation → T.Regime → Prop

  adjacentHighSpinDifferencesNearShellEndAt :
    T.LevelScheme → T.Regime → Prop
  shellEndIsomerismExplainedAt :
    T.LevelScheme → T.Regime → Prop
  correspondingStatesExpectedDifferentParityAt :
    T.LevelScheme → T.Regime → Prop

  theoryUsesSelectedShellModelAt :
    MayerShellTheory →
      T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
        Finset Nat → Finset Nat → T.Regime → Prop
  selectedShellModelRepresentsWorldAt :
    T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
      Finset Nat → Finset Nat → T.Regime → MayerShellWorld → Prop
  theoryAcceptsSharedClaimAt :
    MayerShellTheory →
      T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
        Finset Nat → Finset Nat → T.Regime →
          SpinOrbitShellClosureClaim → Prop
  worldRealizesSharedClaimAt :
    MayerShellWorld →
      T.NucleonSpecies → T.LevelScheme → T.LevelScheme →
        Finset Nat → Finset Nat → T.Regime →
          SpinOrbitShellClosureClaim → Prop

namespace ShellFramework

variable {T : MayerTypes}

def SelectedSpinMomentReports (framework : ShellFramework T) : Prop :=
  framework.reportedSpinMomentRecordAt framework.spinMomentCompilation framework.sodium23 =
      some SpinMomentRecord.sodium23Report ∧
    framework.reportedSpinMomentRecordAt framework.spinMomentCompilation framework.manganese55 =
      some SpinMomentRecord.manganese55Report ∧
      framework.reportedSpinMomentRecordAt framework.spinMomentCompilation framework.cobalt59 =
        some SpinMomentRecord.cobalt59Report ∧
        framework.reportedSpinMomentRecordAt framework.spinMomentCompilation framework.niobium93 =
          some SpinMomentRecord.niobium93Report ∧
          framework.reportedSpinMomentRecordAt framework.spinMomentCompilation framework.europium153 =
            some SpinMomentRecord.europium153Report ∧
            framework.reportedSpinMomentRecordAt framework.spinMomentCompilation framework.molybdenum95 =
              some SpinMomentRecord.molybdenum95Report

def statedLowMassExceptionsRetainedAt (framework : ShellFramework T)
    (observation : T.Observation) (regime : T.Regime) : Prop :=
  regime = framework.nuclearShellRegime ∧
    framework.reportedSpinMomentRecordAt observation framework.sodium23 =
      some SpinMomentRecord.sodium23Report ∧
      framework.reportedSpinMomentRecordAt observation framework.manganese55 =
        some SpinMomentRecord.manganese55Report ∧
        SpinMomentRecord.sodium23Report.twiceNuclearSpin ≠ 5 ∧
          SpinMomentRecord.manganese55Report.twiceNuclearSpin ≠ 7

/-- The Co and Eu exceptions survive agreement of the measured spin with the
expected f7/2 and d5/2 spins: their moment-derived l-values disagree. -/
def listedAssignmentExceptionsRetainedAt (framework : ShellFramework T)
    (observation : T.Observation) (regime : T.Regime) : Prop :=
  framework.statedLowMassExceptionsRetainedAt observation regime ∧
    framework.reportedSpinMomentRecordAt observation framework.cobalt59 =
      some SpinMomentRecord.cobalt59Report ∧
      framework.reportedSpinMomentRecordAt observation framework.europium153 =
        some SpinMomentRecord.europium153Report ∧
        framework.reportedSpinMomentRecordAt observation framework.molybdenum95 =
          some SpinMomentRecord.molybdenum95Report ∧
          SpinMomentRecord.cobalt59Report.twiceNuclearSpin = 7 ∧
            ¬SpinMomentRecord.cobalt59Report.AllowsSpinHalfOrbital 3 ∧
              SpinMomentRecord.europium153Report.twiceNuclearSpin = 5 ∧
                ¬SpinMomentRecord.europium153Report.AllowsSpinHalfOrbital 2 ∧
                  SpinMomentRecord.molybdenum95Report.HasReportedSpinDiscrepancy 5 ∧
                    ¬SpinMomentRecord.molybdenum95Report.HasConfirmedSpinDiscrepancy 5

/-- Doubled-j form of the paper's j = l plus-or-minus 1/2 spin-orbit rule. -/
def JEqualsLPlusOrMinusHalf (twiceJ l : Nat) : Prop :=
  SpinHalfOrbitalPartnerRule twiceJ l

/-- A phenomenological central-field realization of the stated spin-orbit
splitting. The radial force and its coefficient are not derived here. -/
def centralFieldDoublet (framework : ShellFramework T)
    (scheme : T.LevelScheme) (orbital : T.Orbital) :
    SpinHalfCentralField.Doublet where
  orbitalL := framework.orbitalAngularMomentumOfLevel orbital
  centralEnergy :=
    -framework.centralLevelBindingEnergyValueAt scheme
      (framework.parentCentralLevelOf orbital)
  coefficient := framework.spinOrbitCoefficientValueAt scheme
    (framework.parentCentralLevelOf orbital)

/-- Binding energy has the opposite sign to the computed level energy;
the central binding value fixes the common energy reference. -/
def orbitalBindingEnergyValueAt (framework : ShellFramework T)
    (scheme : T.LevelScheme) (orbital : T.Orbital) : Real :=
  -SpinHalfCentralField.levelEnergy
    (framework.centralFieldDoublet scheme orbital).centralEnergy
    (framework.centralFieldDoublet scheme orbital).coefficient
    (framework.orbitalAngularMomentumOfLevel orbital)
    (framework.twiceTotalAngularMomentumOfLevel orbital)

def PhysicalSpinOrbitPairAt (framework : ShellFramework T)
    (scheme : T.LevelScheme) (higher lower : T.Orbital) : Prop :=
  framework.parentCentralLevelOf higher = framework.parentCentralLevelOf lower ∧
    framework.orbitalAngularMomentumOfLevel higher =
      framework.orbitalAngularMomentumOfLevel lower ∧
      framework.twiceTotalAngularMomentumOfLevel higher =
        2 * framework.orbitalAngularMomentumOfLevel higher + 1 ∧
        framework.twiceTotalAngularMomentumOfLevel lower + 1 =
          2 * framework.orbitalAngularMomentumOfLevel higher ∧
          framework.spinOrbitCoefficientValueAt scheme
            (framework.parentCentralLevelOf higher) ≠ 0

def spinOrbitPartnersSplitAt (framework : ShellFramework T)
    (central spinOrbit : T.LevelScheme) (nucleons : T.NucleonSpecies)
    (regime : T.Regime) : Prop :=
  central = framework.squareWellScheme ∧ spinOrbit = framework.strongSpinOrbitScheme ∧
    nucleons = framework.nucleons ∧ regime = framework.nuclearShellRegime ∧
      framework.PhysicalSpinOrbitPairAt spinOrbit framework.fSevenHalf framework.fFiveHalf ∧
        framework.PhysicalSpinOrbitPairAt spinOrbit framework.gNineHalf framework.gSevenHalf ∧
          framework.PhysicalSpinOrbitPairAt spinOrbit framework.hElevenHalf framework.hNineHalf ∧
            framework.PhysicalSpinOrbitPairAt spinOrbit framework.iThirteenHalf framework.iElevenHalf

theorem physical_pair_has_positive_orbital_angular_momentum
    (framework : ShellFramework T) (scheme : T.LevelScheme) (higher lower : T.Orbital)
    (pair : framework.PhysicalSpinOrbitPairAt scheme higher lower) :
    0 < framework.orbitalAngularMomentumOfLevel higher := by
  have lowerJ := pair.2.2.2.1
  omega

theorem binding_energies_are_the_same_interaction_doublet
    (framework : ShellFramework T) (scheme : T.LevelScheme) (higher lower : T.Orbital)
    (pair : framework.PhysicalSpinOrbitPairAt scheme higher lower) :
    framework.orbitalBindingEnergyValueAt scheme higher =
        -(framework.centralFieldDoublet scheme higher).higherEnergy ∧
      framework.orbitalBindingEnergyValueAt scheme lower =
        -(framework.centralFieldDoublet scheme higher).lowerEnergy := by
  rcases pair with ⟨parent, orbitalL, higherJ, lowerJ, _⟩
  have lowerValue : framework.twiceTotalAngularMomentumOfLevel lower =
      2 * framework.orbitalAngularMomentumOfLevel higher - 1 := by omega
  constructor
  · simp only [orbitalBindingEnergyValueAt, SpinHalfCentralField.Doublet.higherEnergy,
      SpinHalfCentralField.Doublet.higherTwiceJ, centralFieldDoublet, higherJ]
  · simp only [orbitalBindingEnergyValueAt, SpinHalfCentralField.Doublet.lowerEnergy,
      SpinHalfCentralField.Doublet.lowerTwiceJ, centralFieldDoublet,
      ← parent, ← orbitalL, lowerValue]

theorem physical_partner_pair_exhibits_nonvacuous_interaction_spectrum
    (framework : ShellFramework T) (scheme : T.LevelScheme) (higher lower : T.Orbital)
    (pair : framework.PhysicalSpinOrbitPairAt scheme higher lower) :
    (framework.centralFieldDoublet scheme higher).NonvacuousSpinOrbitDoublet :=
  (framework.centralFieldDoublet scheme higher).nonzero_coupling_realizes_nonvacuous_doublet
    (framework.physical_pair_has_positive_orbital_angular_momentum scheme higher lower pair)
    pair.2.2.2.2

theorem favored_binding_order_fixes_the_sign_of_the_interaction
    (framework : ShellFramework T) (scheme : T.LevelScheme) (higher lower : T.Orbital)
    (pair : framework.PhysicalSpinOrbitPairAt scheme higher lower)
    (favored : framework.orbitalBindingEnergyValueAt scheme lower <
      framework.orbitalBindingEnergyValueAt scheme higher) :
    framework.spinOrbitCoefficientValueAt scheme (framework.parentCentralLevelOf higher) < 0 := by
  obtain ⟨higherEnergy, lowerEnergy⟩ :=
    framework.binding_energies_are_the_same_interaction_doublet scheme higher lower pair
  rw [higherEnergy, lowerEnergy] at favored
  exact ((framework.centralFieldDoublet scheme higher).higher_j_is_lower_iff_negative_coupling
    (framework.physical_pair_has_positive_orbital_angular_momentum scheme higher lower pair)).mp
    (by linarith)

/-- Mayer's spin-orbit partner splitting is the actual binding-energy gain
of the higher-j state relative to its same-l lower-j partner. -/
def spinOrbitPartnerBindingGapValueAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme) (higherJ lowerJ : T.Orbital) : Real :=
  framework.orbitalBindingEnergyValueAt scheme higherJ -
    framework.orbitalBindingEnergyValueAt scheme lowerJ

/-- Favoring a spin-orbit partner means shared orbital angular momentum,
strictly larger total angular momentum, and strictly larger binding energy. -/
def higherJPartnerFavoredAt
    (framework : ShellFramework T)
    (higherJ lowerJ : T.Orbital)
    (scheme : T.LevelScheme) (regime : T.Regime) : Prop :=
  scheme = framework.strongSpinOrbitScheme ∧
    regime = framework.nuclearShellRegime ∧
      framework.orbitalAngularMomentumOfLevel higherJ =
        framework.orbitalAngularMomentumOfLevel lowerJ ∧
        framework.twiceTotalAngularMomentumOfLevel lowerJ <
          framework.twiceTotalAngularMomentumOfLevel higherJ ∧
          framework.orbitalBindingEnergyValueAt scheme lowerJ <
            framework.orbitalBindingEnergyValueAt scheme higherJ

/-- Mayer's stated increase with angular momentum is actual strict growth of
the positive f, g, h, and i higher-j binding-energy splittings. -/
def strongSpinOrbitCouplingIncreasingWithAngularMomentumAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme) (nucleons : T.NucleonSpecies)
    (regime : T.Regime) : Prop :=
  scheme = framework.strongSpinOrbitScheme ∧
    nucleons = framework.nucleons ∧
      regime = framework.nuclearShellRegime ∧
        framework.orbitalAngularMomentumOfLevel framework.fSevenHalf <
          framework.orbitalAngularMomentumOfLevel framework.gNineHalf ∧
          framework.orbitalAngularMomentumOfLevel framework.gNineHalf <
            framework.orbitalAngularMomentumOfLevel framework.hElevenHalf ∧
            framework.orbitalAngularMomentumOfLevel framework.hElevenHalf <
              framework.orbitalAngularMomentumOfLevel framework.iThirteenHalf ∧
              0 < framework.spinOrbitPartnerBindingGapValueAt
                scheme framework.fSevenHalf framework.fFiveHalf ∧
                framework.spinOrbitPartnerBindingGapValueAt
                    scheme framework.fSevenHalf framework.fFiveHalf <
                  framework.spinOrbitPartnerBindingGapValueAt
                    scheme framework.gNineHalf framework.gSevenHalf ∧
                  framework.spinOrbitPartnerBindingGapValueAt
                      scheme framework.gNineHalf framework.gSevenHalf <
                    framework.spinOrbitPartnerBindingGapValueAt
                      scheme framework.hElevenHalf framework.hNineHalf ∧
                    framework.spinOrbitPartnerBindingGapValueAt
                        scheme framework.hElevenHalf framework.hNineHalf <
                      framework.spinOrbitPartnerBindingGapValueAt
                        scheme framework.iThirteenHalf framework.iElevenHalf

/-- The selected f, g, h, and i partner pairs retain their common orbital
angular momenta rather than relying on spectroscopic names alone. -/
def SelectedPartnerOrbitalAngularMomentaAt
    (framework : ShellFramework T) : Prop :=
  framework.orbitalAngularMomentumOfLevel framework.fSevenHalf = 3 ∧
    framework.orbitalAngularMomentumOfLevel framework.fFiveHalf = 3 ∧
      framework.orbitalAngularMomentumOfLevel framework.gNineHalf = 4 ∧
        framework.orbitalAngularMomentumOfLevel framework.gSevenHalf = 4 ∧
          framework.orbitalAngularMomentumOfLevel framework.hElevenHalf = 5 ∧
            framework.orbitalAngularMomentumOfLevel framework.hNineHalf = 5 ∧
              framework.orbitalAngularMomentumOfLevel
                  framework.iThirteenHalf = 6 ∧
                framework.orbitalAngularMomentumOfLevel
                  framework.iElevenHalf = 6

/-- Table I's half-integral labels are stored as doubled total angular
momenta, keeping the arithmetic content separate from the orbital names. -/
def SelectedPartnerTwiceJValuesAt
    (framework : ShellFramework T) : Prop :=
  framework.twiceTotalAngularMomentumOfLevel framework.fSevenHalf = 7 ∧
    framework.twiceTotalAngularMomentumOfLevel framework.fFiveHalf = 5 ∧
      framework.twiceTotalAngularMomentumOfLevel framework.gNineHalf = 9 ∧
        framework.twiceTotalAngularMomentumOfLevel framework.gSevenHalf = 7 ∧
          framework.twiceTotalAngularMomentumOfLevel framework.hElevenHalf = 11 ∧
            framework.twiceTotalAngularMomentumOfLevel framework.hNineHalf = 9 ∧
              framework.twiceTotalAngularMomentumOfLevel
                  framework.iThirteenHalf = 13 ∧
                framework.twiceTotalAngularMomentumOfLevel
                  framework.iElevenHalf = 11

/-- Mayer's Table I is explicitly ordered by decreasing binding energy. Its
four selected higher-j partners therefore have greater binding energy than
their respective lower-j partners in the spin-orbit scheme. -/
def SelectedHigherJBindingEnergyInequalitiesAt
    (framework : ShellFramework T) : Prop :=
  framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.fFiveHalf <
    framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.fSevenHalf ∧
  framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.gSevenHalf <
    framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.gNineHalf ∧
  framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.hNineHalf <
    framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.hElevenHalf ∧
  framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.iElevenHalf <
    framework.orbitalBindingEnergyValueAt
      framework.strongSpinOrbitScheme framework.iThirteenHalf

/-- A favored partner must have both genuinely larger total angular momentum
and genuinely larger binding energy; a spectroscopic name is insufficient. -/
def HigherJPartnerBindingEnergyOrderAt
    (framework : ShellFramework T)
    (higherJ lowerJ : T.Orbital) : Prop :=
  framework.twiceTotalAngularMomentumOfLevel lowerJ <
      framework.twiceTotalAngularMomentumOfLevel higherJ ∧
    framework.orbitalBindingEnergyValueAt
        framework.strongSpinOrbitScheme lowerJ <
      framework.orbitalBindingEnergyValueAt
        framework.strongSpinOrbitScheme higherJ

def SelectedHigherJBindingEnergyOrdersAt
    (framework : ShellFramework T) : Prop :=
  framework.HigherJPartnerBindingEnergyOrderAt
      framework.fSevenHalf framework.fFiveHalf ∧
    framework.HigherJPartnerBindingEnergyOrderAt
        framework.gNineHalf framework.gSevenHalf ∧
      framework.HigherJPartnerBindingEnergyOrderAt
          framework.hElevenHalf framework.hNineHalf ∧
        framework.HigherJPartnerBindingEnergyOrderAt
          framework.iThirteenHalf framework.iElevenHalf

def SelectedPartnersSatisfySpinOrbitRuleAt
    (framework : ShellFramework T) : Prop :=
  JEqualsLPlusOrMinusHalf
      (framework.twiceTotalAngularMomentumOfLevel framework.fSevenHalf)
      (framework.orbitalAngularMomentumOfLevel framework.fSevenHalf) ∧
    JEqualsLPlusOrMinusHalf
        (framework.twiceTotalAngularMomentumOfLevel framework.fFiveHalf)
        (framework.orbitalAngularMomentumOfLevel framework.fFiveHalf) ∧
      JEqualsLPlusOrMinusHalf
          (framework.twiceTotalAngularMomentumOfLevel framework.gNineHalf)
          (framework.orbitalAngularMomentumOfLevel framework.gNineHalf) ∧
        JEqualsLPlusOrMinusHalf
            (framework.twiceTotalAngularMomentumOfLevel framework.gSevenHalf)
            (framework.orbitalAngularMomentumOfLevel framework.gSevenHalf) ∧
          JEqualsLPlusOrMinusHalf
              (framework.twiceTotalAngularMomentumOfLevel
                framework.hElevenHalf)
              (framework.orbitalAngularMomentumOfLevel
                framework.hElevenHalf) ∧
            JEqualsLPlusOrMinusHalf
                (framework.twiceTotalAngularMomentumOfLevel
                  framework.hNineHalf)
                (framework.orbitalAngularMomentumOfLevel
                  framework.hNineHalf) ∧
              JEqualsLPlusOrMinusHalf
                  (framework.twiceTotalAngularMomentumOfLevel
                    framework.iThirteenHalf)
                  (framework.orbitalAngularMomentumOfLevel
                    framework.iThirteenHalf) ∧
                JEqualsLPlusOrMinusHalf
                    (framework.twiceTotalAngularMomentumOfLevel
                      framework.iElevenHalf)
                    (framework.orbitalAngularMomentumOfLevel
                      framework.iElevenHalf)

/--
Table I's "No. of states" column is the spin-orbit multiplicity
`2 j + 1`. Since the paper-local total angular momentum is stored as
`twiceJ = 2 j`, the value-level formula is `twiceJ + 1 = capacity`.
The calculated-capacity predicate remains explicit: the arithmetic does not
pretend to perform the physical level-ordering calculation.
-/
def TableOneHighJCapacityFormulaAt
    (framework : ShellFramework T)
    (orbital : T.Orbital) (capacity : Nat) : Prop :=
  framework.orbitalCapacityCalculatedAt
      orbital capacity framework.strongSpinOrbitScheme
        framework.nuclearShellRegime ∧
    framework.twiceTotalAngularMomentumOfLevel orbital + 1 = capacity

/--
Physical Review 75 (1949), p. 1969, Table I: the separated high-j rows have
`f7/2 -> 8`, `g9/2 -> 10`, `h11/2 -> 12`, and
`i13/2 -> 14` states. The four equalities are tied to the same
paper-local orbitals used by the filling route.
-/
def TableOneSelectedHighJCapacityFormulaeAt
    (framework : ShellFramework T) : Prop :=
  framework.TableOneHighJCapacityFormulaAt framework.fSevenHalf 8 ∧
    framework.TableOneHighJCapacityFormulaAt framework.gNineHalf 10 ∧
      framework.TableOneHighJCapacityFormulaAt framework.hElevenHalf 12 ∧
        framework.TableOneHighJCapacityFormulaAt framework.iThirteenHalf 14

theorem selected_high_j_twice_j_values_and_capacities_retain_table_one_formulae
    (framework : ShellFramework T)
    (jValues : framework.SelectedPartnerTwiceJValuesAt)
    (fCapacity :
      framework.orbitalCapacityCalculatedAt
        framework.fSevenHalf 8 framework.strongSpinOrbitScheme
          framework.nuclearShellRegime)
    (gCapacity :
      framework.orbitalCapacityCalculatedAt
        framework.gNineHalf 10 framework.strongSpinOrbitScheme
          framework.nuclearShellRegime)
    (hCapacity :
      framework.orbitalCapacityCalculatedAt
        framework.hElevenHalf 12 framework.strongSpinOrbitScheme
          framework.nuclearShellRegime)
    (iCapacity :
      framework.orbitalCapacityCalculatedAt
        framework.iThirteenHalf 14 framework.strongSpinOrbitScheme
          framework.nuclearShellRegime) :
    framework.TableOneSelectedHighJCapacityFormulaeAt := by
  rcases jValues with
    ⟨fSevenJ, _fFiveJ, gNineJ, _gSevenJ,
      hElevenJ, _hNineJ, iThirteenJ, _iElevenJ⟩
  exact
    ⟨⟨fCapacity, by simp [fSevenJ]⟩,
      ⟨gCapacity, by simp [gNineJ]⟩,
      ⟨hCapacity, by simp [hElevenJ]⟩,
      ⟨iCapacity, by simp [iThirteenJ]⟩⟩

def SpinEvidenceSetup (framework : ShellFramework T) : Prop :=
  framework.nuclearShellDescriptionValidAt
      framework.nucleons framework.nuclearShellRegime ∧
    framework.SelectedSpinMomentReports

def SpinEvidenceCalculation (framework : ShellFramework T) : Prop :=
  framework.SpinEvidenceSetup →
    framework.spinAndMomentDataFavorHigherJAt
        framework.spinMomentCompilation framework.nucleons
          framework.nuclearShellRegime

theorem selected_spin_reports_retain_the_low_mass_discrepancies
    (framework : ShellFramework T) (reports : framework.SelectedSpinMomentReports) :
    framework.statedLowMassExceptionsRetainedAt
      framework.spinMomentCompilation framework.nuclearShellRegime :=
  ⟨rfl, reports.1, reports.2.1, by decide, by decide⟩

theorem selected_moment_reports_retain_exceptions_despite_matching_spins
    (framework : ShellFramework T) (reports : framework.SelectedSpinMomentReports) :
    framework.listedAssignmentExceptionsRetainedAt
      framework.spinMomentCompilation framework.nuclearShellRegime :=
  ⟨framework.selected_spin_reports_retain_the_low_mass_discrepancies reports,
    reports.2.2.1, reports.2.2.2.2.1, reports.2.2.2.2.2, rfl,
    SpinMomentRecord.cobalt_spin_agreement_does_not_supply_the_expected_f_orbital.2.2.2,
    rfl, SpinMomentRecord.europium_spin_agreement_does_not_supply_the_expected_d_orbital.2.2.2,
    SpinMomentRecord.doubtful_molybdenum_spin_is_not_a_confirmed_assignment_exception⟩

def EstablishedSpinEvidence (framework : ShellFramework T) : Prop :=
  framework.SpinEvidenceSetup ∧
    framework.spinAndMomentDataFavorHigherJAt
        framework.spinMomentCompilation framework.nucleons
          framework.nuclearShellRegime ∧
      framework.statedLowMassExceptionsRetainedAt
        framework.spinMomentCompilation framework.nuclearShellRegime

theorem odd_nucleus_data_support_high_j_ordering_with_stated_exceptions
    (framework : ShellFramework T)
    (setup : framework.SpinEvidenceSetup)
    (calculation : framework.SpinEvidenceCalculation) :
    framework.EstablishedSpinEvidence := by
  exact ⟨setup, calculation setup,
    framework.selected_spin_reports_retain_the_low_mass_discrepancies setup.2⟩

theorem established_spin_evidence_preserves_partial_orbital_information
    (framework : ShellFramework T) (evidence : framework.EstablishedSpinEvidence) :
    framework.SelectedSpinMomentReports ∧
      SpinMomentRecord.manganese55Report.AllowsSpinHalfOrbital 3 ∧
        ¬SpinMomentRecord.manganese55Report.DeterminesSpinHalfOrbital 3 ∧
          SpinMomentRecord.niobium93Report.DeterminesSpinHalfOrbital 4 :=
  ⟨evidence.1.2,
    SpinMomentRecord.manganese_spin_does_not_establish_an_f_five_half_assignment.1,
    SpinMomentRecord.manganese_spin_does_not_establish_an_f_five_half_assignment.2,
    SpinMomentRecord.niobium_report_selects_the_higher_j_g_partner.1⟩

def ShellClosureSetup (framework : ShellFramework T) : Prop :=
  framework.nuclearShellDescriptionValidAt
      framework.nucleons framework.nuclearShellRegime ∧
    framework.individualParticleDescriptionUsedAt
        framework.nucleons framework.nuclearShellRegime ∧
      framework.squareWellLevelOrderingAt
          framework.squareWellScheme framework.nucleons
            framework.nuclearShellRegime ∧
        framework.sameRadialNodeLevelsDoNotCrossWithoutSpinOrbitAt
          framework.squareWellScheme framework.nuclearShellRegime

def LevelOrderQualification (framework : ShellFramework T) : Prop :=
  framework.withinShellLevelsCloseInEnergyAt
      framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
    ¬framework.exactTableOrderRequiredWithinShellAt
        framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
      framework.sameOrbitalAngularMomentumPartnerOrderMaintainedAt
        framework.strongSpinOrbitScheme framework.nuclearShellRegime

theorem within_shell_close_levels_qualify_table_order_without_erasing_partner_order
    (framework : ShellFramework T)
    (qualification : framework.LevelOrderQualification) :
    framework.withinShellLevelsCloseInEnergyAt
        framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
      ¬framework.exactTableOrderRequiredWithinShellAt
          framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
        framework.sameOrbitalAngularMomentumPartnerOrderMaintainedAt
          framework.strongSpinOrbitScheme framework.nuclearShellRegime :=
  qualification

/-- The output of Mayer's strong-spin-orbit level-ordering stage. Keeping
this output named prevents the later filling calculation from consuming only
the bare fact that partners split while silently dropping the higher-j
ordering that selects the separated levels. -/
def SpinOrbitLevelOrderOutputs (framework : ShellFramework T) : Prop :=
  framework.strongSpinOrbitCouplingIncreasingWithAngularMomentumAt
      framework.strongSpinOrbitScheme framework.nucleons
        framework.nuclearShellRegime ∧
    framework.spinOrbitPartnersSplitAt
        framework.squareWellScheme framework.strongSpinOrbitScheme
          framework.nucleons framework.nuclearShellRegime ∧
      framework.SelectedPartnerOrbitalAngularMomentaAt ∧
        framework.SelectedPartnerTwiceJValuesAt ∧
          framework.higherJPartnerFavoredAt
              framework.fSevenHalf framework.fFiveHalf
                framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
            framework.higherJPartnerFavoredAt
                framework.gNineHalf framework.gSevenHalf
                  framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
              framework.higherJPartnerFavoredAt
                framework.hElevenHalf framework.hNineHalf
                  framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
              framework.higherJPartnerFavoredAt
                  framework.iThirteenHalf framework.iElevenHalf
                    framework.strongSpinOrbitScheme
                      framework.nuclearShellRegime ∧
                framework.noMajorNonSpinOrbitCrossingRequiredAt
                  framework.squareWellScheme framework.strongSpinOrbitScheme
                    framework.nuclearShellRegime ∧
                  framework.SelectedHigherJBindingEnergyInequalitiesAt

def SpinOrbitLevelCalculation (framework : ShellFramework T) : Prop :=
  framework.ShellClosureSetup →
    framework.SpinOrbitLevelOrderOutputs

theorem strong_spin_orbit_calculation_establishes_level_order_outputs
    (framework : ShellFramework T)
    (setup : framework.ShellClosureSetup)
    (calculation : framework.SpinOrbitLevelCalculation) :
    framework.SpinOrbitLevelOrderOutputs :=
  calculation setup

/-- The actual p. 1969 higher-j preference follows from the selected doubled-j
values and strict binding-energy inequalities, not from favored-level names. -/
theorem level_order_derives_higher_j_partner_binding_energy_preferences
    (framework : ShellFramework T)
    (levelOrder : framework.SpinOrbitLevelOrderOutputs) :
    framework.SelectedHigherJBindingEnergyOrdersAt := by
  rcases levelOrder with
    ⟨_strongCoupling, _partnersSplit, _orbitalMomenta, jValues,
      _fHigher, _gHigher, _hHigher, _iHigher, _noMajorCrossing,
      bindingInequalities⟩
  rcases jValues with
    ⟨fSevenJ, fFiveJ, gNineJ, gSevenJ,
      hElevenJ, hNineJ, iThirteenJ, iElevenJ⟩
  rcases bindingInequalities with ⟨fBinding, gBinding, hBinding, iBinding⟩
  exact
    ⟨⟨by omega, fBinding⟩, ⟨by omega, gBinding⟩,
      ⟨by omega, hBinding⟩, ⟨by omega, iBinding⟩⟩

/-- Mayer's strong-coupling premise retains real, positive, strictly growing
f/g/h/i binding-energy splittings instead of a named monotonicity label. -/
theorem level_order_retains_strictly_increasing_spin_orbit_binding_gaps
    (framework : ShellFramework T)
    (levelOrder : framework.SpinOrbitLevelOrderOutputs) :
    0 < framework.spinOrbitPartnerBindingGapValueAt
        framework.strongSpinOrbitScheme
          framework.fSevenHalf framework.fFiveHalf ∧
      framework.spinOrbitPartnerBindingGapValueAt
          framework.strongSpinOrbitScheme
            framework.fSevenHalf framework.fFiveHalf <
        framework.spinOrbitPartnerBindingGapValueAt
          framework.strongSpinOrbitScheme
            framework.gNineHalf framework.gSevenHalf ∧
        framework.spinOrbitPartnerBindingGapValueAt
            framework.strongSpinOrbitScheme
              framework.gNineHalf framework.gSevenHalf <
          framework.spinOrbitPartnerBindingGapValueAt
            framework.strongSpinOrbitScheme
              framework.hElevenHalf framework.hNineHalf ∧
          framework.spinOrbitPartnerBindingGapValueAt
              framework.strongSpinOrbitScheme
                framework.hElevenHalf framework.hNineHalf <
            framework.spinOrbitPartnerBindingGapValueAt
              framework.strongSpinOrbitScheme
                framework.iThirteenHalf framework.iElevenHalf := by
  rcases levelOrder.1 with
    ⟨_scheme, _species, _regime, _fLessG, _gLessH, _hLessI,
      fPositive, fLessG, gLessH, hLessI⟩
  exact ⟨fPositive, fLessG, gLessH, hLessI⟩

/-- Every favored paper-local partner really shares its orbital angular
momentum and has a positive actual spin-orbit binding-energy gap. -/
theorem favored_partner_has_same_orbital_l_and_positive_binding_gap
    (framework : ShellFramework T)
    (higherJ lowerJ : T.Orbital)
    (favored : framework.higherJPartnerFavoredAt
      higherJ lowerJ framework.strongSpinOrbitScheme
        framework.nuclearShellRegime) :
    framework.orbitalAngularMomentumOfLevel higherJ =
        framework.orbitalAngularMomentumOfLevel lowerJ ∧
      0 < framework.spinOrbitPartnerBindingGapValueAt
        framework.strongSpinOrbitScheme higherJ lowerJ := by
  exact ⟨favored.2.2.1, sub_pos.mpr favored.2.2.2.2⟩

/-- Table I's ordered filling is kept separate from the set-valued closure
readout. This bridge records the paper-local assembly rather than allowing
the displayed sequence to enter the route as an untracked conclusion. -/
def OrderedFillingAssemblesDisplayedClosuresAt
    (framework : ShellFramework T) : Prop :=
  framework.orderedLevelFillingCalculatedAt
      framework.strongSpinOrbitScheme mayerDisplayedClosures
        framework.nuclearShellRegime →
    framework.displayedClosurePatternCalculatedAt
      framework.strongSpinOrbitScheme mayerDisplayedClosures
        framework.nuclearShellRegime

/-- The shared Mayer/HJS route uses only the higher closures. Mayer's
common pattern is a checked projection of her full displayed shell sequence,
not a second independent filling result. -/
def ProjectedCommonHigherClosurePatternAt
    (framework : ShellFramework T)
    (scheme : T.LevelScheme)
    (pattern : Finset Nat)
    (regime : T.Regime) : Prop :=
  framework.displayedClosurePatternCalculatedAt
      scheme mayerDisplayedClosures regime ∧
    ((mayerDisplayedClosures.erase 2).erase 8).erase 20 = pattern

def ShellFillingCalculation (framework : ShellFramework T) : Prop :=
  framework.ShellClosureSetup →
    framework.SpinOrbitLevelOrderOutputs →
      framework.highJLevelSeparatedFromParentGroupAt
          framework.fSevenHalf framework.strongSpinOrbitScheme
            framework.nuclearShellRegime ∧
        framework.highJLevelSeparatedFromParentGroupAt
            framework.gNineHalf framework.strongSpinOrbitScheme
              framework.nuclearShellRegime ∧
          framework.highJLevelSeparatedFromParentGroupAt
              framework.hElevenHalf framework.strongSpinOrbitScheme
                framework.nuclearShellRegime ∧
            framework.highJLevelSeparatedFromParentGroupAt
                framework.iThirteenHalf framework.strongSpinOrbitScheme
                  framework.nuclearShellRegime ∧
              framework.orbitalCapacityCalculatedAt
                  framework.fSevenHalf 8 framework.strongSpinOrbitScheme
                    framework.nuclearShellRegime ∧
                framework.orbitalCapacityCalculatedAt
                    framework.gNineHalf 10 framework.strongSpinOrbitScheme
                      framework.nuclearShellRegime ∧
                  framework.orbitalCapacityCalculatedAt
                      framework.hElevenHalf 12 framework.strongSpinOrbitScheme
                        framework.nuclearShellRegime ∧
                    framework.orbitalCapacityCalculatedAt
                        framework.iThirteenHalf 14
                          framework.strongSpinOrbitScheme
                            framework.nuclearShellRegime ∧
                      framework.orderedLevelFillingCalculatedAt
                          framework.strongSpinOrbitScheme
                            mayerDisplayedClosures
                              framework.nuclearShellRegime ∧
                        framework.OrderedFillingAssemblesDisplayedClosuresAt ∧
                          framework.higherMagicClosuresOccurAtSpinOrbitBreaksAt
                            framework.strongSpinOrbitScheme
                              commonHigherMagicClosures
                                framework.nuclearShellRegime

def EstablishedShellClosure (framework : ShellFramework T) : Prop :=
  framework.ShellClosureSetup ∧
    framework.LevelOrderQualification ∧
      framework.strongSpinOrbitCouplingIncreasingWithAngularMomentumAt
          framework.strongSpinOrbitScheme framework.nucleons
            framework.nuclearShellRegime ∧
        framework.spinOrbitPartnersSplitAt
            framework.squareWellScheme framework.strongSpinOrbitScheme
              framework.nucleons framework.nuclearShellRegime ∧
        framework.SelectedPartnerOrbitalAngularMomentaAt ∧
          framework.SelectedPartnerTwiceJValuesAt ∧
            framework.higherJPartnerFavoredAt
                framework.fSevenHalf framework.fFiveHalf
                  framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
              framework.higherJPartnerFavoredAt
                  framework.gNineHalf framework.gSevenHalf
                    framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
                framework.higherJPartnerFavoredAt
                    framework.hElevenHalf framework.hNineHalf
                      framework.strongSpinOrbitScheme
                        framework.nuclearShellRegime ∧
                  framework.higherJPartnerFavoredAt
                      framework.iThirteenHalf framework.iElevenHalf
                        framework.strongSpinOrbitScheme
                          framework.nuclearShellRegime ∧
                    framework.noMajorNonSpinOrbitCrossingRequiredAt
                      framework.squareWellScheme framework.strongSpinOrbitScheme
                        framework.nuclearShellRegime ∧
                  framework.highJLevelSeparatedFromParentGroupAt
                      framework.fSevenHalf framework.strongSpinOrbitScheme
                        framework.nuclearShellRegime ∧
                    framework.highJLevelSeparatedFromParentGroupAt
                        framework.gNineHalf framework.strongSpinOrbitScheme
                          framework.nuclearShellRegime ∧
                      framework.highJLevelSeparatedFromParentGroupAt
                          framework.hElevenHalf framework.strongSpinOrbitScheme
                            framework.nuclearShellRegime ∧
                        framework.highJLevelSeparatedFromParentGroupAt
                            framework.iThirteenHalf
                              framework.strongSpinOrbitScheme
                                framework.nuclearShellRegime ∧
                framework.orbitalCapacityCalculatedAt
                    framework.fSevenHalf 8 framework.strongSpinOrbitScheme
                      framework.nuclearShellRegime ∧
                  framework.orbitalCapacityCalculatedAt
                      framework.gNineHalf 10 framework.strongSpinOrbitScheme
                        framework.nuclearShellRegime ∧
                    framework.orbitalCapacityCalculatedAt
                        framework.hElevenHalf 12 framework.strongSpinOrbitScheme
                          framework.nuclearShellRegime ∧
                      framework.orbitalCapacityCalculatedAt
                          framework.iThirteenHalf 14
                            framework.strongSpinOrbitScheme
                              framework.nuclearShellRegime ∧
                        framework.orderedLevelFillingCalculatedAt
                            framework.strongSpinOrbitScheme
                              mayerDisplayedClosures
                                framework.nuclearShellRegime ∧
                          framework.displayedClosurePatternCalculatedAt
                              framework.strongSpinOrbitScheme
                                mayerDisplayedClosures
                                  framework.nuclearShellRegime ∧
                            framework.ProjectedCommonHigherClosurePatternAt
                              framework.strongSpinOrbitScheme
                                commonHigherMagicClosures
                                  framework.nuclearShellRegime ∧
                              framework.higherMagicClosuresOccurAtSpinOrbitBreaksAt
                                framework.strongSpinOrbitScheme
                                  commonHigherMagicClosures
                                    framework.nuclearShellRegime ∧
                              framework.TableOneSelectedHighJCapacityFormulaeAt ∧
                                framework.SelectedHigherJBindingEnergyOrdersAt

theorem established_level_order_and_filling_yield_higher_magic_closures
    (framework : ShellFramework T)
    (setup : framework.ShellClosureSetup)
    (orderQualification : framework.LevelOrderQualification)
    (levelOrder : framework.SpinOrbitLevelOrderOutputs)
    (bindingOrder : framework.SelectedHigherJBindingEnergyOrdersAt)
    (fillingCalculation : framework.ShellFillingCalculation) :
    framework.EstablishedShellClosure := by
  have fillingOutputs := fillingCalculation setup levelOrder
  rcases levelOrder with
    ⟨strongCoupling, partnersSplit, orbitalMomenta, jValues,
      fHigher, gHigher, hHigher, iHigher, noMajorCrossing,
      _bindingInequalities⟩
  rcases fillingOutputs with
    ⟨fSeparated, gSeparated, hSeparated, iSeparated,
      fCapacity, gCapacity, hCapacity, iCapacity,
      orderedFilling, assembly, higherClosures⟩
  have tableOneFormulae :=
    framework
      |>.selected_high_j_twice_j_values_and_capacities_retain_table_one_formulae
        jValues fCapacity gCapacity hCapacity iCapacity
  have displayedClosures := assembly orderedFilling
  have projected :
      framework.ProjectedCommonHigherClosurePatternAt
        framework.strongSpinOrbitScheme commonHigherMagicClosures
          framework.nuclearShellRegime :=
    ⟨displayedClosures, by decide⟩
  exact
    ⟨setup, orderQualification, strongCoupling, partnersSplit,
      orbitalMomenta, jValues, fHigher, gHigher, hHigher, iHigher,
      noMajorCrossing,
      fSeparated, gSeparated, hSeparated, iSeparated,
      fCapacity, gCapacity, hCapacity, iCapacity,
      orderedFilling, displayedClosures, projected, higherClosures,
      tableOneFormulae, bindingOrder⟩

theorem strong_spin_orbit_ordering_and_filling_yield_higher_magic_closures
    (framework : ShellFramework T)
    (setup : framework.ShellClosureSetup)
    (orderQualification : framework.LevelOrderQualification)
    (levelCalculation : framework.SpinOrbitLevelCalculation)
    (fillingCalculation : framework.ShellFillingCalculation) :
    framework.EstablishedShellClosure := by
  have levelOrder :=
    framework.strong_spin_orbit_calculation_establishes_level_order_outputs
      setup levelCalculation
  exact
    framework.established_level_order_and_filling_yield_higher_magic_closures
      setup orderQualification levelOrder
        (framework.level_order_derives_higher_j_partner_binding_energy_preferences
          levelOrder)
        fillingCalculation

theorem selected_partner_quantum_numbers_realize_j_equals_l_plus_or_minus_half
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure) :
    framework.SelectedPartnersSatisfySpinOrbitRuleAt := by
  rcases closure with
    ⟨_setup, _orderQualification, _strongCoupling, _partnersSplit,
      orbitalMomenta, jValues,
      _fHigher, _gHigher, _hHigher, _iHigher, _noMajorCrossing,
      _fSeparated, _gSeparated, _hSeparated, _iSeparated,
      _fCapacity, _gCapacity, _hCapacity, _iCapacity,
      _orderedFilling, _displayedClosures, _projected,
      _higherClosures, _tableOneFormulae, _bindingOrder⟩
  rcases orbitalMomenta with
    ⟨fSevenL, fFiveL, gNineL, gSevenL,
      hElevenL, hNineL, iThirteenL, iElevenL⟩
  rcases jValues with
    ⟨fSevenJ, fFiveJ, gNineJ, gSevenJ,
      hElevenJ, hNineJ, iThirteenJ, iElevenJ⟩
  simp [SelectedPartnersSatisfySpinOrbitRuleAt,
    JEqualsLPlusOrMinusHalf, SpinHalfOrbitalPartnerRule,
    fSevenL, fFiveL, gNineL, gSevenL,
    hElevenL, hNineL, iThirteenL, iElevenL,
    fSevenJ, fFiveJ, gNineJ, gSevenJ,
    hElevenJ, hNineJ, iThirteenJ, iElevenJ]

theorem ordered_filling_assembles_displayed_closure_pattern
    (framework : ShellFramework T)
    (ordered :
      framework.orderedLevelFillingCalculatedAt
        framework.strongSpinOrbitScheme mayerDisplayedClosures
          framework.nuclearShellRegime)
    (assembly : framework.OrderedFillingAssemblesDisplayedClosuresAt) :
    framework.displayedClosurePatternCalculatedAt
      framework.strongSpinOrbitScheme mayerDisplayedClosures
        framework.nuclearShellRegime :=
  assembly ordered

theorem displayed_closure_pattern_projects_common_higher_closures
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure) :
    framework.ProjectedCommonHigherClosurePatternAt
      framework.strongSpinOrbitScheme commonHigherMagicClosures
        framework.nuclearShellRegime :=
  closure.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem established_shell_closure_retains_table_one_high_j_capacity_formulae
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure) :
    framework.TableOneSelectedHighJCapacityFormulaeAt := by
  rcases closure with
    ⟨_setup, _orderQualification, _strongCoupling, _partnersSplit,
      _orbitalMomenta, _jValues,
      _fHigher, _gHigher, _hHigher, _iHigher, _noMajorCrossing,
      _fSeparated, _gSeparated, _hSeparated, _iSeparated,
      _fCapacity, _gCapacity, _hCapacity, _iCapacity,
      _orderedFilling, _displayedClosures, _projected, _higherClosures,
      tableOneFormulae, _bindingOrder⟩
  exact tableOneFormulae

theorem established_shell_closure_retains_higher_j_binding_energy_preferences
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure) :
    framework.SelectedHigherJBindingEnergyOrdersAt := by
  rcases closure with
    ⟨_setup, _orderQualification, _strongCoupling, _partnersSplit,
      _orbitalMomenta, _jValues,
      _fHigher, _gHigher, _hHigher, _iHigher, _noMajorCrossing,
      _fSeparated, _gSeparated, _hSeparated, _iSeparated,
      _fCapacity, _gCapacity, _hCapacity, _iCapacity,
      _orderedFilling, _displayedClosures, _projected, _higherClosures,
      _tableOneFormulae, bindingOrder⟩
  exact bindingOrder

theorem established_shell_closure_exhibits_actual_spin_orbit_spectra
    (framework : ShellFramework T) (closure : framework.EstablishedShellClosure) :
    (framework.centralFieldDoublet framework.strongSpinOrbitScheme framework.fSevenHalf).NonvacuousSpinOrbitDoublet ∧
      (framework.centralFieldDoublet framework.strongSpinOrbitScheme framework.gNineHalf).NonvacuousSpinOrbitDoublet ∧
        (framework.centralFieldDoublet framework.strongSpinOrbitScheme framework.hElevenHalf).NonvacuousSpinOrbitDoublet ∧
          (framework.centralFieldDoublet framework.strongSpinOrbitScheme framework.iThirteenHalf).NonvacuousSpinOrbitDoublet := by
  rcases closure.2.2.2.1 with ⟨_, _, _, _, fPair, gPair, hPair, iPair⟩
  exact
    ⟨framework.physical_partner_pair_exhibits_nonvacuous_interaction_spectrum _ _ _ fPair,
      framework.physical_partner_pair_exhibits_nonvacuous_interaction_spectrum _ _ _ gPair,
      framework.physical_partner_pair_exhibits_nonvacuous_interaction_spectrum _ _ _ hPair,
      framework.physical_partner_pair_exhibits_nonvacuous_interaction_spectrum _ _ _ iPair⟩

theorem established_shell_closure_requires_negative_spin_orbit_coefficients
    (framework : ShellFramework T) (closure : framework.EstablishedShellClosure) :
    framework.spinOrbitCoefficientValueAt framework.strongSpinOrbitScheme
        (framework.parentCentralLevelOf framework.fSevenHalf) < 0 ∧
      framework.spinOrbitCoefficientValueAt framework.strongSpinOrbitScheme
          (framework.parentCentralLevelOf framework.gNineHalf) < 0 ∧
        framework.spinOrbitCoefficientValueAt framework.strongSpinOrbitScheme
            (framework.parentCentralLevelOf framework.hElevenHalf) < 0 ∧
          framework.spinOrbitCoefficientValueAt framework.strongSpinOrbitScheme
            (framework.parentCentralLevelOf framework.iThirteenHalf) < 0 := by
  rcases closure.2.2.2.1 with ⟨_, _, _, _, fPair, gPair, hPair, iPair⟩
  obtain ⟨fOrder, gOrder, hOrder, iOrder⟩ :=
    framework.established_shell_closure_retains_higher_j_binding_energy_preferences closure
  exact
    ⟨framework.favored_binding_order_fixes_the_sign_of_the_interaction _ _ _ fPair fOrder.2,
      framework.favored_binding_order_fixes_the_sign_of_the_interaction _ _ _ gPair gOrder.2,
      framework.favored_binding_order_fixes_the_sign_of_the_interaction _ _ _ hPair hOrder.2,
      framework.favored_binding_order_fixes_the_sign_of_the_interaction _ _ _ iPair iOrder.2⟩

theorem established_shell_closure_retains_strictly_increasing_spin_orbit_binding_gaps
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure) :
    0 < framework.spinOrbitPartnerBindingGapValueAt
        framework.strongSpinOrbitScheme
          framework.fSevenHalf framework.fFiveHalf ∧
      framework.spinOrbitPartnerBindingGapValueAt
          framework.strongSpinOrbitScheme
            framework.fSevenHalf framework.fFiveHalf <
        framework.spinOrbitPartnerBindingGapValueAt
          framework.strongSpinOrbitScheme
            framework.gNineHalf framework.gSevenHalf ∧
        framework.spinOrbitPartnerBindingGapValueAt
            framework.strongSpinOrbitScheme
              framework.gNineHalf framework.gSevenHalf <
          framework.spinOrbitPartnerBindingGapValueAt
            framework.strongSpinOrbitScheme
              framework.hElevenHalf framework.hNineHalf ∧
          framework.spinOrbitPartnerBindingGapValueAt
              framework.strongSpinOrbitScheme
                framework.hElevenHalf framework.hNineHalf <
            framework.spinOrbitPartnerBindingGapValueAt
              framework.strongSpinOrbitScheme
                framework.iThirteenHalf framework.iElevenHalf := by
  rcases closure.2.2.1 with
    ⟨_scheme, _species, _regime, _fLessG, _gLessH, _hLessI,
      fPositive, fLessG, gLessH, hLessI⟩
  exact ⟨fPositive, fLessG, gLessH, hLessI⟩

def EmpiricalAssessmentSetup (framework : ShellFramework T) : Prop :=
  framework.EstablishedShellClosure ∧
    framework.enhancedStabilityObservedAt
      framework.shellStabilityData commonHigherMagicClosures
        framework.nuclearShellRegime

/--
Journal p. 1969: Table II contains known and unambiguous assignments through
83. Beyond that boundary Mayer says the data are limited, while reporting no
further exceptions.
-/
def EmpiricalDataScopeQualification
    (framework : ShellFramework T) : Prop :=
  framework.knownUnambiguousAssignmentsListedThroughAt
      framework.spinMomentCompilation 83 framework.nuclearShellRegime ∧
    framework.assignmentDataBeyondBoundaryLimitedAt
        framework.spinMomentCompilation 83 framework.nuclearShellRegime ∧
      framework.noAssignmentExceptionsReportedBeyondAt
        framework.spinMomentCompilation 83 framework.nuclearShellRegime

theorem table_two_data_scope_retains_known_assignments_and_limited_tail
    (framework : ShellFramework T)
    (scope : framework.EmpiricalDataScopeQualification) :
    framework.knownUnambiguousAssignmentsListedThroughAt
        framework.spinMomentCompilation 83 framework.nuclearShellRegime ∧
      framework.assignmentDataBeyondBoundaryLimitedAt
          framework.spinMomentCompilation 83 framework.nuclearShellRegime ∧
        framework.noAssignmentExceptionsReportedBeyondAt
          framework.spinMomentCompilation 83 framework.nuclearShellRegime := by
  simpa [EmpiricalDataScopeQualification] using scope

def EmpiricalAssessmentOutputs (framework : ShellFramework T) : Prop :=
  framework.fSevenHalfAppearsAtTwentyOneAndTwentyThreeAt
      framework.spinMomentCompilation framework.fSevenHalf
        framework.nuclearShellRegime ∧
    framework.fSevenHalfFilledAtTwentyEightAt
        framework.fSevenHalf framework.strongSpinOrbitScheme
          framework.nuclearShellRegime ∧
      framework.calcium48StabilitySupportedBySubshellAt
          framework.calcium48 framework.fSevenHalf
            framework.nuclearShellRegime ∧
        framework.firstGNineHalfAssignmentAtFortyOneAt
            framework.spinMomentCompilation framework.niobium93
              framework.gNineHalf framework.nuclearShellRegime ∧
          framework.gNineHalfAssignmentsAtFortyNineAt
              framework.spinMomentCompilation framework.gNineHalf
                framework.nuclearShellRegime ∧
            framework.forbiddenOrbitalAbsenceSupportedAt
                framework.spinMomentCompilation commonHigherMagicClosures
                  framework.nuclearShellRegime ∧
              framework.listedAssignmentExceptionsRetainedAt
                  framework.spinMomentCompilation
                    framework.nuclearShellRegime ∧
                framework.shellAssignmentAgreementSatisfactoryAt
                    framework.spinMomentCompilation
                      framework.strongSpinOrbitScheme
                        framework.nuclearShellRegime ∧
                  framework.calculatedClosuresMatchObservedAt
                      commonHigherMagicClosures
                        commonHigherMagicClosures
                        framework.shellStabilityData
                          framework.nuclearShellRegime

def EmpiricalAssessmentCalculation (framework : ShellFramework T) : Prop :=
  framework.EmpiricalAssessmentSetup →
    framework.EmpiricalAssessmentOutputs

def EmpiricalOrderingQualificationCalculation
    (framework : ShellFramework T) : Prop :=
  framework.EmpiricalAssessmentSetup →
    framework.nearDegenerateCrossingIndicatedAt
        framework.spinMomentCompilation framework.thallium203
          framework.thallium205 framework.hElevenHalf
            framework.threeSOneHalf framework.strongSpinOrbitScheme
              framework.nuclearShellRegime ∧
      framework.highJLevelAppearsOnlyInPairsAt
          framework.spinMomentCompilation framework.hElevenHalf
            framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
        framework.pairedFillingQualificationAcceptedAt
          framework.hElevenHalf framework.strongSpinOrbitScheme
            framework.nuclearShellRegime

theorem thallium_crossing_and_pair_filling_remain_qualified
    (framework : ShellFramework T)
    (setup : framework.EmpiricalAssessmentSetup)
    (calculation : framework.EmpiricalOrderingQualificationCalculation) :
    framework.nearDegenerateCrossingIndicatedAt
        framework.spinMomentCompilation framework.thallium203
          framework.thallium205 framework.hElevenHalf
            framework.threeSOneHalf framework.strongSpinOrbitScheme
              framework.nuclearShellRegime ∧
      framework.highJLevelAppearsOnlyInPairsAt
          framework.spinMomentCompilation framework.hElevenHalf
            framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
        framework.pairedFillingQualificationAcceptedAt
          framework.hElevenHalf framework.strongSpinOrbitScheme
            framework.nuclearShellRegime :=
  calculation setup

def EstablishedEmpiricalAssessment (framework : ShellFramework T) : Prop :=
  framework.EmpiricalAssessmentSetup ∧
    framework.EmpiricalAssessmentOutputs ∧
      framework.nearDegenerateCrossingIndicatedAt
          framework.spinMomentCompilation framework.thallium203
            framework.thallium205 framework.hElevenHalf
              framework.threeSOneHalf framework.strongSpinOrbitScheme
                framework.nuclearShellRegime ∧
        framework.highJLevelAppearsOnlyInPairsAt
            framework.spinMomentCompilation framework.hElevenHalf
              framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
          framework.pairedFillingQualificationAcceptedAt
            framework.hElevenHalf framework.strongSpinOrbitScheme
              framework.nuclearShellRegime ∧
            framework.EmpiricalDataScopeQualification

theorem isotope_assignments_and_ordering_qualifications_support_the_scheme
    (framework : ShellFramework T)
    (setup : framework.EmpiricalAssessmentSetup)
    (dataScope : framework.EmpiricalDataScopeQualification)
    (calculation : framework.EmpiricalAssessmentCalculation)
    (orderingQualification :
      framework.EmpiricalOrderingQualificationCalculation) :
    framework.EstablishedEmpiricalAssessment := by
  rcases framework.thallium_crossing_and_pair_filling_remain_qualified
      setup orderingQualification with
    ⟨crossing, pairs, accepted⟩
  exact
    ⟨setup, calculation setup, crossing, pairs, accepted, dataScope⟩

theorem isotope_assignments_and_retained_ordering_evidence_support_the_scheme
    (framework : ShellFramework T)
    (setup : framework.EmpiricalAssessmentSetup)
    (dataScope : framework.EmpiricalDataScopeQualification)
    (calculation : framework.EmpiricalAssessmentCalculation)
    (orderingEvidence :
      framework.nearDegenerateCrossingIndicatedAt
          framework.spinMomentCompilation framework.thallium203
            framework.thallium205 framework.hElevenHalf
              framework.threeSOneHalf framework.strongSpinOrbitScheme
                framework.nuclearShellRegime ∧
        framework.highJLevelAppearsOnlyInPairsAt
            framework.spinMomentCompilation framework.hElevenHalf
              framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
          framework.pairedFillingQualificationAcceptedAt
            framework.hElevenHalf framework.strongSpinOrbitScheme
              framework.nuclearShellRegime) :
    framework.EstablishedEmpiricalAssessment := by
  rcases orderingEvidence with ⟨crossing, pairs, accepted⟩
  exact
    ⟨setup, calculation setup, crossing, pairs, accepted, dataScope⟩

/-- Mayer's closure interpretation and final isomerism paragraph, excluding
the preceding letter's separate discussion of unresolved theory. -/
def InterpretationAndScopeCalculation (framework : ShellFramework T) : Prop :=
  framework.EstablishedEmpiricalAssessment →
    framework.spinOrbitSchemeAccountsForObservedClosuresAt
        framework.strongSpinOrbitScheme commonHigherMagicClosures
          commonHigherMagicClosures framework.shellStabilityData
            framework.nuclearShellRegime ∧
      framework.adjacentHighSpinDifferencesNearShellEndAt
          framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
        framework.shellEndIsomerismExplainedAt
            framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
          framework.correspondingStatesExpectedDifferentParityAt
              framework.strongSpinOrbitScheme framework.nuclearShellRegime

def CompleteScopedResult (framework : ShellFramework T) : Prop :=
  framework.EstablishedSpinEvidence ∧
    framework.EstablishedShellClosure ∧
      framework.EstablishedEmpiricalAssessment ∧
        framework.spinOrbitSchemeAccountsForObservedClosuresAt
            framework.strongSpinOrbitScheme commonHigherMagicClosures
              commonHigherMagicClosures framework.shellStabilityData
                framework.nuclearShellRegime ∧
          framework.adjacentHighSpinDifferencesNearShellEndAt
              framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
            framework.shellEndIsomerismExplainedAt
                framework.strongSpinOrbitScheme framework.nuclearShellRegime ∧
              framework.correspondingStatesExpectedDifferentParityAt
                  framework.strongSpinOrbitScheme framework.nuclearShellRegime

theorem shell_closures_and_data_support_qualified_shell_and_isomerism_interpretation
    (framework : ShellFramework T)
    (spinEvidence : framework.EstablishedSpinEvidence)
    (shellClosure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.CompleteScopedResult := by
  exact ⟨spinEvidence, shellClosure, empirical, interpretation empirical⟩

/-- Removing neighboring-letter claims must not erase Mayer's own
qualifications on evidence, within-shell order, paired filling, or parity. -/
theorem complete_result_retains_mayers_evidence_and_ordering_qualifications
    (framework : ShellFramework T)
    (result : framework.CompleteScopedResult) :
    framework.LevelOrderQualification ∧
      framework.statedLowMassExceptionsRetainedAt
          framework.spinMomentCompilation framework.nuclearShellRegime ∧
        framework.listedAssignmentExceptionsRetainedAt
            framework.spinMomentCompilation framework.nuclearShellRegime ∧
          framework.EmpiricalDataScopeQualification ∧
            framework.pairedFillingQualificationAcceptedAt
                framework.hElevenHalf framework.strongSpinOrbitScheme
                  framework.nuclearShellRegime ∧
              framework.correspondingStatesExpectedDifferentParityAt
                framework.strongSpinOrbitScheme framework.nuclearShellRegime := by
  rcases result with ⟨spin, closure, empirical, _, _, _, parity⟩
  rcases empirical with ⟨_, outputs, _, _, paired, dataScope⟩
  rcases outputs with ⟨_, _, _, _, _, _, exceptions, _, _⟩
  exact ⟨closure.2.1, spin.2.2, exceptions, dataScope, paired, parity⟩

theorem qualified_interpretation_accounts_for_observed_higher_closures
    (framework : ShellFramework T)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.spinOrbitSchemeAccountsForObservedClosuresAt
      framework.strongSpinOrbitScheme commonHigherMagicClosures
        commonHigherMagicClosures framework.shellStabilityData
          framework.nuclearShellRegime :=
  (interpretation empirical).1

def toSpinOrbitShellClosureContext
    (framework : ShellFramework T) :
    SpinOrbitShellClosureContext
      T.NucleonSpecies T.LevelScheme (Finset Nat) T.Regime where
  selectedSpecies := framework.nucleons
  selectedCentralScheme := framework.squareWellScheme
  selectedSpinOrbitScheme := framework.strongSpinOrbitScheme
  selectedCalculatedClosurePattern := commonHigherMagicClosures
  selectedObservedClosurePattern := commonHigherMagicClosures
  selectedRegime := framework.nuclearShellRegime
  validity.validAt := framework.nuclearShellDescriptionValidAt
  independentParticleShellDescriptionAt :=
    framework.individualParticleDescriptionUsedAt
  centralFieldLevelSchemeAt :=
    framework.squareWellLevelOrderingAt
  observedEnhancedStabilityPatternAt :=
    fun pattern _species regime =>
      framework.enhancedStabilityObservedAt
        framework.shellStabilityData pattern regime
  spinOrbitCouplingIncludedAt :=
    framework.strongSpinOrbitCouplingIncreasingWithAngularMomentumAt
  spinOrbitPartnersSplitAt :=
    fun central split species regime =>
      framework.spinOrbitPartnersSplitAt central split species regime ∧
        framework.SelectedPartnersSatisfySpinOrbitRuleAt
  higherJPartnersReorderedIntoPrecedingShellAt :=
    fun central split species regime =>
      framework.spinOrbitPartnersSplitAt central split species regime ∧
        framework.higherJPartnerFavoredAt
            framework.fSevenHalf framework.fFiveHalf split regime ∧
          framework.higherJPartnerFavoredAt
              framework.gNineHalf framework.gSevenHalf split regime ∧
            framework.higherJPartnerFavoredAt
                framework.hElevenHalf framework.hNineHalf split regime ∧
              framework.higherJPartnerFavoredAt
                  framework.iThirteenHalf framework.iElevenHalf split regime ∧
                framework.noMajorNonSpinOrbitCrossingRequiredAt
                    central split regime ∧
                  framework.highJLevelSeparatedFromParentGroupAt
                    framework.fSevenHalf split regime ∧
                  framework.highJLevelSeparatedFromParentGroupAt
                      framework.gNineHalf split regime ∧
                    framework.highJLevelSeparatedFromParentGroupAt
                        framework.hElevenHalf split regime ∧
                      framework.highJLevelSeparatedFromParentGroupAt
                          framework.iThirteenHalf split regime ∧
                        framework.SelectedHigherJBindingEnergyOrdersAt
  splitLevelMultiplicitiesCalculatedAt :=
    fun scheme _species regime =>
      framework.orbitalCapacityCalculatedAt
          framework.fSevenHalf 8 scheme regime ∧
        framework.orbitalCapacityCalculatedAt
            framework.gNineHalf 10 scheme regime ∧
          framework.orbitalCapacityCalculatedAt
              framework.hElevenHalf 12 scheme regime ∧
            framework.orbitalCapacityCalculatedAt
              framework.iThirteenHalf 14 scheme regime
  shellFillingCalculatedAt :=
    fun scheme pattern _species regime =>
      scheme = framework.strongSpinOrbitScheme ∧
        framework.orderedLevelFillingCalculatedAt
            scheme mayerDisplayedClosures regime ∧
          framework.ProjectedCommonHigherClosurePatternAt
            scheme pattern regime
  calculatedClosurePatternAt :=
    fun pattern _species regime =>
      framework.ProjectedCommonHigherClosurePatternAt
        framework.strongSpinOrbitScheme pattern regime
  calculatedPatternMatchesObservedAt :=
    fun calculatedPattern observedPattern _species regime =>
      framework.calculatedClosuresMatchObservedAt
        calculatedPattern observedPattern framework.shellStabilityData regime
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun _central split calculatedPattern observedPattern _species regime =>
      framework.spinOrbitSchemeAccountsForObservedClosuresAt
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

theorem mayer_inputs_realize_selected_spin_orbit_shell_closure_setup
    (framework : ShellFramework T)
    (setup : framework.spinOrbitShellClosureModel.ShellModelSetup) :
    framework.toSpinOrbitShellClosureContext
      |>.SelectedSpinOrbitShellClosureSetupAt
        framework.spinOrbitShellClosureModel :=
  ⟨framework.spin_orbit_shell_closure_model_retains_paper_semantics, setup⟩

def toSpinOrbitShellClosureInterpretation
    (framework : ShellFramework T) :
    SpinOrbitShellClosureInterpretation
      MayerShellTheory MayerShellWorld T.NucleonSpecies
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

theorem established_shell_closure_makes_shared_route_applicable
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.toSpinOrbitShellClosureContext
      |>.SpinOrbitShellClosureRouteApplicableAt
        framework.spinOrbitShellClosureModel := by
  have spinOrbitRule :=
    framework
      |>.selected_partner_quantum_numbers_realize_j_equals_l_plus_or_minus_half
        closure
  rcases closure with
    ⟨shellSetup, _orderQualification, strongCoupling, partnersSplit,
      _orbitalMomenta, _jValues,
      fHigher, gHigher, hHigher, iHigher, noMajorCrossing,
      fSeparated, gSeparated, hSeparated, iSeparated,
      fCapacity, gCapacity, hCapacity, iCapacity,
      orderedFilling, _displayedClosures, projected, _higherClosures,
      _tableOneFormulae, bindingOrder⟩
  rcases empirical.2.1 with
    ⟨_fAppears, _fFilled, _calcium, _firstG, _gAtFortyNine,
      _forbidden, _exceptions, _satisfactory, matchedClosures⟩
  let model := framework.spinOrbitShellClosureModel
  have setup : model.ShellModelSetup :=
    ⟨shellSetup.1, shellSetup.2.1, shellSetup.2.2.1⟩
  have selectedSetup :=
    framework.mayer_inputs_realize_selected_spin_orbit_shell_closure_setup
      setup
  have observed :
      model.observedEnhancedStabilityPatternAt
        model.observedClosurePattern model.species model.regime :=
    empirical.1.2
  have higherJReordered :
      model.higherJPartnersReorderedIntoPrecedingShellAt
        model.centralScheme model.spinOrbitScheme model.species
          model.regime :=
    ⟨partnersSplit, fHigher, gHigher, hHigher, iHigher, noMajorCrossing,
      fSeparated, gSeparated, hSeparated, iSeparated, bindingOrder⟩
  have partnersWithRule :
      model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme model.species
          model.regime :=
    ⟨partnersSplit, spinOrbitRule⟩
  have multiplicities :
      model.splitLevelMultiplicitiesCalculatedAt
        model.spinOrbitScheme model.species model.regime :=
    ⟨fCapacity, gCapacity, hCapacity, iCapacity⟩
  have filling :
      model.shellFillingCalculatedAt
        model.spinOrbitScheme model.calculatedClosurePattern
          model.species model.regime :=
    ⟨rfl, orderedFilling, projected⟩
  have identified :
      model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime :=
    projected
  have matchesObservation :
      model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime :=
    matchedClosures
  have explains :
      model.spinOrbitSplittingAccountsForObservedClosuresAt
        model.centralScheme model.spinOrbitScheme
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime :=
    framework.qualified_interpretation_accounts_for_observed_higher_closures
      empirical interpretation
  exact
    ⟨selectedSetup.1, selectedSetup.2, observed,
      fun _ => ⟨strongCoupling, partnersWithRule, higherJReordered⟩,
      fun _ _ _ => ⟨multiplicities, filling, identified⟩,
      fun _ _ => matchesObservation,
      fun _ _ _ => explains⟩

/--
Mayer's source route keeps the square-well shell setup, strong-spin-orbit
level calculation, ordered filling, observed stability, isotope assessment,
and qualified interpretation distinct from the shared output they support.
-/
def mayerSpinOrbitClosureDerivationObtains
    (framework : ShellFramework T) :
    MayerSpinOrbitClosureDerivation → Prop
  | .squareWellStrongSpinOrbitFillingAndAssessment =>
      framework.ShellClosureSetup ∧
        framework.LevelOrderQualification ∧
          framework.SpinOrbitLevelCalculation ∧
            framework.ShellFillingCalculation ∧
              framework.enhancedStabilityObservedAt
                  framework.shellStabilityData commonHigherMagicClosures
                    framework.nuclearShellRegime ∧
                framework.EmpiricalDataScopeQualification ∧
                  framework.EmpiricalAssessmentCalculation ∧
                    framework.EmpiricalOrderingQualificationCalculation ∧
                      framework.InterpretationAndScopeCalculation

/--
Journal pp. 1969-1970: the square-well setup and strong spin-orbit partner
ordering feed the capacity and ordered-filling calculation; the resulting
closures are then checked against the explicitly qualified odd-nucleus data
before the spin-orbit account is drawn. The theorem starts from those source
inputs rather than an established shared shell-closure endpoint.
-/
theorem mayer_source_inputs_realize_structural_spin_orbit_closure_explanation
    (framework : ShellFramework T)
    (setup : framework.ShellClosureSetup)
    (orderQualification : framework.LevelOrderQualification)
    (levelCalculation : framework.SpinOrbitLevelCalculation)
    (fillingCalculation : framework.ShellFillingCalculation)
    (observed :
      framework.enhancedStabilityObservedAt
        framework.shellStabilityData commonHigherMagicClosures
          framework.nuclearShellRegime)
    (dataScope : framework.EmpiricalDataScopeQualification)
    (empiricalCalculation : framework.EmpiricalAssessmentCalculation)
    (orderingQualification :
      framework.EmpiricalOrderingQualificationCalculation)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.toSpinOrbitShellClosureContext
      |>.DirectStructuralSpinOrbitShellClosureExplanationAt
        framework.spinOrbitShellClosureModel := by
  have closure :=
    framework.strong_spin_orbit_ordering_and_filling_yield_higher_magic_closures
      setup orderQualification levelCalculation fillingCalculation
  have empiricalSetup : framework.EmpiricalAssessmentSetup :=
    ⟨closure, observed⟩
  have empirical :=
    framework.isotope_assignments_and_ordering_qualifications_support_the_scheme
      empiricalSetup dataScope empiricalCalculation orderingQualification
  have applicable :=
    framework.established_shell_closure_makes_shared_route_applicable
      closure empirical interpretation
  exact
    framework.toSpinOrbitShellClosureContext
      |>.applicable_route_realizes_structural_spin_orbit_shell_closure_explanation
        applicable

/--
Mayer's typed square-well, strong-spin-orbit, filling, and qualified-data
derivation refines the ordinary explanation without identifying it with the
Haxel-Jensen-Suess oscillator route.
-/
theorem
    mayer_source_inputs_realize_source_structural_spin_orbit_closure_explanation
    (framework : ShellFramework T)
    (setup : framework.ShellClosureSetup)
    (orderQualification : framework.LevelOrderQualification)
    (levelCalculation : framework.SpinOrbitLevelCalculation)
    (fillingCalculation : framework.ShellFillingCalculation)
    (observed :
      framework.enhancedStabilityObservedAt
        framework.shellStabilityData commonHigherMagicClosures
          framework.nuclearShellRegime)
    (dataScope : framework.EmpiricalDataScopeQualification)
    (empiricalCalculation : framework.EmpiricalAssessmentCalculation)
    (orderingQualification :
      framework.EmpiricalOrderingQualificationCalculation)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.toSpinOrbitShellClosureContext
      |>.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
        framework.spinOrbitShellClosureModel
          .squareWellStrongSpinOrbitFillingAndAssessment
            framework.mayerSpinOrbitClosureDerivationObtains := by
  have closure :=
    framework.strong_spin_orbit_ordering_and_filling_yield_higher_magic_closures
      setup orderQualification levelCalculation fillingCalculation
  have empiricalSetup : framework.EmpiricalAssessmentSetup :=
    ⟨closure, observed⟩
  have empirical :=
    framework.isotope_assignments_and_ordering_qualifications_support_the_scheme
      empiricalSetup dataScope empiricalCalculation orderingQualification
  have applicable :=
    framework.established_shell_closure_makes_shared_route_applicable
      closure empirical interpretation
  exact
    SpinOrbitShellClosureContext.source_derivation_and_applicable_route_realize_source_structural_spin_orbit_shell_closure_explanation
        framework.toSpinOrbitShellClosureContext
          MayerSpinOrbitClosureDerivation.squareWellStrongSpinOrbitFillingAndAssessment
            framework.mayerSpinOrbitClosureDerivationObtains
              ⟨setup, orderQualification, levelCalculation, fillingCalculation,
                observed, dataScope, empiricalCalculation,
                  orderingQualification, interpretation⟩ applicable

theorem established_shell_closure_establishes_shared_spin_orbit_closure
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.toSpinOrbitShellClosureContext
      |>.EstablishedSpinOrbitShellClosureAt
        framework.spinOrbitShellClosureModel := by
  apply
    SpinOrbitShellClosureContext.applicable_route_establishes_spin_orbit_shell_closure
      framework.toSpinOrbitShellClosureContext
  exact
    framework.established_shell_closure_makes_shared_route_applicable
      closure empirical interpretation

/--
Primary-source anchors: journal p. 1969 uses strong, angular-momentum-
dependent spin-orbit coupling, the favored higher-j partners, and Table I
capacities/filling to obtain the higher closures 28, 50, 82, and 126. Journal
pp. 1969-1970 then compare those assignments with odd-nucleus spins and
magnetic moments while retaining named exceptions, limited later data,
and crossing and paired-filling caveats. This projection exposes the inhabited
shared shell-closure route without promoting that qualified interpretation
to exact agreement for every nucleus.
-/
theorem
    established_shell_closure_exhibits_nonvacuous_shared_spin_orbit_shell_closure
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.spinOrbitShellClosureModel
      |>.NonvacuousSpinOrbitShellClosureAt :=
  framework.toSpinOrbitShellClosureContext
    |>.established_closure_exhibits_nonvacuous_spin_orbit_shell_closure
      (framework.established_shell_closure_establishes_shared_spin_orbit_closure
        closure empirical interpretation)

/--
Mayer's calculated and empirically assessed spin-orbit closure route realizes
the shared mechanistic explanation only after the paper's separate qualified
interpretive bridge is supplied.
-/
theorem mayer_shell_closure_realizes_shared_mechanistic_explanation
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation) :
    framework.spinOrbitShellClosureModel
      |>.DirectMechanisticSpinOrbitExplanationAt :=
  framework.toSpinOrbitShellClosureContext
    |>.established_closure_realizes_mechanistic_explanation
      (framework.established_shell_closure_establishes_shared_spin_orbit_closure
        closure empirical interpretation)

theorem established_mayer_closure_realizes_every_shared_claim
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
        .strongSpinOrbitIndependentParticleModel model ∧
      interpretation.shellClosureModelRepresentsWorld
          model .observedOddMassNuclei ∧
        (∀ claim, shared.ClaimHoldsAt model claim →
          interpretation.theoryClaim
            .strongSpinOrbitIndependentParticleModel model claim) ∧
          (∀ claim, shared.ClaimHoldsAt model claim →
            interpretation.physicalClaim
              .observedOddMassNuclei model claim)

theorem mayer_shell_model_inputs_establish_theory_model_grounding
    (framework : ShellFramework T)
    (premises : framework.SharedGroundingPremises) :
    framework.toSpinOrbitShellClosureContext
      |>.TheoryModelGroundingAt
        framework.toSpinOrbitShellClosureInterpretation
          .strongSpinOrbitIndependentParticleModel
            .observedOddMassNuclei framework.spinOrbitShellClosureModel := by
  let shared := framework.toSpinOrbitShellClosureContext
  let interpretation := framework.toSpinOrbitShellClosureInterpretation
  let model := framework.spinOrbitShellClosureModel
  rcases premises with
    ⟨setup, theoryUses, representsWorld, theoryClaims, worldClaims⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .strongSpinOrbitIndependentParticleModel
        .observedOddMassNuclei model
  · exact
      framework.mayer_inputs_realize_selected_spin_orbit_shell_closure_setup
        setup
  · exact theoryUses
  · exact representsWorld
  · exact theoryClaims
  · exact worldClaims

theorem established_shell_closure_establishes_grounded_shared_closure
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation)
    (premises : framework.SharedGroundingPremises) :
    framework.toSpinOrbitShellClosureContext
      |>.TheoryModelGroundedSpinOrbitShellClosureAt
        framework.toSpinOrbitShellClosureInterpretation
          .strongSpinOrbitIndependentParticleModel
            .observedOddMassNuclei framework.spinOrbitShellClosureModel := by
  let established :=
    framework.established_shell_closure_establishes_shared_spin_orbit_closure
      closure empirical interpretation
  have grounding :=
    framework.mayer_shell_model_inputs_establish_theory_model_grounding
      premises
  exact
    SpinOrbitShellClosureContext.established_closure_and_grounding_establish_grounded_closure
      framework.toSpinOrbitShellClosureContext
        framework.toSpinOrbitShellClosureInterpretation
          established grounding

theorem grounded_mayer_closure_transfers_every_shared_claim
    (framework : ShellFramework T)
    (closure : framework.EstablishedShellClosure)
    (empirical : framework.EstablishedEmpiricalAssessment)
    (interpretation : framework.InterpretationAndScopeCalculation)
    (premises : framework.SharedGroundingPremises) :
    ∀ claim,
      (framework.toSpinOrbitShellClosureContext
        |>.toTheoryModelContext
          framework.toSpinOrbitShellClosureInterpretation
        |>.theoryEntails
          (SpinOrbitShellClosureContext.theoryAt
            MayerShellTheory.strongSpinOrbitIndependentParticleModel
              framework.spinOrbitShellClosureModel)
          claim ()) ∧
        (framework.toSpinOrbitShellClosureContext
          |>.toTheoryModelContext
            framework.toSpinOrbitShellClosureInterpretation
          |>.trueIn
          (SpinOrbitShellClosureContext.worldAt
            MayerShellWorld.observedOddMassNuclei
              framework.spinOrbitShellClosureModel)
          claim ()) := by
  have grounded :=
    framework.established_shell_closure_establishes_grounded_shared_closure
      closure empirical interpretation premises
  exact
    framework.toSpinOrbitShellClosureContext
      |>.grounded_closure_transfers_all_claims_to_theory_and_world
        framework.toSpinOrbitShellClosureInterpretation grounded

namespace Countermodels

/-- Four independently positive partner preferences need not realize Mayer's
additional claim that spin-orbit splitting increases with angular momentum. -/
structure ReducedAngularMomentumSplittingReadout where
  fBindingGapValue : Real
  gBindingGapValue : Real
  hBindingGapValue : Real
  iBindingGapValue : Real

def ReducedAngularMomentumSplittingReadout.HasPositiveHigherJPreferencesAt
    (readout : ReducedAngularMomentumSplittingReadout) : Prop :=
  0 < readout.fBindingGapValue ∧
    0 < readout.gBindingGapValue ∧
      0 < readout.hBindingGapValue ∧
        0 < readout.iBindingGapValue

def ReducedAngularMomentumSplittingReadout.HasIncreasingSpinOrbitSplittingAt
    (readout : ReducedAngularMomentumSplittingReadout) : Prop :=
  readout.fBindingGapValue < readout.gBindingGapValue ∧
    readout.gBindingGapValue < readout.hBindingGapValue ∧
      readout.hBindingGapValue < readout.iBindingGapValue

def positivePartnerPreferencesWithNonmonotonicSplitting :
    ReducedAngularMomentumSplittingReadout where
  fBindingGapValue := 4
  gBindingGapValue := 3
  hBindingGapValue := 2
  iBindingGapValue := 1

theorem positive_higher_j_preferences_do_not_supply_increasing_spin_orbit_splitting :
    ReducedAngularMomentumSplittingReadout.HasPositiveHigherJPreferencesAt
        positivePartnerPreferencesWithNonmonotonicSplitting ∧
      ¬(ReducedAngularMomentumSplittingReadout.HasIncreasingSpinOrbitSplittingAt
        positivePartnerPreferencesWithNonmonotonicSplitting) := by
  norm_num [ReducedAngularMomentumSplittingReadout.HasPositiveHigherJPreferencesAt,
    ReducedAngularMomentumSplittingReadout.HasIncreasingSpinOrbitSplittingAt,
    positivePartnerPreferencesWithNonmonotonicSplitting]

structure ReducedSpinOrbitBindingReadout where
  higherPartnerTwiceJ : Nat
  lowerPartnerTwiceJ : Nat
  higherPartnerBindingEnergy : Real
  lowerPartnerBindingEnergy : Real

def hasCorrectHigherJPartnerAssignment
    (readout : ReducedSpinOrbitBindingReadout) : Prop :=
  readout.lowerPartnerTwiceJ < readout.higherPartnerTwiceJ

def hasHigherJPartnerBindingPreference
    (readout : ReducedSpinOrbitBindingReadout) : Prop :=
  readout.lowerPartnerBindingEnergy < readout.higherPartnerBindingEnergy

def correctlyAssignedReversedBindingPartners :
    ReducedSpinOrbitBindingReadout where
  higherPartnerTwiceJ := 7
  lowerPartnerTwiceJ := 5
  higherPartnerBindingEnergy := 1
  lowerPartnerBindingEnergy := 2

theorem higher_j_quantum_numbers_do_not_determine_binding_energy_order :
    hasCorrectHigherJPartnerAssignment
        correctlyAssignedReversedBindingPartners ∧
      ¬hasHigherJPartnerBindingPreference
        correctlyAssignedReversedBindingPartners := by
  norm_num [hasCorrectHigherJPartnerAssignment,
    hasHigherJPartnerBindingPreference,
    correctlyAssignedReversedBindingPartners]

structure ReducedTableOneCapacityModel where
  orbitalAngularMomentum : Nat
  twiceJ : Nat
  stateCount : Nat

def hasNamedTableOneStateCount
    (model : ReducedTableOneCapacityModel) : Prop :=
  model.orbitalAngularMomentum = 3 ∧
    model.twiceJ = 2 * model.orbitalAngularMomentum + 1

def realizesTwiceJCapacityFormula
    (model : ReducedTableOneCapacityModel) : Prop :=
  model.twiceJ + 1 = model.stateCount

def wrongNamedTableOneCapacity : ReducedTableOneCapacityModel where
  orbitalAngularMomentum := 3
  twiceJ := 7
  stateCount := 9

theorem named_table_one_state_count_does_not_supply_twice_j_capacity_formula :
    hasNamedTableOneStateCount wrongNamedTableOneCapacity ∧
      ¬realizesTwiceJCapacityFormula wrongNamedTableOneCapacity := by
  simp [hasNamedTableOneStateCount, realizesTwiceJCapacityFormula,
    wrongNamedTableOneCapacity]

theorem named_spin_orbit_partners_do_not_supply_the_j_rule :
    realizesTwiceJCapacityFormula
        { orbitalAngularMomentum := 3, twiceJ := 6, stateCount := 7 } ∧
      ¬SpinHalfOrbitalPartnerRule 6 3 := by
  norm_num [realizesTwiceJCapacityFormula, SpinHalfOrbitalPartnerRule]

structure ReducedMayerClosureReadout where
  orderedClosures : List Nat
  displayedClosures : List Nat
  observedClosures : List Nat
  withinShellTwiceJOrder : List Nat

def hasOrderedMayerFilling
    (readout : ReducedMayerClosureReadout) : Prop :=
  readout.orderedClosures = [2, 8, 20, 28, 50, 82, 126]

def hasAssembledMayerPattern
    (readout : ReducedMayerClosureReadout) : Prop :=
  readout.displayedClosures = readout.orderedClosures

def hasObservedHigherClosures
    (readout : ReducedMayerClosureReadout) : Prop :=
  readout.observedClosures = [28, 50, 82, 126]

def hasFavoredWithinShellOrder
    (readout : ReducedMayerClosureReadout) : Prop :=
  readout.withinShellTwiceJOrder = [7, 5]

def unassembledMayerFilling : ReducedMayerClosureReadout where
  orderedClosures := [2, 8, 20, 28, 50, 82, 126]
  displayedClosures := [2, 8, 20, 28, 50, 82]
  observedClosures := [28, 50, 82, 126]
  withinShellTwiceJOrder := [5, 7]

theorem ordered_filling_without_assembly_does_not_supply_a_displayed_pattern :
    hasOrderedMayerFilling unassembledMayerFilling ∧
      ¬hasAssembledMayerPattern unassembledMayerFilling := by
  norm_num [hasOrderedMayerFilling, hasAssembledMayerPattern,
    unassembledMayerFilling]

theorem observed_magic_numbers_do_not_supply_a_level_ordering :
    hasObservedHigherClosures unassembledMayerFilling ∧
      ¬hasFavoredWithinShellOrder unassembledMayerFilling := by
  norm_num [hasObservedHigherClosures, hasFavoredWithinShellOrder,
    unassembledMayerFilling]

def calculatedClosuresWithUnfixedTableOrder : ReducedMayerClosureReadout where
  orderedClosures := [2, 8, 20, 28, 50, 82, 126]
  displayedClosures := [2, 8, 20, 28, 50, 82, 126]
  observedClosures := [28, 50, 82, 126]
  withinShellTwiceJOrder := [5, 7]

theorem calculated_shell_closures_do_not_fix_exact_within_shell_table_order :
    hasAssembledMayerPattern calculatedClosuresWithUnfixedTableOrder ∧
      ¬hasFavoredWithinShellOrder calculatedClosuresWithUnfixedTableOrder := by
  norm_num [hasAssembledMayerPattern, hasFavoredWithinShellOrder,
    calculatedClosuresWithUnfixedTableOrder]

structure ReducedMayerEvidenceScope where
  knownParticleNumberUpperBound : Nat
  knownAssignments : Nat
  supportedAssignments : Nat
  availableTailCases : Nat
  sampledTailCases : Nat
  reportedTailExceptions : Nat
  oneBodyShellEnergyValue : Real
  residualInteractionEnergyValue : Real
  claimedExactManyBodyEnergyValue : Real

def fitsManyKnownAssignments
    (scope : ReducedMayerEvidenceScope) : Prop :=
  scope.knownParticleNumberUpperBound = 83 ∧
    0 < scope.supportedAssignments ∧
      scope.supportedAssignments ≤ scope.knownAssignments

def hasExactParticleModel
    (scope : ReducedMayerEvidenceScope) : Prop :=
  scope.claimedExactManyBodyEnergyValue =
    scope.oneBodyShellEnergyValue + scope.residualInteractionEnergyValue

def reportsNoTailExceptions
    (scope : ReducedMayerEvidenceScope) : Prop :=
  scope.reportedTailExceptions = 0

def hasCompleteTailData
    (scope : ReducedMayerEvidenceScope) : Prop :=
  scope.sampledTailCases = scope.availableTailCases

def limitedMayerEvidenceScope : ReducedMayerEvidenceScope where
  knownParticleNumberUpperBound := 83
  knownAssignments := 20
  supportedAssignments := 18
  availableTailCases := 12
  sampledTailCases := 3
  reportedTailExceptions := 0
  oneBodyShellEnergyValue := 1
  residualInteractionEnergyValue := 1
  claimedExactManyBodyEnergyValue := 1

/-- The source's particle-number boundary is actual evidence; the finite
interaction and assignment counts are logical countermodel values. This
diagnostic does not attribute a many-body claim to Mayer's letter. -/
theorem reported_evidence_boundary_retains_nonzero_many_body_interaction :
    fitsManyKnownAssignments limitedMayerEvidenceScope ∧
      limitedMayerEvidenceScope.knownParticleNumberUpperBound = 83 ∧
        limitedMayerEvidenceScope.residualInteractionEnergyValue = 1 := by
  norm_num [fitsManyKnownAssignments, limitedMayerEvidenceScope]

theorem a_shell_assignment_can_fit_many_data_without_being_exact :
    fitsManyKnownAssignments limitedMayerEvidenceScope ∧
      ¬hasExactParticleModel limitedMayerEvidenceScope := by
  norm_num [fitsManyKnownAssignments, hasExactParticleModel,
    limitedMayerEvidenceScope]

theorem no_reported_exceptions_beyond_eighty_three_do_not_supply_complete_tail_data :
    reportsNoTailExceptions limitedMayerEvidenceScope ∧
      ¬hasCompleteTailData limitedMayerEvidenceScope := by
  norm_num [reportsNoTailExceptions, hasCompleteTailData,
    limitedMayerEvidenceScope]

structure ReducedMayerIsomerismReadout where
  highJOrbitalAngularMomentum : Nat
  neighboringOrbitalAngularMomentum : Nat
  highJTwiceJ : Nat
  neighboringTwiceJ : Nat
  highJParity : Nat
  neighboringParity : Nat
  highJLevelEnergyValue : Real
  neighboringLevelEnergyValue : Real
  maximumAdjacentEnergyGapValue : Real

def hasSpinOrbitLevelBreak
    (readout : ReducedMayerIsomerismReadout) : Prop :=
  SpinHalfOrbitalPartnerRule
      readout.highJTwiceJ readout.highJOrbitalAngularMomentum ∧
    readout.highJParity = readout.highJOrbitalAngularMomentum % 2

def hasShellEndIsomerismPremises
    (readout : ReducedMayerIsomerismReadout) : Prop :=
  hasSpinOrbitLevelBreak readout ∧
    readout.neighboringParity =
        readout.neighboringOrbitalAngularMomentum % 2 ∧
      readout.highJTwiceJ ≠ readout.neighboringTwiceJ ∧
        readout.highJParity ≠ readout.neighboringParity ∧
          0 ≤ readout.maximumAdjacentEnergyGapValue ∧
            |readout.highJLevelEnergyValue -
                readout.neighboringLevelEnergyValue| ≤
              readout.maximumAdjacentEnergyGapValue

def sourceQualifiedMayerShellEnd : ReducedMayerIsomerismReadout where
  highJOrbitalAngularMomentum := 5
  neighboringOrbitalAngularMomentum := 0
  highJTwiceJ := 11
  neighboringTwiceJ := 1
  highJParity := 1
  neighboringParity := 0
  highJLevelEnergyValue := 1
  neighboringLevelEnergyValue := 1
  maximumAdjacentEnergyGapValue := 0

def isolatedMayerLevelBreak : ReducedMayerIsomerismReadout where
  highJOrbitalAngularMomentum := 5
  neighboringOrbitalAngularMomentum := 0
  highJTwiceJ := 11
  neighboringTwiceJ := 11
  highJParity := 1
  neighboringParity := 0
  highJLevelEnergyValue := 1
  neighboringLevelEnergyValue := 1
  maximumAdjacentEnergyGapValue := 0

/-- The source's adjacent `h11/2` and `3s1/2` terms retain distinct
spin, opposite orbital parity, and a finite near-degenerate energy witness. -/
theorem source_h_and_s_levels_realize_isomerism_adjacency :
    hasSpinOrbitLevelBreak sourceQualifiedMayerShellEnd ∧
      hasShellEndIsomerismPremises sourceQualifiedMayerShellEnd := by
  norm_num [hasSpinOrbitLevelBreak, hasShellEndIsomerismPremises,
    sourceQualifiedMayerShellEnd, SpinHalfOrbitalPartnerRule]

theorem a_spin_orbit_level_break_does_not_explain_isomerism_without_adjacency :
    hasSpinOrbitLevelBreak isolatedMayerLevelBreak ∧
      ¬hasShellEndIsomerismPremises isolatedMayerLevelBreak := by
  norm_num [hasSpinOrbitLevelBreak, hasShellEndIsomerismPremises,
    isolatedMayerLevelBreak, SpinHalfOrbitalPartnerRule]

namespace InteractionControls

open SpinHalfCentralField

set_option backward.isDefEq.respectTransparency false

/-- Constructed effective spectra, not fitted nuclear-force parameters. -/
def constantCoupling (orbitalL : Nat) : Doublet := ⟨orbitalL, 0, -1⟩

def strongF : Doublet := ⟨3, 0, -4⟩

def weakG : Doublet := ⟨4, 0, -1⟩

def gap (data : Doublet) : Real := data.lowerEnergy - data.higherEnergy

theorem increasing_splittings_do_not_require_increasing_coupling_magnitudes :
    (gap (constantCoupling 3) < gap (constantCoupling 4) ∧
      gap (constantCoupling 4) < gap (constantCoupling 5) ∧
        gap (constantCoupling 5) < gap (constantCoupling 6)) ∧
      ¬|(constantCoupling 3).coefficient| < |(constantCoupling 4).coefficient| := by
  norm_num [gap, constantCoupling, Doublet.higher_energy_formula,
    Doublet.lower_energy_formula]

theorem actual_higher_j_preferences_do_not_supply_increasing_splittings :
    (strongF.higherEnergy < strongF.lowerEnergy ∧
      weakG.higherEnergy < weakG.lowerEnergy) ∧ ¬gap strongF < gap weakG := by
  norm_num [gap, strongF, weakG, Doublet.higher_energy_formula,
    Doublet.lower_energy_formula]

/-- A completed 20-state core plus actual f and p spin-orbit doublets.
The compressed core and numerical energies are countermodel data only. -/
structure ShellFragment where
  coreEnergy : Real
  fDoublet : Doublet
  pDoublet : Doublet

def ShellFragment.occupation (data : ShellFragment) (chemicalPotential : Real) : Nat :=
  (if data.coreEnergy < chemicalPotential then 20 else 0) +
    data.fDoublet.occupiedStateCount chemicalPotential +
      data.pDoublet.occupiedStateCount chemicalPotential

def fPFragment (fCoefficient : Real) : ShellFragment :=
  ⟨0, ⟨3, 2, fCoefficient⟩, ⟨1, 3, -(1 / 2)⟩⟩

theorem both_f_interactions_have_physical_nonzero_spectra :
    (fPFragment (-1)).fDoublet.NonvacuousSpinOrbitDoublet ∧
      (fPFragment 1).fDoublet.NonvacuousSpinOrbitDoublet := by
  constructor <;> apply Doublet.nonzero_coupling_realizes_nonvacuous_doublet <;>
    norm_num [fPFragment]

theorem reversing_the_interaction_preserves_labels_but_not_binding_order :
    (fPFragment 1).fDoublet.PhysicalPartners ∧
      ¬(-(fPFragment 1).fDoublet.lowerEnergy <
        -(fPFragment 1).fDoublet.higherEnergy) := by
  refine ⟨both_f_interactions_have_physical_nonzero_spectra.2.1, ?_⟩
  norm_num [fPFragment, Doublet.higher_energy_formula, Doublet.lower_energy_formula]

theorem reversing_the_f_interaction_changes_the_actual_filled_shell :
    (fPFragment (-1)).occupation 1 = 28 ∧
      (fPFragment 1).occupation 1 = 26 ∧
        (fPFragment (-1)).fDoublet.higherCapacity =
          (fPFragment 1).fDoublet.higherCapacity := by
  norm_num [ShellFragment.occupation, fPFragment, Doublet.occupiedStateCount,
    Doublet.higherCapacity, Doublet.lowerCapacity, Doublet.lowerTwiceJ,
    Doublet.higherTwiceJ, Doublet.higher_energy_formula, Doublet.lower_energy_formula]

theorem a_nonzero_f_splitting_does_not_supply_the_twenty_eight_closure :
    (fPFragment 1).fDoublet.NonvacuousSpinOrbitDoublet ∧
      ¬(fPFragment 1).occupation 1 = 28 := by
  refine ⟨both_f_interactions_have_physical_nonzero_spectra.2, ?_⟩
  rw [reversing_the_f_interaction_changes_the_actual_filled_shell.2.1]
  decide

end InteractionControls

end Countermodels

end ShellFramework

end PhysicsLogic.Papers.Mayer1949
