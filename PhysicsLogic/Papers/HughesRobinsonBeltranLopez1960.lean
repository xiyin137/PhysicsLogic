import PhysicsLogic.Framework.ControlledResonanceModelTest
import PhysicsLogic.Philosophy.Evidence
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Formal Logic of Hughes, Robinson, and Beltran-Lopez 1960

This module parses the original nuclear-resonance search for anisotropy of
inertial mass. The paper tests a selected galactic `P2` model through atomic
Zeeman scans and a lithium-7 nuclear-resonance line. Its null observations
produce finite upper bounds only after frequency-reference, magnetic-field,
line-width, and model calculations are supplied.

The result is not exact mass isotropy, not an unrestricted test of every
angular dependence, and not a proof of a modern equivalence principle.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Framework

universe
  uTheory uModel uEvidence uAtomicSpecies uNucleus uTransition uOrientation uTime
  uFrequency uWidth uBound uRegime

/-- The protected sidereal nuclear null route is not a gamma-redshift derivation. -/
inductive HughesControlledResonanceDerivation where
  | protectedSiderealLithiumLineP2FormulaAndFiniteNuclearBound

structure HughesTypes where
  Theory : Type uTheory
  Model : Type uModel
  Evidence : Type uEvidence
  AtomicSpecies : Type uAtomicSpecies
  Nucleus : Type uNucleus
  Transition : Type uTransition
  Orientation : Type uOrientation
  Time : Type uTime
  Frequency : Type uFrequency
  Width : Type uWidth
  Bound : Type uBound
  Regime : Type uRegime

/-!
The p. 343 distinction between proton and lithium resonances can be exposed
in a diagonal rank-two spin response. This is a first-order model in the
field-defined spin basis, not a derivation of nuclear structure. Energies
are divided by Planck's constant. The coefficient q includes the selected
angular dependence and the independent nuclear matrix element; no universal
conversion from q to Delta m / m is asserted. Mixing with other levels and
the instrumental conversion of unresolved splitting to line broadening are
separate physical obligations.
-/
namespace RankTwoNuclearSpectrum

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The allowed magnetic numbers are -j, -j+1, ..., j with 2j integral.
The scalar term has been removed; the rank-two diagonal term is retained. -/
def levelEnergy (twiceSpin : Nat) (larmor q : Real)
    (level : Fin (twiceSpin + 1)) : Real :=
  let j := (twiceSpin : Real) / 2
  let m := (level.val : Real) - j
  larmor * m + q * (3 * m ^ 2 - j * (j + 1))

/-- A signed adjacent gap. Positivity is required before interpreting it
as a positive resonance frequency in this ordering of the levels. -/
def adjacentFrequency (twiceSpin : Nat) (larmor q : Real)
    (line : Fin twiceSpin) : Real :=
  levelEnergy twiceSpin larmor q line.succ -
    levelEnergy twiceSpin larmor q line.castSucc

theorem spin_half_reference_gap_is_unchanged (larmor q : Real) :
    adjacentFrequency 1 larmor q 0 = larmor := by
  norm_num [adjacentFrequency, levelEnergy]
  ring

theorem spin_three_halves_has_three_explicit_gaps (larmor q : Real) :
    adjacentFrequency 3 larmor q 0 = larmor - 6 * q /\
      adjacentFrequency 3 larmor q 1 = larmor /\
        adjacentFrequency 3 larmor q 2 = larmor + 6 * q := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [adjacentFrequency, levelEnergy] <;> ring

theorem all_three_gaps_are_positive_iff (larmor q : Real) :
    (forall line, 0 < adjacentFrequency 3 larmor q line) <->
      6 * |q| < larmor := by
  have gaps := spin_three_halves_has_three_explicit_gaps larmor q
  constructor
  · intro positive
    have left := positive 0
    have right := positive 2
    rw [gaps.1] at left
    rw [gaps.2.2] at right
    rcases le_total 0 q with nonnegative | nonpositive
    · rw [abs_of_nonneg nonnegative]
      linarith
    · rw [abs_of_nonpos nonpositive]
      linarith
  · intro small line
    have upper := le_abs_self q
    have lower := neg_le_abs q
    fin_cases line
    · change 0 < adjacentFrequency 3 larmor q 0
      rw [gaps.1]
      linarith
    · change 0 < adjacentFrequency 3 larmor q 1
      rw [gaps.2.1]
      linarith [abs_nonneg q]
    · change 0 < adjacentFrequency 3 larmor q 2
      rw [gaps.2.2]
      linarith

theorem a_single_gap_value_iff_zero_rank_two_response (larmor q : Real) :
    (exists frequency, forall line, adjacentFrequency 3 larmor q line = frequency) <->
      q = 0 := by
  have gaps := spin_three_halves_has_three_explicit_gaps larmor q
  constructor
  · rintro ⟨frequency, equal⟩
    have left := equal 0
    have middle := equal 1
    rw [gaps.1] at left
    rw [gaps.2.1] at middle
    linarith
  · intro zero
    refine ⟨larmor, ?_⟩
    intro line
    fin_cases line <;> simp [zero, adjacentFrequency, levelEnergy] <;> ring

theorem nonzero_rank_two_response_separates_all_three_gaps
    (larmor q : Real) (nonzero : q ≠ 0) :
    adjacentFrequency 3 larmor q 0 ≠ adjacentFrequency 3 larmor q 1 /\
      adjacentFrequency 3 larmor q 1 ≠ adjacentFrequency 3 larmor q 2 /\
        adjacentFrequency 3 larmor q 0 ≠ adjacentFrequency 3 larmor q 2 := by
  have gaps := spin_three_halves_has_three_explicit_gaps larmor q
  rw [gaps.1, gaps.2.1, gaps.2.2]
  constructor
  · intro equal
    apply nonzero
    linarith
  · constructor <;> intro equal <;> apply nonzero <;> linarith

/-- One fixed P2 response vanishes at an admissible intermediate cosine but
not at alignment. An unsplit configuration therefore does not establish
isotropy of that same model. These are not the published galactic angles
or a calculation of measured line width. -/
theorem one_unsplit_configuration_does_not_supply_global_isotropy :
    let response := fun cosine : Real => (3 * cosine ^ 2 - 1) / 2
    0 < Real.sqrt ((1 : Real) / 3) /\
      Real.sqrt ((1 : Real) / 3) < 1 /\
        (forall line, adjacentFrequency 3 10
          (response (Real.sqrt ((1 : Real) / 3))) line = 10) /\
          (forall line, 0 < adjacentFrequency 3 10 (response 1) line) /\
            ¬exists frequency, forall line,
              adjacentFrequency 3 10 (response 1) line = frequency := by
  dsimp only
  have square : (Real.sqrt ((1 : Real) / 3)) ^ 2 = (1 : Real) / 3 :=
    Real.sq_sqrt (by norm_num)
  have nullValue : (3 * (Real.sqrt ((1 : Real) / 3)) ^ 2 - 1) / 2 = 0 := by
    rw [square]
    norm_num
  have alignedValue : (3 * (1 : Real) ^ 2 - 1) / 2 = 1 := by norm_num
  rw [nullValue, alignedValue]
  refine ⟨?_, ?_, ?_, (all_three_gaps_are_positive_iff 10 1).2 (by norm_num), ?_⟩
  · nlinarith [Real.sqrt_nonneg ((1 : Real) / 3)]
  · nlinarith [Real.sqrt_nonneg ((1 : Real) / 3)]
  · intro line
    fin_cases line <;> norm_num [adjacentFrequency, levelEnergy]
  · rw [a_single_gap_value_iff_zero_rank_two_response]
    norm_num

/-- An anisotropy-insensitive proton transition can still track a changing
magnetic field through its ordinary Larmor frequency. -/
theorem rank_two_insensitivity_does_not_stabilize_the_larmor_frequency
    (first second firstQ secondQ : Real)
    (firstPositive : 0 < first) (secondPositive : 0 < second)
    (changed : first ≠ second) :
    0 < adjacentFrequency 1 first firstQ 0 /\
      0 < adjacentFrequency 1 second secondQ 0 /\
        adjacentFrequency 1 first firstQ 0 - first = 0 /\
          adjacentFrequency 1 second secondQ 0 - second = 0 /\
            adjacentFrequency 1 first firstQ 0 ≠ adjacentFrequency 1 second secondQ 0 := by
  simpa only [spin_half_reference_gap_is_unchanged, sub_self] using
    And.intro firstPositive (And.intro secondPositive
      (And.intro (rfl : (0 : Real) = 0) (And.intro (rfl : (0 : Real) = 0) changed)))

end
end RankTwoNuclearSpectrum

/--
Equation (2) on journal p. 342, kept as a scalar readout rather than a named
`P2`-dependence label. The paper treats the angular factor as the second
Legendre polynomial of the cosine between the acceleration direction and the
galactic center. The kinetic-energy and binding-energy-shift values stay
paper-local: Lean checks the displayed relation without rebuilding the
atomic-structure calculation.
-/
structure AtomicP2EnergyFormulaReadout where
  anisotropicMassRatioValue : Real
  averageKineticEnergyValue : Real
  galacticAngleCosineValue : Real
  legendreP2Value : Real
  anisotropicBindingEnergyShiftValue : Real

namespace AtomicP2EnergyFormulaReadout

/-- The selected kinetic energy and cosine lie in the physical scalar domain. -/
def FormulaDomainAt
    (readout : AtomicP2EnergyFormulaReadout) : Prop :=
  0 ≤ readout.averageKineticEnergyValue /\
    -1 ≤ readout.galacticAngleCosineValue /\
      readout.galacticAngleCosineValue ≤ 1

/--
The paper names `P_2` as the order-two Legendre polynomial. This local
definition exposes the actual angular dependence rather than allowing an
arbitrary value to travel under the `P2` name.
-/
def LegendreP2EquationAt
    (readout : AtomicP2EnergyFormulaReadout) : Prop :=
  readout.legendreP2Value =
    (3 * readout.galacticAngleCosineValue ^ 2 - 1) / 2

/--
Journal p. 342, equation (2): the anisotropic contribution to the selected
binding energy is `(Delta m / m) * T * P_2(cos theta)`.
-/
def EquationTwoAt
    (readout : AtomicP2EnergyFormulaReadout) : Prop :=
  readout.anisotropicBindingEnergyShiftValue =
    readout.anisotropicMassRatioValue *
      readout.averageKineticEnergyValue * readout.legendreP2Value

def SourceFormulaAt
    (readout : AtomicP2EnergyFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.LegendreP2EquationAt /\
      readout.EquationTwoAt

/-- With no anisotropic mass term, equation (2) carries no binding-energy shift. -/
theorem zero_anisotropy_ratio_forces_zero_binding_energy_shift
    (readout : AtomicP2EnergyFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (zeroRatio : readout.anisotropicMassRatioValue = 0) :
    readout.anisotropicBindingEnergyShiftValue = 0 := by
  rcases formula with ⟨_domain, _p2, shift⟩
  rw [shift, zeroRatio]
  ring

/--
For acceleration aligned with the galactic direction, the exposed polynomial
has `P_2(1) = 1`, so equation (2) reduces to the full anisotropic ratio times
the selected kinetic energy.
-/
theorem parallel_acceleration_uses_full_p2_shift
    (readout : AtomicP2EnergyFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (parallel : readout.galacticAngleCosineValue = 1) :
    readout.legendreP2Value = 1 /\
      readout.anisotropicBindingEnergyShiftValue =
        readout.anisotropicMassRatioValue *
          readout.averageKineticEnergyValue := by
  rcases formula with ⟨_domain, p2, shift⟩
  constructor
  · rw [p2, parallel]
    norm_num
  · rw [shift, p2, parallel]
    ring

def namedP2EnergyCalculation
    (readout : AtomicP2EnergyFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.anisotropicMassRatioValue = 1 /\
      readout.averageKineticEnergyValue = 1 /\
        readout.galacticAngleCosineValue = 1 /\
          readout.legendreP2Value = 0 /\
            readout.anisotropicBindingEnergyShiftValue = 0

def wrongNamedP2EnergyReadout : AtomicP2EnergyFormulaReadout where
  anisotropicMassRatioValue := 1
  averageKineticEnergyValue := 1
  galacticAngleCosineValue := 1
  legendreP2Value := 0
  anisotropicBindingEnergyShiftValue := 0

/--
A calculation merely called `P2` can keep a false aligned polynomial value;
the source formula blocks that substitution.
-/
theorem named_p2_energy_calculation_does_not_supply_equation_two :
    namedP2EnergyCalculation wrongNamedP2EnergyReadout /\
      Not wrongNamedP2EnergyReadout.SourceFormulaAt := by
  constructor
  · norm_num [namedP2EnergyCalculation, FormulaDomainAt,
      wrongNamedP2EnergyReadout]
  · intro formula
    rcases formula with ⟨_domain, p2, _shift⟩
    norm_num [LegendreP2EquationAt, wrongNamedP2EnergyReadout] at p2
    have impossible : (0 : Real) = 1 := by
      calc
        (0 : Real) = (2 : Real) / 2 := p2
        _ = 1 := by norm_num
    norm_num at impossible

end AtomicP2EnergyFormulaReadout

/--
The finite numerical readouts printed on journal p. 343, kept together with
the selected paper-local objects to which they refer. The historical
frequency units are retained literally: Mc/sec, kc/sec, cycles/sec, gauss,
and parts per million.
-/
structure ReportedFiniteReadout (T : HughesTypes) where
  nearGalacticOrientation : T.Orientation
  farGalacticOrientation : T.Orientation
  halfSiderealDay : T.Time
  chlorineExperimentalError : T.Frequency
  lithiumObservedWidth : T.Width
  lithiumExpectedWidth : T.Width
  lithiumExcessWidthLimit : T.Width
  atomicAnisotropyBound : T.Bound
  oxygenAnisotropyBound : T.Bound
  nuclearAnisotropyBound : T.Bound

  nearGalacticAngleDegrees : Real
  farGalacticAngleDegrees : Real
  halfSiderealHours : Real
  chlorineTransitionMegacyclesPerSecond : Real
  chlorineFieldGauss : Real
  chlorineExperimentalErrorKilocyclesPerSecond : Real
  atomicBoundRatio : Real
  oxygenBoundRatio : Real
  lithiumFieldGauss : Real
  lithiumObservedWidthPartsPerMillion : Real
  lithiumExpectedWidthPartsPerMillion : Real
  lithiumExpectedWidthUncertaintyPartsPerMillion : Real
  lithiumExcessBroadeningCyclesPerSecond : Real
  nuclearBoundRatio : Real
  galacticP2EstimateRatio : Real

namespace ReportedFiniteReadout

variable {T : HughesTypes}

/--
Journal p. 343, left column: the chlorine transition is followed for twelve
hours while the horizontal south direction moves from within 22 degrees of
the galactic center to 104 degrees away. The selected transition is about
9190 Mc/sec in 4730 gauss, with no variation within 30 kc/sec; the chlorine
conversion gives the reported order-`10^-10` bound.
-/
def AtomicSourceNumbersAt
    (readout : ReportedFiniteReadout T) : Prop :=
  readout.nearGalacticAngleDegrees = 22 /\
    readout.farGalacticAngleDegrees = 104 /\
      readout.halfSiderealHours = 12 /\
        readout.chlorineTransitionMegacyclesPerSecond = 9190 /\
          readout.chlorineFieldGauss = 4730 /\
            readout.chlorineExperimentalErrorKilocyclesPerSecond = 30 /\
              readout.atomicBoundRatio = (1 : Real) / 10 ^ 10

/--
Journal p. 343, right column before the lithium discussion: the independent
oxygen transition-pair comparison gives the reported order-`10^-10`
bound.
-/
def OxygenSourceNumbersAt
    (readout : ReportedFiniteReadout T) : Prop :=
  readout.oxygenBoundRatio = (1 : Real) / 10 ^ 10

/--
Journal p. 343, right column: the lithium run uses about 4700 gauss, sees
one line of width 4.3 ppm against an expected `5.0 plus-or-minus 1` ppm
instrumental width, allows at most 8 cycles/sec of anisotropy broadening,
and obtains `Delta m / m <= 10^-20`. The comparison value
`3 x 10^-10` is the paper's stated galactic `P_2`
estimate at `nu = 0`.
-/
def NuclearSourceNumbersAt
    (readout : ReportedFiniteReadout T) : Prop :=
  readout.lithiumFieldGauss = 4700 /\
    readout.lithiumObservedWidthPartsPerMillion = (43 : Real) / 10 /\
      readout.lithiumExpectedWidthPartsPerMillion = 5 /\
        readout.lithiumExpectedWidthUncertaintyPartsPerMillion = 1 /\
          readout.lithiumExcessBroadeningCyclesPerSecond = 8 /\
            readout.nuclearBoundRatio = (1 : Real) / 10 ^ 20 /\
              readout.galacticP2EstimateRatio = (3 : Real) / 10 ^ 10

/-- The printed angular readouts really are distinct numerical directions. -/
theorem atomic_source_numbers_make_reported_angles_distinct
    (readout : ReportedFiniteReadout T)
    (numbers : readout.AtomicSourceNumbersAt) :
    readout.nearGalacticAngleDegrees ≠
      readout.farGalacticAngleDegrees := by
  rcases numbers with
    ⟨near, far, _hours, _frequency, _field, _error, _atomic⟩
  rw [near, far]
  norm_num

/--
The paper's two finite scales are not merely named as "stronger": the
printed nuclear ratio lies strictly below the printed atomic ratio, which
itself lies below the quoted `3 x 10^-10` galactic estimate.
-/
theorem source_numbers_make_nuclear_bound_strictly_below_atomic_and_estimate
    (readout : ReportedFiniteReadout T)
    (atomicNumbers : readout.AtomicSourceNumbersAt)
    (nuclearNumbers : readout.NuclearSourceNumbersAt) :
    readout.nuclearBoundRatio < readout.atomicBoundRatio /\
      readout.atomicBoundRatio < readout.galacticP2EstimateRatio := by
  rcases atomicNumbers with
    ⟨_near, _far, _hours, _frequency, _field, _error, atomic⟩
  rcases nuclearNumbers with
    ⟨_lithiumField, _observed, _expected, _uncertainty, _excess,
      nuclear, estimate⟩
  rw [nuclear, atomic, estimate]
  norm_num

end ReportedFiniteReadout

/-- Paper-local objects and proof-free physical relations. -/
structure HughesFramework (T : HughesTypes) where
  machianAnisotropyTheory : T.Theory
  p2GalacticAnisotropyModel : T.Model
  boundedSelectedAnisotropyModel : T.Model
  combinedNullEvidence : T.Evidence
  chlorineAtom : T.AtomicSpecies
  oxygenAtom : T.AtomicSpecies
  lithiumNucleus : T.Nucleus
  chlorineTransition : T.Transition
  firstOxygenTransition : T.Transition
  secondOxygenTransition : T.Transition
  lithiumTransition : T.Transition
  nearGalacticOrientation : T.Orientation
  farGalacticOrientation : T.Orientation
  halfSiderealDay : T.Time
  atomichronFrequency : T.Frequency
  protonReferenceFrequency : T.Frequency
  chlorineExperimentalError : T.Frequency
  lithiumObservedWidth : T.Width
  lithiumExpectedWidth : T.Width
  lithiumExcessWidthLimit : T.Width
  atomicAnisotropyBound : T.Bound
  oxygenAnisotropyBound : T.Bound
  nuclearAnisotropyBound : T.Bound
  selectedRegime : T.Regime
  atomicP2EnergyFormulaReadout : AtomicP2EnergyFormulaReadout
  reportedFiniteReadout : ReportedFiniteReadout T

  anisotropicMassRatioValueAt : T.Model -> Real
  averageKineticEnergyValueAt : T.Transition -> Real
  galacticAngleCosineValueAt : T.Orientation -> Real
  atomicBindingEnergyShiftValueAt :
    T.Model -> T.Transition -> T.Orientation -> Real

  modelOf : T.Model -> T.Theory -> Prop
  boundedVersionOfAt :
    T.Model -> T.Model -> T.Bound -> T.Regime -> Prop
  evidenceAccessibleAt : T.Evidence -> T.Regime -> Prop
  evidenceObtainedAt : T.Evidence -> T.Regime -> Prop
  evidenceSupportsModelAt : T.Evidence -> T.Model -> T.Regime -> Prop
  evidenceSupportsTheoryAt : T.Evidence -> T.Theory -> T.Regime -> Prop

  p2GalacticModelAppliesAt : T.Model -> T.Regime -> Prop
  predictsOrientationDependentTransitionAt :
    T.Model -> T.Transition -> T.Orientation -> T.Orientation ->
      T.Regime -> Prop
  predictsTripletOrBroadeningAt :
    T.Model -> T.Transition -> T.Regime -> Prop
  earthRotationRelatesOrientationsAt :
    T.Orientation -> T.Orientation -> T.Time -> T.Regime -> Prop

  atomHasTransitionAt : T.AtomicSpecies -> T.Transition -> T.Regime -> Prop
  nucleusHasTransitionAt : T.Nucleus -> T.Transition -> T.Regime -> Prop
  referenceAnisotropyFrequencyShiftAt :
    T.Frequency -> T.Orientation -> T.Regime -> Real
  magneticFieldStabilizedByAt : T.Frequency -> T.Regime -> Prop
  transitionScannedOverAt : T.Transition -> T.Time -> T.Regime -> Prop
  noFrequencyVariationBeyondAt :
    T.Transition -> T.Frequency -> T.Regime -> Prop
  chlorineOuterShellHoleCoulombModelAt :
    T.AtomicSpecies -> T.Regime -> Prop
  atomicModelCalculationYieldsBoundAt :
    T.Model -> T.Transition -> T.Frequency -> T.Bound -> T.Regime -> Prop

  transitionPairComparedAt :
    T.AtomicSpecies -> T.Transition -> T.Transition -> T.Regime -> Prop
  transitionPairCalculationYieldsBoundAt :
    T.Model -> T.Transition -> T.Transition -> T.Bound -> T.Regime -> Prop

  nuclearSpinThreeHalvesAt : T.Nucleus -> T.Regime -> Prop
  singleResonanceLineObservedAt : T.Transition -> T.Regime -> Prop
  observedLineWidthAt : T.Transition -> T.Width -> T.Regime -> Prop
  expectedInstrumentalWidthAt : T.Transition -> T.Width -> T.Regime -> Prop
  excessWidthNoGreaterThanAt : T.Transition -> T.Width -> T.Regime -> Prop
  tripletOrBroadeningExcludedAboveAt :
    T.Model -> T.Transition -> T.Width -> T.Regime -> Prop
  lithiumSinglePThreeHalvesProtonCentralPotentialModelAt :
    T.Nucleus -> T.Regime -> Prop
  nuclearModelCalculationYieldsBoundAt :
    T.Model -> T.Transition -> T.Width -> T.Bound -> T.Regime -> Prop

  boundStrongerThan : T.Bound -> T.Bound -> Prop
  selectedP2AnisotropyExcludedAboveAt :
    T.Model -> T.Bound -> T.Regime -> Prop
  exactMassIsotropyEstablishedAt : T.Regime -> Prop
  otherAngularDependenceTestedAt : T.Regime -> Prop
  arbitraryPreferredDirectionTestedAt : T.Regime -> Prop
  improvedSensitivityProposedAt : T.Transition -> T.Regime -> Prop

namespace HughesFramework

variable {T : HughesTypes}

/-- Zero frequency response to the selected anisotropy at every represented
orientation. This is not immunity to magnetic-field changes or other shifts;
the model and perturbative order belong to the specified regime. -/
def ReferenceInsensitiveAt (framework : HughesFramework T)
    (reference : T.Frequency) (regime : T.Regime) : Prop :=
  forall orientation,
    framework.referenceAnisotropyFrequencyShiftAt reference orientation regime = 0

/-- The spin-half gap supplies the proton control only after the physical
reference response has been identified with that calculated shift at fixed
field. No such identification, nor field stabilization, follows from a name. -/
theorem rank_two_spin_half_response_supplies_proton_reference_control
    (framework : HughesFramework T) (larmor q : T.Orientation -> Real)
    (positiveLarmor : forall orientation, 0 < larmor orientation)
    (response : forall orientation,
      framework.referenceAnisotropyFrequencyShiftAt
          framework.protonReferenceFrequency orientation framework.selectedRegime =
        RankTwoNuclearSpectrum.adjacentFrequency 1 (larmor orientation) (q orientation) 0 -
          larmor orientation) :
    framework.ReferenceInsensitiveAt framework.protonReferenceFrequency
        framework.selectedRegime /\
      forall orientation,
        0 < RankTwoNuclearSpectrum.adjacentFrequency 1 (larmor orientation) (q orientation) 0 := by
  constructor
  · intro orientation
    rw [response, RankTwoNuclearSpectrum.spin_half_reference_gap_is_unchanged, sub_self]
  · intro orientation
    rw [RankTwoNuclearSpectrum.spin_half_reference_gap_is_unchanged]
    exact positiveLarmor orientation

/--
The scalar equation-(2) readout is attached to the exact selected P2 model,
chlorine transition, and near-galactic orientation used by the atomic branch.
The value maps keep this attachment semantic rather than letting an unrelated
real-number tuple satisfy the source formula.
-/
def AtomicFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : HughesFramework T) : Prop :=
  let readout := framework.atomicP2EnergyFormulaReadout
  readout.anisotropicMassRatioValue =
      framework.anisotropicMassRatioValueAt
        framework.p2GalacticAnisotropyModel /\
    readout.averageKineticEnergyValue =
      framework.averageKineticEnergyValueAt framework.chlorineTransition /\
      readout.galacticAngleCosineValue =
        framework.galacticAngleCosineValueAt
          framework.nearGalacticOrientation /\
        readout.anisotropicBindingEnergyShiftValue =
          framework.atomicBindingEnergyShiftValueAt
            framework.p2GalacticAnisotropyModel framework.chlorineTransition
              framework.nearGalacticOrientation

/-- The paper's selected atomic P2 model retains its literal equation (2). -/
def SelectedAtomicP2EnergyFormulaAt
    (framework : HughesFramework T) : Prop :=
  framework.AtomicFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.atomicP2EnergyFormulaReadout.SourceFormulaAt

theorem selected_atomic_p2_formula_retains_equation_two
    (framework : HughesFramework T)
    (formula : framework.SelectedAtomicP2EnergyFormulaAt) :
    framework.atomicP2EnergyFormulaReadout.EquationTwoAt :=
  formula.2.2.2

/--
The journal's chlorine numbers are tied to the exact selected orientations,
half-sidereal interval, finite error, and finite bound objects used by the
atomic branch.
-/
def PrintedAtomicReadoutAt (framework : HughesFramework T) : Prop :=
  let readout := framework.reportedFiniteReadout
  readout.nearGalacticOrientation = framework.nearGalacticOrientation /\
    readout.farGalacticOrientation = framework.farGalacticOrientation /\
      readout.halfSiderealDay = framework.halfSiderealDay /\
        readout.chlorineExperimentalError =
          framework.chlorineExperimentalError /\
          readout.atomicAnisotropyBound = framework.atomicAnisotropyBound /\
            readout.AtomicSourceNumbersAt

/--
The existing oxygen comparison remains a separate branch: its retained
`10^-10` number is tied only to the selected oxygen bound object.
-/
def PrintedOxygenReadoutAt (framework : HughesFramework T) : Prop :=
  let readout := framework.reportedFiniteReadout
  readout.oxygenAnisotropyBound = framework.oxygenAnisotropyBound /\
    readout.OxygenSourceNumbersAt

/--
The journal's lithium numbers are tied to the same selected sidereal
comparison and to the exact width and bound objects used by the nuclear
branch.
-/
def PrintedNuclearReadoutAt (framework : HughesFramework T) : Prop :=
  let readout := framework.reportedFiniteReadout
  readout.nearGalacticOrientation = framework.nearGalacticOrientation /\
    readout.farGalacticOrientation = framework.farGalacticOrientation /\
      readout.halfSiderealDay = framework.halfSiderealDay /\
        readout.lithiumObservedWidth = framework.lithiumObservedWidth /\
          readout.lithiumExpectedWidth = framework.lithiumExpectedWidth /\
            readout.lithiumExcessWidthLimit =
              framework.lithiumExcessWidthLimit /\
              readout.nuclearAnisotropyBound =
                framework.nuclearAnisotropyBound /\
                readout.NuclearSourceNumbersAt

/--
The paper's selected galactic comparison uses two genuinely different
orientations of the laboratory field relative to the galactic center.  The
physical content must not be hidden inside the name of an orientation-indexed
prediction relation.
-/
def DistinctGalacticOrientations (framework : HughesFramework T) : Prop :=
  framework.nearGalacticOrientation ≠ framework.farGalacticOrientation

/--
Earth rotation carries the fixed laboratory field between the two distinct
galactic orientations during the selected half-sidereal interval.
-/
def SiderealOrientationChange (framework : HughesFramework T) : Prop :=
  framework.DistinctGalacticOrientations /\
    framework.earthRotationRelatesOrientationsAt
      framework.nearGalacticOrientation framework.farGalacticOrientation
        framework.halfSiderealDay framework.selectedRegime

def SelectedP2ModelSetup (framework : HughesFramework T) : Prop :=
  framework.modelOf framework.p2GalacticAnisotropyModel
      framework.machianAnisotropyTheory /\
    framework.DistinctGalacticOrientations /\
    framework.p2GalacticModelAppliesAt
      framework.p2GalacticAnisotropyModel framework.selectedRegime /\
    framework.predictsOrientationDependentTransitionAt
      framework.p2GalacticAnisotropyModel framework.chlorineTransition
        framework.nearGalacticOrientation framework.farGalacticOrientation
          framework.selectedRegime /\
    framework.predictsTripletOrBroadeningAt
      framework.p2GalacticAnisotropyModel framework.lithiumTransition
        framework.selectedRegime

def AtomicScanSetup (framework : HughesFramework T) : Prop :=
  framework.atomHasTransitionAt framework.chlorineAtom
      framework.chlorineTransition framework.selectedRegime /\
    framework.SiderealOrientationChange /\
    framework.ReferenceInsensitiveAt
      framework.atomichronFrequency framework.selectedRegime /\
    framework.ReferenceInsensitiveAt
      framework.protonReferenceFrequency framework.selectedRegime /\
    framework.magneticFieldStabilizedByAt
      framework.protonReferenceFrequency framework.selectedRegime /\
    framework.transitionScannedOverAt framework.chlorineTransition
      framework.halfSiderealDay framework.selectedRegime

def AtomicNullObservation (framework : HughesFramework T) : Prop :=
  framework.noFrequencyVariationBeyondAt framework.chlorineTransition
      framework.chlorineExperimentalError framework.selectedRegime /\
    framework.PrintedAtomicReadoutAt

def AtomicBoundCalculation (framework : HughesFramework T) : Prop :=
  framework.chlorineOuterShellHoleCoulombModelAt
      framework.chlorineAtom framework.selectedRegime /\
    (framework.SelectedP2ModelSetup ->
      framework.SelectedAtomicP2EnergyFormulaAt ->
        framework.AtomicScanSetup ->
          framework.AtomicNullObservation ->
            framework.atomicModelCalculationYieldsBoundAt
              framework.p2GalacticAnisotropyModel framework.chlorineTransition
                framework.chlorineExperimentalError
                  framework.atomicAnisotropyBound framework.selectedRegime)

def EstablishedAtomicBound (framework : HughesFramework T) : Prop :=
  framework.SelectedP2ModelSetup /\
    framework.SelectedAtomicP2EnergyFormulaAt /\
      framework.AtomicScanSetup /\
        framework.AtomicNullObservation /\
          framework.chlorineOuterShellHoleCoulombModelAt
              framework.chlorineAtom framework.selectedRegime /\
            framework.atomicModelCalculationYieldsBoundAt
              framework.p2GalacticAnisotropyModel framework.chlorineTransition
                framework.chlorineExperimentalError
                  framework.atomicAnisotropyBound framework.selectedRegime

theorem atomic_scan_and_model_calculation_establish_bound
    (framework : HughesFramework T)
    (model : framework.SelectedP2ModelSetup)
    (formula : framework.SelectedAtomicP2EnergyFormulaAt)
    (setup : framework.AtomicScanSetup)
    (observation : framework.AtomicNullObservation)
    (calculation : framework.AtomicBoundCalculation) :
    framework.EstablishedAtomicBound :=
  ⟨model, formula, setup, observation, calculation.1,
    calculation.2 model formula setup observation⟩

/-- The established chlorine bound retains the actual finite p. 343 readout. -/
theorem established_atomic_bound_retains_printed_atomic_readout
    (framework : HughesFramework T)
    (atomic : framework.EstablishedAtomicBound) :
    framework.PrintedAtomicReadoutAt := by
  rcases atomic with
    ⟨_model, _formula, _setup, ⟨_null, readout⟩, _structureModel, _bound⟩
  exact readout

def OxygenComparisonAssessment (framework : HughesFramework T) : Prop :=
  framework.atomHasTransitionAt framework.oxygenAtom
      framework.firstOxygenTransition framework.selectedRegime /\
    framework.atomHasTransitionAt framework.oxygenAtom
      framework.secondOxygenTransition framework.selectedRegime /\
    framework.transitionPairComparedAt framework.oxygenAtom
      framework.firstOxygenTransition framework.secondOxygenTransition
        framework.selectedRegime /\
    framework.transitionPairCalculationYieldsBoundAt
      framework.p2GalacticAnisotropyModel framework.firstOxygenTransition
        framework.secondOxygenTransition framework.oxygenAnisotropyBound
          framework.selectedRegime /\
      framework.PrintedOxygenReadoutAt

/-- The independent oxygen comparison retains its own printed finite bound. -/
theorem oxygen_comparison_retains_printed_oxygen_readout
    (framework : HughesFramework T)
    (oxygen : framework.OxygenComparisonAssessment) :
    framework.PrintedOxygenReadoutAt := by
  exact oxygen.2.2.2.2

def NuclearScanSetup (framework : HughesFramework T) : Prop :=
  framework.nucleusHasTransitionAt framework.lithiumNucleus
      framework.lithiumTransition framework.selectedRegime /\
    framework.nuclearSpinThreeHalvesAt framework.lithiumNucleus
      framework.selectedRegime /\
    framework.SiderealOrientationChange /\
    framework.ReferenceInsensitiveAt
      framework.atomichronFrequency framework.selectedRegime /\
    framework.ReferenceInsensitiveAt
      framework.protonReferenceFrequency framework.selectedRegime /\
    framework.magneticFieldStabilizedByAt
      framework.protonReferenceFrequency framework.selectedRegime /\
    framework.transitionScannedOverAt framework.lithiumTransition
      framework.halfSiderealDay framework.selectedRegime

/-- Journal p. 343: the nuclear route uses the Atomichron as well as the
proton resonance; it does not borrow its frequency standard from the atomic
scan's successful conclusion. Both insensitivity claims remain explicit
selected-model inputs, not derivations of clock or nuclear dynamics. -/
theorem nuclear_scan_requires_both_frequency_reference_controls
    (framework : HughesFramework T)
    (setup : framework.NuclearScanSetup) :
    framework.ReferenceInsensitiveAt
        framework.atomichronFrequency framework.selectedRegime /\
      framework.ReferenceInsensitiveAt
        framework.protonReferenceFrequency framework.selectedRegime :=
  ⟨setup.2.2.2.1, setup.2.2.2.2.1⟩

def NuclearLineObservation (framework : HughesFramework T) : Prop :=
  framework.singleResonanceLineObservedAt framework.lithiumTransition
      framework.selectedRegime /\
    framework.observedLineWidthAt framework.lithiumTransition
      framework.lithiumObservedWidth framework.selectedRegime /\
    framework.expectedInstrumentalWidthAt framework.lithiumTransition
      framework.lithiumExpectedWidth framework.selectedRegime /\
    framework.excessWidthNoGreaterThanAt framework.lithiumTransition
      framework.lithiumExcessWidthLimit framework.selectedRegime /\
    framework.PrintedNuclearReadoutAt

/--
The lithium observation first excludes the selected model's predicted
triplet-or-unresolved-broadening signature above the residual line-width
allowance.  The nuclear structure model is a later, separate conversion of
that excluded signature into a bound on the selected P2 anisotropy.
-/
def NuclearLineSignatureCalculation (framework : HughesFramework T) : Prop :=
  framework.SelectedP2ModelSetup ->
    framework.NuclearScanSetup ->
      framework.NuclearLineObservation ->
        framework.tripletOrBroadeningExcludedAboveAt
          framework.p2GalacticAnisotropyModel framework.lithiumTransition
            framework.lithiumExcessWidthLimit framework.selectedRegime

theorem single_lithium_line_and_width_limit_exclude_predicted_signature
    (framework : HughesFramework T)
    (model : framework.SelectedP2ModelSetup)
    (setup : framework.NuclearScanSetup)
    (observation : framework.NuclearLineObservation)
    (calculation : framework.NuclearLineSignatureCalculation) :
    framework.tripletOrBroadeningExcludedAboveAt
      framework.p2GalacticAnisotropyModel framework.lithiumTransition
        framework.lithiumExcessWidthLimit framework.selectedRegime :=
  calculation model setup observation

def NuclearBoundCalculation (framework : HughesFramework T) : Prop :=
  framework.lithiumSinglePThreeHalvesProtonCentralPotentialModelAt
      framework.lithiumNucleus framework.selectedRegime /\
    (framework.SelectedP2ModelSetup ->
      framework.NuclearScanSetup ->
        framework.NuclearLineObservation ->
          framework.tripletOrBroadeningExcludedAboveAt
              framework.p2GalacticAnisotropyModel framework.lithiumTransition
                framework.lithiumExcessWidthLimit framework.selectedRegime ->
            framework.nuclearModelCalculationYieldsBoundAt
              framework.p2GalacticAnisotropyModel framework.lithiumTransition
                framework.lithiumExcessWidthLimit
                  framework.nuclearAnisotropyBound framework.selectedRegime)

def EstablishedNuclearBound (framework : HughesFramework T) : Prop :=
  framework.SelectedP2ModelSetup /\
    framework.NuclearScanSetup /\
      framework.NuclearLineObservation /\
        framework.tripletOrBroadeningExcludedAboveAt
            framework.p2GalacticAnisotropyModel framework.lithiumTransition
              framework.lithiumExcessWidthLimit framework.selectedRegime /\
          framework.lithiumSinglePThreeHalvesProtonCentralPotentialModelAt
              framework.lithiumNucleus framework.selectedRegime /\
            framework.nuclearModelCalculationYieldsBoundAt
              framework.p2GalacticAnisotropyModel framework.lithiumTransition
                framework.lithiumExcessWidthLimit
                  framework.nuclearAnisotropyBound framework.selectedRegime

theorem nuclear_line_and_model_calculation_establish_bound
    (framework : HughesFramework T)
    (model : framework.SelectedP2ModelSetup)
    (setup : framework.NuclearScanSetup)
    (observation : framework.NuclearLineObservation)
    (signatureCalculation : framework.NuclearLineSignatureCalculation)
    (calculation : framework.NuclearBoundCalculation) :
    framework.EstablishedNuclearBound :=
  have signature :=
    framework.single_lithium_line_and_width_limit_exclude_predicted_signature
      model setup observation signatureCalculation
  ⟨model, setup, observation, signature, calculation.1,
    calculation.2 model setup observation signature⟩

/-- The established lithium bound retains the actual finite p. 343 readout. -/
theorem established_nuclear_bound_retains_printed_nuclear_readout
    (framework : HughesFramework T)
    (nuclear : framework.EstablishedNuclearBound) :
    framework.PrintedNuclearReadoutAt := by
  rcases nuclear with
    ⟨_model, _setup,
      ⟨_singleLine, _observed, _expected, _excess, readout⟩,
      _signature, _structureModel, _bound⟩
  exact readout

theorem excluded_signature_and_model_calculation_establish_bound
    (framework : HughesFramework T)
    (model : framework.SelectedP2ModelSetup)
    (setup : framework.NuclearScanSetup)
    (observation : framework.NuclearLineObservation)
    (signature :
      framework.tripletOrBroadeningExcludedAboveAt
        framework.p2GalacticAnisotropyModel framework.lithiumTransition
          framework.lithiumExcessWidthLimit framework.selectedRegime)
    (calculation : framework.NuclearBoundCalculation) :
    framework.EstablishedNuclearBound :=
  ⟨model, setup, observation, signature, calculation.1,
    calculation.2 model setup observation signature⟩

def SelectedModelExclusionBridge (framework : HughesFramework T) : Prop :=
  framework.EstablishedAtomicBound ->
    framework.EstablishedNuclearBound ->
      framework.selectedP2AnisotropyExcludedAboveAt
        framework.p2GalacticAnisotropyModel
          framework.nuclearAnisotropyBound framework.selectedRegime

/--
The paper reports more than a named comparison: the nuclear line gives a
strictly stronger finite sensitivity than the atomic scan.  Equality of the
two retained bounds therefore cannot satisfy this source claim.
-/
def StrictNuclearSensitivityImprovement
    (framework : HughesFramework T) : Prop :=
  framework.boundStrongerThan framework.nuclearAnisotropyBound
      framework.atomicAnisotropyBound /\
    framework.nuclearAnisotropyBound ≠ framework.atomicAnisotropyBound

def EstablishedScopedAnisotropyAssessment
    (framework : HughesFramework T) : Prop :=
  framework.EstablishedAtomicBound /\
    framework.OxygenComparisonAssessment /\
      framework.EstablishedNuclearBound /\
        framework.StrictNuclearSensitivityImprovement /\
        framework.selectedP2AnisotropyExcludedAboveAt
          framework.p2GalacticAnisotropyModel
            framework.nuclearAnisotropyBound framework.selectedRegime /\
        framework.boundedVersionOfAt framework.boundedSelectedAnisotropyModel
          framework.p2GalacticAnisotropyModel framework.nuclearAnisotropyBound
            framework.selectedRegime /\
        Not (framework.exactMassIsotropyEstablishedAt framework.selectedRegime) /\
        Not (framework.otherAngularDependenceTestedAt framework.selectedRegime) /\
        Not (framework.arbitraryPreferredDirectionTestedAt
          framework.selectedRegime) /\
        framework.improvedSensitivityProposedAt framework.lithiumTransition
          framework.selectedRegime

theorem independent_bounds_establish_scoped_anisotropy_assessment
    (framework : HughesFramework T)
    (atomic : framework.EstablishedAtomicBound)
    (oxygen : framework.OxygenComparisonAssessment)
    (nuclear : framework.EstablishedNuclearBound)
    (stronger : framework.StrictNuclearSensitivityImprovement)
    (exclusion : framework.SelectedModelExclusionBridge)
    (boundedModel : framework.boundedVersionOfAt
      framework.boundedSelectedAnisotropyModel
        framework.p2GalacticAnisotropyModel framework.nuclearAnisotropyBound
          framework.selectedRegime)
    (notExact : Not (framework.exactMassIsotropyEstablishedAt
      framework.selectedRegime))
    (otherDependenceOpen : Not (framework.otherAngularDependenceTestedAt
      framework.selectedRegime))
    (otherDirectionsOpen : Not (framework.arbitraryPreferredDirectionTestedAt
      framework.selectedRegime))
    (improvement : framework.improvedSensitivityProposedAt
      framework.lithiumTransition framework.selectedRegime) :
    framework.EstablishedScopedAnisotropyAssessment :=
  ⟨atomic, oxygen, nuclear, stronger, exclusion atomic nuclear, boundedModel,
    notExact, otherDependenceOpen, otherDirectionsOpen, improvement⟩

theorem selected_p2_model_requires_distinct_galactic_orientations
    (framework : HughesFramework T)
    (model : framework.SelectedP2ModelSetup) :
    framework.DistinctGalacticOrientations :=
  model.2.1

theorem atomic_scan_requires_distinct_sidereal_orientation_change
    (framework : HughesFramework T)
    (setup : framework.AtomicScanSetup) :
    framework.SiderealOrientationChange :=
  setup.2.1

theorem nuclear_scan_requires_distinct_sidereal_orientation_change
    (framework : HughesFramework T)
    (setup : framework.NuclearScanSetup) :
    framework.SiderealOrientationChange :=
  setup.2.2.1

theorem scoped_assessment_retains_strict_nuclear_sensitivity_improvement
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    framework.StrictNuclearSensitivityImprovement := by
  rcases assessment with
    ⟨_atomic, _oxygen, _nuclear, stronger, _exclusion, _bounded,
      _notExact, _otherDependenceOpen, _otherDirectionsOpen, _improvement⟩
  exact stronger

/--
The combined assessment does not discard either finite source-number
package when it passes from the separate atomic and nuclear bounds to the
scoped model conclusion.
-/
theorem scoped_assessment_retains_printed_finite_readouts
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    framework.PrintedAtomicReadoutAt /\
      framework.PrintedOxygenReadoutAt /\
        framework.PrintedNuclearReadoutAt := by
  rcases assessment with
    ⟨atomic, oxygen, nuclear, _stronger, _exclusion, _bounded,
      _notExact, _otherDependenceOpen, _otherDirectionsOpen, _improvement⟩
  exact
    ⟨framework.established_atomic_bound_retains_printed_atomic_readout
        atomic,
      framework.oxygen_comparison_retains_printed_oxygen_readout oxygen,
      framework.established_nuclear_bound_retains_printed_nuclear_readout
        nuclear⟩

/--
The source-level finite hierarchy is inherited by the scoped conclusion:
the lithium ratio is below the chlorine ratio, and the chlorine ratio is
below the quoted galactic `P_2` estimate.
-/
theorem scoped_assessment_retains_numeric_sensitivity_hierarchy
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    framework.reportedFiniteReadout.nuclearBoundRatio <
        framework.reportedFiniteReadout.atomicBoundRatio /\
      framework.reportedFiniteReadout.atomicBoundRatio <
        framework.reportedFiniteReadout.galacticP2EstimateRatio := by
  rcases framework.scoped_assessment_retains_printed_finite_readouts
      assessment with ⟨atomicReadout, _oxygenReadout, nuclearReadout⟩
  rcases atomicReadout with
    ⟨_near, _far, _day, _error, _atomicBound, atomicNumbers⟩
  rcases nuclearReadout with
    ⟨_near, _far, _day, _observed, _expected, _excess,
      _nuclearBound, nuclearNumbers⟩
  exact
    ReportedFiniteReadout.source_numbers_make_nuclear_bound_strictly_below_atomic_and_estimate
      framework.reportedFiniteReadout atomicNumbers nuclearNumbers

/--
The finite nuclear limit remains a statement about the selected galactic P2
model.  Hughes, Robinson, and Beltran-Lopez explicitly leave other angular
laws and preferred directions for later experiments.
-/
theorem scoped_assessment_retains_selected_p2_scope_and_open_extensions
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    framework.selectedP2AnisotropyExcludedAboveAt
        framework.p2GalacticAnisotropyModel framework.nuclearAnisotropyBound
          framework.selectedRegime /\
      Not (framework.exactMassIsotropyEstablishedAt framework.selectedRegime) /\
        Not (framework.otherAngularDependenceTestedAt
          framework.selectedRegime) /\
          Not (framework.arbitraryPreferredDirectionTestedAt
            framework.selectedRegime) := by
  rcases assessment with
    ⟨_atomic, _oxygen, _nuclear, _stronger, exclusion, _bounded,
      notExact, otherDependenceOpen, otherDirectionsOpen, _improvement⟩
  exact ⟨exclusion, notExact, otherDependenceOpen, otherDirectionsOpen⟩

def toEvidenceSupportContext (framework : HughesFramework T) :
    EvidenceSupportContext T.Theory T.Model T.Evidence T.Regime where
  modelEvidence :=
    { accessible := framework.evidenceAccessibleAt
      obtains := framework.evidenceObtainedAt
      supportsModel := framework.evidenceSupportsModelAt }
  modelOf := framework.modelOf
  supportsTheory := framework.evidenceSupportsTheoryAt

def ScopedAssessmentSupportsBoundedModel
    (framework : HughesFramework T) : Prop :=
  framework.EstablishedScopedAnisotropyAssessment ->
    framework.evidenceSupportsModelAt framework.combinedNullEvidence
      framework.boundedSelectedAnisotropyModel framework.selectedRegime

theorem scoped_assessment_realizes_model_support_only_through_bridge
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment)
    (accessible : framework.evidenceAccessibleAt
      framework.combinedNullEvidence framework.selectedRegime)
    (obtained : framework.evidenceObtainedAt
      framework.combinedNullEvidence framework.selectedRegime)
    (bridge : framework.ScopedAssessmentSupportsBoundedModel) :
    framework.toEvidenceSupportContext.SupportsModel
      framework.combinedNullEvidence framework.boundedSelectedAnisotropyModel
        framework.selectedRegime :=
  ⟨accessible, obtained, bridge assessment⟩

theorem model_support_reaches_theory_only_with_explicit_transfer
    (framework : HughesFramework T)
    (support : framework.toEvidenceSupportContext.SupportsModel
      framework.combinedNullEvidence framework.boundedSelectedAnisotropyModel
        framework.selectedRegime)
    (transfer : framework.toEvidenceSupportContext.ModelEvidenceTransfersToTheory
      framework.boundedSelectedAnisotropyModel
        framework.machianAnisotropyTheory framework.selectedRegime) :
    framework.toEvidenceSupportContext.SupportsTheory
      framework.combinedNullEvidence framework.machianAnisotropyTheory
        framework.selectedRegime :=
  support_for_model_reaches_theory_only_through_explicit_transfer
    framework.toEvidenceSupportContext framework.boundedSelectedAnisotropyModel
      framework.machianAnisotropyTheory framework.combinedNullEvidence
        framework.selectedRegime support transfer

/--
The controlled resonance interface selects the bounded P2 model, the actual
Li-7 transition, distinct galactic orientations, the protected Atomichron and
proton references, observed line width, excess-width sensitivity, and finite
nuclear bound. The unconstrained parent model is not silently supported.
-/
def toControlledResonanceModelTestContext
    (framework : HughesFramework T) :
    ControlledResonanceModelTestContext
      T.Model T.Evidence T.Transition T.Orientation T.Frequency T.Width T.Bound
        T.Width T.Regime where
  selectedModel := framework.boundedSelectedAnisotropyModel
  selectedExperiment := framework.combinedNullEvidence
  selectedResonance := framework.lithiumTransition
  selectedFirstConfiguration := framework.nearGalacticOrientation
  selectedSecondConfiguration := framework.farGalacticOrientation
  selectedReference := framework.atomichronFrequency
  selectedReadout := framework.lithiumObservedWidth
  selectedOutcome := framework.nuclearAnisotropyBound
  selectedSensitivity := framework.lithiumExcessWidthLimit
  selectedRegime := framework.selectedRegime
  selectedBranch := .orientationNullFiniteBound
  validity.validAt := fun model regime =>
    model = framework.boundedSelectedAnisotropyModel /\
      regime = framework.selectedRegime /\
        framework.boundedVersionOfAt
          model framework.p2GalacticAnisotropyModel
            framework.nuclearAnisotropyBound regime
  resonanceSelectedAt := fun resonance evidence model regime =>
    resonance = framework.lithiumTransition /\
      evidence = framework.combinedNullEvidence /\
        model = framework.boundedSelectedAnisotropyModel /\
          regime = framework.selectedRegime /\
            framework.nucleusHasTransitionAt
                framework.lithiumNucleus resonance regime /\
              framework.nuclearSpinThreeHalvesAt
                  framework.lithiumNucleus regime /\
                framework.p2GalacticModelAppliesAt
                  framework.p2GalacticAnisotropyModel regime
  configurationsComparedAt := fun first second evidence regime =>
    first = framework.nearGalacticOrientation /\
      second = framework.farGalacticOrientation /\
        evidence = framework.combinedNullEvidence /\
          regime = framework.selectedRegime /\
            framework.SiderealOrientationChange
  referenceProtectedAt := fun reference resonance evidence regime =>
    reference = framework.atomichronFrequency /\
      resonance = framework.lithiumTransition /\
        evidence = framework.combinedNullEvidence /\
          regime = framework.selectedRegime /\
            framework.ReferenceInsensitiveAt
                reference regime /\
              framework.ReferenceInsensitiveAt
                  framework.protonReferenceFrequency regime /\
                framework.magneticFieldStabilizedByAt
                  framework.protonReferenceFrequency regime
  resonanceMeasuredAcrossConfigurationsAt :=
    fun resonance first second reference evidence regime =>
      resonance = framework.lithiumTransition /\
        first = framework.nearGalacticOrientation /\
          second = framework.farGalacticOrientation /\
            reference = framework.atomichronFrequency /\
              evidence = framework.combinedNullEvidence /\
                regime = framework.selectedRegime /\
                  framework.transitionScannedOverAt
                      resonance framework.halfSiderealDay regime /\
                    framework.NuclearLineObservation
  finiteSensitivityEstablishedAt :=
    fun sensitivity readout resonance evidence regime =>
      sensitivity = framework.lithiumExcessWidthLimit /\
        readout = framework.lithiumObservedWidth /\
          resonance = framework.lithiumTransition /\
            evidence = framework.combinedNullEvidence /\
              regime = framework.selectedRegime /\
                framework.excessWidthNoGreaterThanAt
                    resonance sensitivity regime /\
                  0 < framework.reportedFiniteReadout.lithiumExcessBroadeningCyclesPerSecond /\
                    framework.PrintedNuclearReadoutAt
  observedReadoutObtainedAt :=
    fun readout resonance first second evidence regime =>
      readout = framework.lithiumObservedWidth /\
        resonance = framework.lithiumTransition /\
          first = framework.nearGalacticOrientation /\
            second = framework.farGalacticOrientation /\
              evidence = framework.combinedNullEvidence /\
                regime = framework.selectedRegime /\
                  framework.singleResonanceLineObservedAt resonance regime /\
                    framework.observedLineWidthAt resonance readout regime
  sourceModelCalculationCompletedAt :=
    fun branch model resonance readout sensitivity bound regime =>
      branch = .orientationNullFiniteBound /\
        model = framework.boundedSelectedAnisotropyModel /\
          resonance = framework.lithiumTransition /\
            readout = framework.lithiumObservedWidth /\
              sensitivity = framework.lithiumExcessWidthLimit /\
                bound = framework.nuclearAnisotropyBound /\
                  regime = framework.selectedRegime /\
                    framework.tripletOrBroadeningExcludedAboveAt
                        framework.p2GalacticAnisotropyModel resonance
                          sensitivity regime /\
                      framework.lithiumSinglePThreeHalvesProtonCentralPotentialModelAt
                          framework.lithiumNucleus regime /\
                        framework.nuclearModelCalculationYieldsBoundAt
                          framework.p2GalacticAnisotropyModel resonance
                            sensitivity bound regime
  modelTestConclusionObtainsAt :=
    fun branch model evidence resonance readout bound sensitivity regime =>
      branch = .orientationNullFiniteBound /\
        model = framework.boundedSelectedAnisotropyModel /\
          evidence = framework.combinedNullEvidence /\
            resonance = framework.lithiumTransition /\
              readout = framework.lithiumObservedWidth /\
                bound = framework.nuclearAnisotropyBound /\
                  sensitivity = framework.lithiumExcessWidthLimit /\
                    regime = framework.selectedRegime /\
                      framework.boundedVersionOfAt
                          model framework.p2GalacticAnisotropyModel bound
                            regime /\
                        framework.selectedP2AnisotropyExcludedAboveAt
                          framework.p2GalacticAnisotropyModel bound regime
  evidenceAccessibleAt := framework.evidenceAccessibleAt
  evidenceObtainedAt := framework.evidenceObtainedAt
  evidenceSupportsModelAt := framework.evidenceSupportsModelAt

/-- The full published finite anisotropy assessment inhabits the controlled test. -/
theorem hughes_scoped_anisotropy_assessment_realizes_nonvacuous_resonance_test
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    framework.toControlledResonanceModelTestContext
      |>.NonvacuousControlledResonanceModelTestAt := by
  obtain ⟨atomic, _oxygen, nuclear, _stronger, exclusion, bounded,
      _notExact, _otherAngular, _otherDirections, _improvement⟩ := assessment
  obtain ⟨modelSetup, _formula, _atomicSetup, _atomicObservation,
      _atomicStructure, _atomicBound⟩ := atomic
  obtain ⟨_nuclearModel, nuclearSetup, nuclearObservation, signature,
      nuclearStructure, nuclearCalculation⟩ := nuclear
  have nuclearNumbers :
      framework.reportedFiniteReadout.NuclearSourceNumbersAt :=
    nuclearObservation.2.2.2.2.2.2.2.2.2.2.2
  have positiveSensitivity :
      0 < framework.reportedFiniteReadout.lithiumExcessBroadeningCyclesPerSecond := by
    rw [nuclearNumbers.2.2.2.2.1]
    norm_num
  have distinct :
      framework.nearGalacticOrientation ≠ framework.farGalacticOrientation :=
    modelSetup.2.1
  have applies := modelSetup.2.2.1
  have nuclearTransition := nuclearSetup.1
  have nuclearSpin := nuclearSetup.2.1
  have sidereal := nuclearSetup.2.2.1
  have atomichron := nuclearSetup.2.2.2.1
  have proton := nuclearSetup.2.2.2.2.1
  have field := nuclearSetup.2.2.2.2.2.1
  have scanned := nuclearSetup.2.2.2.2.2.2
  have single := nuclearObservation.1
  have observed := nuclearObservation.2.1
  have excess := nuclearObservation.2.2.2.1
  have printed := nuclearObservation.2.2.2.2
  simp [ControlledResonanceModelTestContext.NonvacuousControlledResonanceModelTestAt,
    ControlledResonanceModelTestContext.SelectedControlledResonanceSetupAt,
    ControlledResonanceModelTestContext.SelectedFiniteSensitivityResonanceReadoutAt,
    ControlledResonanceModelTestContext.SelectedCalculatedResonanceModelConclusionAt,
    toControlledResonanceModelTestContext, bounded, distinct, applies,
    nuclearTransition, nuclearSpin, sidereal, atomichron, proton, field,
    scanned, nuclearObservation, positiveSensitivity, single, observed,
    excess, printed, signature, nuclearStructure, nuclearCalculation,
    exclusion]

/-- Hughes provenance separately retains its printed P2 law and both finite readouts. -/
def hughesControlledResonanceDerivationObtains
    (framework : HughesFramework T) :
    HughesControlledResonanceDerivation -> Prop
  | .protectedSiderealLithiumLineP2FormulaAndFiniteNuclearBound =>
      framework.EstablishedScopedAnisotropyAssessment /\
        framework.SelectedAtomicP2EnergyFormulaAt /\
          framework.PrintedAtomicReadoutAt /\
            framework.PrintedNuclearReadoutAt

theorem
    hughes_sidereal_p2_inputs_realize_source_structural_resonance_explanation
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    framework.toControlledResonanceModelTestContext
      |>.SourceStructuralControlledResonanceModelTestExplanationAt
        .protectedSiderealLithiumLineP2FormulaAndFiniteNuclearBound
          framework.hughesControlledResonanceDerivationObtains := by
  have readouts := framework.scoped_assessment_retains_printed_finite_readouts
    assessment
  have formula : framework.SelectedAtomicP2EnergyFormulaAt :=
    assessment.1.2.1
  have source :
      framework.hughesControlledResonanceDerivationObtains
        .protectedSiderealLithiumLineP2FormulaAndFiniteNuclearBound :=
    ⟨assessment, formula, readouts.1, readouts.2.2⟩
  exact
    framework.toControlledResonanceModelTestContext
      |>.source_derivation_and_nonvacuous_resonance_test_realize_source_structural_explanation
        .protectedSiderealLithiumLineP2FormulaAndFiniteNuclearBound
          framework.hughesControlledResonanceDerivationObtains source
            (framework
              |>.hughes_scoped_anisotropy_assessment_realizes_nonvacuous_resonance_test
                assessment)

theorem source_structural_hughes_resonance_retains_p2_formula_and_readouts
    (framework : HughesFramework T)
    (explanation :
      framework.toControlledResonanceModelTestContext
        |>.SourceStructuralControlledResonanceModelTestExplanationAt
          .protectedSiderealLithiumLineP2FormulaAndFiniteNuclearBound
            framework.hughesControlledResonanceDerivationObtains) :
    framework.SelectedAtomicP2EnergyFormulaAt /\
      framework.PrintedAtomicReadoutAt /\
        framework.PrintedNuclearReadoutAt :=
  (framework.toControlledResonanceModelTestContext
    |>.source_structural_resonance_test_explanation_exposes_derivation
      explanation).2

theorem hughes_resonance_test_preserves_finite_bound_and_open_anisotropy_scope
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment) :
    (framework.toControlledResonanceModelTestContext
        |>.NonvacuousControlledResonanceModelTestAt) /\
      framework.selectedP2AnisotropyExcludedAboveAt
          framework.p2GalacticAnisotropyModel framework.nuclearAnisotropyBound
            framework.selectedRegime /\
        ¬framework.exactMassIsotropyEstablishedAt framework.selectedRegime /\
          ¬framework.otherAngularDependenceTestedAt framework.selectedRegime /\
            ¬framework.arbitraryPreferredDirectionTestedAt
              framework.selectedRegime :=
  ⟨framework
      |>.hughes_scoped_anisotropy_assessment_realizes_nonvacuous_resonance_test
        assessment,
    framework.scoped_assessment_retains_selected_p2_scope_and_open_extensions
      assessment⟩

theorem
    hughes_resonance_and_explicit_bridge_establish_bounded_model_support
    (framework : HughesFramework T)
    (assessment : framework.EstablishedScopedAnisotropyAssessment)
    (accessible : framework.evidenceAccessibleAt
      framework.combinedNullEvidence framework.selectedRegime)
    (obtained : framework.evidenceObtainedAt
      framework.combinedNullEvidence framework.selectedRegime)
    (bridge : framework.ScopedAssessmentSupportsBoundedModel) :
    framework.toControlledResonanceModelTestContext.toModelEvidenceContext
      |>.SupportsModel framework.combinedNullEvidence
        framework.boundedSelectedAnisotropyModel framework.selectedRegime :=
  framework.toControlledResonanceModelTestContext
    |>.controlled_resonance_model_support_requires_independent_evidence_bridge
      (framework
        |>.hughes_scoped_anisotropy_assessment_realizes_nonvacuous_resonance_test
          assessment)
      accessible obtained (fun _ => bridge assessment)

namespace Countermodels

structure ReducedOrientationScanReadout where
  nearGalacticAngleDegrees : Real
  farGalacticAngleDegrees : Real
  halfSiderealHours : Real
  chlorineTransitionMegacyclesPerSecond : Real
  chlorineFieldGauss : Real
  chlorineErrorKilocyclesPerSecond : Real
  lithiumFieldGauss : Real
  lithiumObservedWidthPartsPerMillion : Real
  lithiumExpectedWidthPartsPerMillion : Real
  lithiumExpectedWidthUncertaintyPartsPerMillion : Real
  lithiumExcessBroadeningCyclesPerSecond : Real
  orientationPredictionResidualValue : Real
  tripletPredictionResidualValue : Real
  rotationResidualValue : Real
  atomicScanResidualValue : Real
  nuclearScanResidualValue : Real

def HasNamedOrientationPredictionAt
    (readout : ReducedOrientationScanReadout) : Prop :=
  0 ≤ readout.nearGalacticAngleDegrees /\
    readout.nearGalacticAngleDegrees ≤ 180 /\
      0 ≤ readout.farGalacticAngleDegrees /\
        readout.farGalacticAngleDegrees ≤ 180 /\
          readout.halfSiderealHours = 12 /\
            readout.orientationPredictionResidualValue = 0 /\
              readout.tripletPredictionResidualValue = 0

def HasNamedEarthRotationAt
    (readout : ReducedOrientationScanReadout) : Prop :=
  readout.halfSiderealHours = 12 /\
    readout.rotationResidualValue = 0

def HasDistinctGalacticOrientationsAt
    (readout : ReducedOrientationScanReadout) : Prop :=
  readout.nearGalacticAngleDegrees ≠ readout.farGalacticAngleDegrees

def HasAtomicScanAt
    (readout : ReducedOrientationScanReadout) : Prop :=
  HasDistinctGalacticOrientationsAt readout /\
    HasNamedEarthRotationAt readout /\
      readout.chlorineTransitionMegacyclesPerSecond = 9190 /\
        readout.chlorineFieldGauss = 4730 /\
          readout.chlorineErrorKilocyclesPerSecond = 30 /\
            readout.atomicScanResidualValue = 0

def HasNuclearScanAt
    (readout : ReducedOrientationScanReadout) : Prop :=
  HasDistinctGalacticOrientationsAt readout /\
    HasNamedEarthRotationAt readout /\
      readout.lithiumFieldGauss = 4700 /\
        readout.lithiumObservedWidthPartsPerMillion =
          (43 : Real) / 10 /\
          readout.lithiumExpectedWidthPartsPerMillion = 5 /\
            readout.lithiumExpectedWidthUncertaintyPartsPerMillion = 1 /\
              readout.lithiumExcessBroadeningCyclesPerSecond = 8 /\
                readout.nuclearScanResidualValue = 0

noncomputable def collapsedOrientationCountermodel :
    ReducedOrientationScanReadout where
  nearGalacticAngleDegrees := 22
  farGalacticAngleDegrees := 22
  halfSiderealHours := 12
  chlorineTransitionMegacyclesPerSecond := 9190
  chlorineFieldGauss := 4730
  chlorineErrorKilocyclesPerSecond := 30
  lithiumFieldGauss := 4700
  lithiumObservedWidthPartsPerMillion := (43 : Real) / 10
  lithiumExpectedWidthPartsPerMillion := 5
  lithiumExpectedWidthUncertaintyPartsPerMillion := 1
  lithiumExcessBroadeningCyclesPerSecond := 8
  orientationPredictionResidualValue := 0
  tripletPredictionResidualValue := 0
  rotationResidualValue := 0
  atomicScanResidualValue := 0
  nuclearScanResidualValue := 0

/--
The named P2 prediction, triplet prediction, and half-sidereal rotation can
all have zero residual while the selected near/far angles coincide. The
source-shaped chlorine and lithium readouts still cannot realize either scan.
-/
theorem collapsed_orientation_pair_does_not_realize_selected_model_or_scans :
    HasNamedOrientationPredictionAt collapsedOrientationCountermodel /\
      HasNamedEarthRotationAt collapsedOrientationCountermodel /\
        ¬HasDistinctGalacticOrientationsAt
          collapsedOrientationCountermodel /\
          ¬HasAtomicScanAt collapsedOrientationCountermodel /\
            ¬HasNuclearScanAt collapsedOrientationCountermodel := by
  norm_num [HasNamedOrientationPredictionAt, HasNamedEarthRotationAt,
    HasDistinctGalacticOrientationsAt, HasAtomicScanAt, HasNuclearScanAt,
    collapsedOrientationCountermodel]

structure ReducedSensitivityComparisonReadout where
  atomicBoundRatioValue : Real
  nuclearBoundRatioValue : Real
  galacticP2EstimateRatioValue : Real
  namedStrengthResidualValue : Real

def HasNamedStrengthRelationAt
    (readout : ReducedSensitivityComparisonReadout) : Prop :=
  0 < readout.atomicBoundRatioValue /\
    0 < readout.nuclearBoundRatioValue /\
      readout.atomicBoundRatioValue <
          readout.galacticP2EstimateRatioValue /\
        readout.namedStrengthResidualValue = 0

def HasStrictNuclearSensitivityAt
    (readout : ReducedSensitivityComparisonReadout) : Prop :=
  readout.nuclearBoundRatioValue < readout.atomicBoundRatioValue

def HasScopedSensitivityAssessmentAt
    (readout : ReducedSensitivityComparisonReadout) : Prop :=
  HasNamedStrengthRelationAt readout /\
    HasStrictNuclearSensitivityAt readout

noncomputable def equalBoundSensitivityCountermodel :
    ReducedSensitivityComparisonReadout where
  atomicBoundRatioValue := (1 : Real) / 10 ^ 10
  nuclearBoundRatioValue := (1 : Real) / 10 ^ 10
  galacticP2EstimateRatioValue := (3 : Real) / 10 ^ 10
  namedStrengthResidualValue := 0

/--
A named stronger-than relation with the atomic scale still below the quoted
galactic estimate cannot make equal atomic and nuclear bounds a strictly
stronger nuclear sensitivity.
-/
theorem named_strength_relation_without_distinct_bounds_is_not_strict_improvement :
    HasNamedStrengthRelationAt equalBoundSensitivityCountermodel /\
      ¬HasStrictNuclearSensitivityAt equalBoundSensitivityCountermodel /\
        ¬HasScopedSensitivityAssessmentAt
          equalBoundSensitivityCountermodel := by
  norm_num [HasNamedStrengthRelationAt, HasStrictNuclearSensitivityAt,
    HasScopedSensitivityAssessmentAt, equalBoundSensitivityCountermodel]

structure ReducedNullConversionReadout where
  selectedP2OrderValue : Nat
  nearGalacticAngleDegrees : Real
  farGalacticAngleDegrees : Real
  halfSiderealHours : Real
  chlorineTransitionMegacyclesPerSecond : Real
  chlorineFieldGauss : Real
  chlorineErrorKilocyclesPerSecond : Real
  atomicBoundRatioValue : Real
  oxygenBoundRatioValue : Real
  lithiumFieldGauss : Real
  lithiumObservedWidthPartsPerMillion : Real
  lithiumExpectedWidthPartsPerMillion : Real
  lithiumExpectedWidthUncertaintyPartsPerMillion : Real
  lithiumExcessBroadeningCyclesPerSecond : Real
  nuclearBoundRatioValue : Real
  galacticP2EstimateRatioValue : Real
  orientationPredictionResidualValue : Real
  tripletPredictionResidualValue : Real
  rotationResidualValue : Real
  atomicScanResidualValue : Real
  nuclearScanResidualValue : Real
  atomicNullResidualValue : Real
  nuclearLineResidualValue : Real
  signatureExclusionResidualValue : Real
  chlorineStructureResidualValue : Real
  lithiumStructureResidualValue : Real
  atomicConversionResidualValue : Real
  nuclearConversionResidualValue : Real
  selectedP2ExclusionResidualValue : Real
  exactIsotropyResidualValue : Real
  otherAngularDependenceCoverageCount : Nat
  arbitraryDirectionCoverageCount : Nat

def HasSelectedP2SetupAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.selectedP2OrderValue = 2 /\
    readout.nearGalacticAngleDegrees = 22 /\
      readout.farGalacticAngleDegrees = 104 /\
        readout.halfSiderealHours = 12 /\
          readout.orientationPredictionResidualValue = 0 /\
            readout.tripletPredictionResidualValue = 0

def HasAtomicSetupAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.rotationResidualValue = 0 /\
    readout.chlorineTransitionMegacyclesPerSecond = 9190 /\
      readout.chlorineFieldGauss = 4730 /\
        readout.atomicScanResidualValue = 0

def HasAtomicNullAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.chlorineErrorKilocyclesPerSecond = 30 /\
    readout.atomicNullResidualValue = 0

def HasOxygenComparisonAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.oxygenBoundRatioValue = (1 : Real) / 10 ^ 10

def HasNuclearSetupAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.rotationResidualValue = 0 /\
    readout.lithiumFieldGauss = 4700 /\
      readout.nuclearScanResidualValue = 0

def HasNuclearLineAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.lithiumObservedWidthPartsPerMillion = (43 : Real) / 10 /\
    readout.lithiumExpectedWidthPartsPerMillion = 5 /\
      readout.lithiumExpectedWidthUncertaintyPartsPerMillion = 1 /\
        readout.lithiumExcessBroadeningCyclesPerSecond = 8 /\
          readout.nuclearLineResidualValue = 0

def HasExcludedTripletOrBroadeningAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.signatureExclusionResidualValue = 0

def HasAtomicBoundAt
    (readout : ReducedNullConversionReadout) : Prop :=
  HasSelectedP2SetupAt readout /\
    HasAtomicSetupAt readout /\
      HasAtomicNullAt readout /\
        readout.chlorineStructureResidualValue = 0 /\
          readout.atomicConversionResidualValue = 0 /\
            readout.atomicBoundRatioValue = (1 : Real) / 10 ^ 10

def HasNuclearBoundAt
    (readout : ReducedNullConversionReadout) : Prop :=
  HasSelectedP2SetupAt readout /\
    HasNuclearSetupAt readout /\
      HasNuclearLineAt readout /\
        HasExcludedTripletOrBroadeningAt readout /\
          readout.lithiumStructureResidualValue = 0 /\
            readout.nuclearConversionResidualValue = 0 /\
              readout.nuclearBoundRatioValue = (1 : Real) / 10 ^ 20

def HasSelectedP2ExclusionAt
    (readout : ReducedNullConversionReadout) : Prop :=
  HasNuclearBoundAt readout /\
    readout.selectedP2ExclusionResidualValue = 0 /\
      readout.nuclearBoundRatioValue <
          readout.atomicBoundRatioValue /\
        readout.atomicBoundRatioValue <
          readout.galacticP2EstimateRatioValue

def EstablishesExactMassIsotropyAt
    (readout : ReducedNullConversionReadout) : Prop :=
  readout.exactIsotropyResidualValue = 0

def TestsOtherAngularDependenceAt
    (readout : ReducedNullConversionReadout) : Prop :=
  0 < readout.otherAngularDependenceCoverageCount

def TestsArbitraryPreferredDirectionAt
    (readout : ReducedNullConversionReadout) : Prop :=
  0 < readout.arbitraryDirectionCoverageCount

noncomputable def reportedFiniteP2Experiment :
    ReducedNullConversionReadout where
  selectedP2OrderValue := 2
  nearGalacticAngleDegrees := 22
  farGalacticAngleDegrees := 104
  halfSiderealHours := 12
  chlorineTransitionMegacyclesPerSecond := 9190
  chlorineFieldGauss := 4730
  chlorineErrorKilocyclesPerSecond := 30
  atomicBoundRatioValue := (1 : Real) / 10 ^ 10
  oxygenBoundRatioValue := (1 : Real) / 10 ^ 10
  lithiumFieldGauss := 4700
  lithiumObservedWidthPartsPerMillion := (43 : Real) / 10
  lithiumExpectedWidthPartsPerMillion := 5
  lithiumExpectedWidthUncertaintyPartsPerMillion := 1
  lithiumExcessBroadeningCyclesPerSecond := 8
  nuclearBoundRatioValue := (1 : Real) / 10 ^ 20
  galacticP2EstimateRatioValue := (3 : Real) / 10 ^ 10
  orientationPredictionResidualValue := 0
  tripletPredictionResidualValue := 0
  rotationResidualValue := 0
  atomicScanResidualValue := 0
  nuclearScanResidualValue := 0
  atomicNullResidualValue := 0
  nuclearLineResidualValue := 0
  signatureExclusionResidualValue := 0
  chlorineStructureResidualValue := 0
  lithiumStructureResidualValue := 0
  atomicConversionResidualValue := 0
  nuclearConversionResidualValue := 0
  selectedP2ExclusionResidualValue := 0
  exactIsotropyResidualValue := 1
  otherAngularDependenceCoverageCount := 0
  arbitraryDirectionCoverageCount := 0

noncomputable def nullSignalsWithoutStructureModels :
    ReducedNullConversionReadout :=
  { reportedFiniteP2Experiment with
    chlorineStructureResidualValue := 1
    lithiumStructureResidualValue := 1
    atomicConversionResidualValue := 1
    nuclearConversionResidualValue := 1 }

noncomputable def singleLineWithoutSignatureExclusion :
    ReducedNullConversionReadout :=
  { reportedFiniteP2Experiment with
    signatureExclusionResidualValue := 1 }

/--
The source-shaped chlorine and lithium null readouts retain both scan setups,
but nonzero structure and conversion residuals block both anisotropy bounds.
-/
theorem null_signals_without_structure_models_do_not_supply_anisotropy_bounds :
    HasSelectedP2SetupAt nullSignalsWithoutStructureModels /\
      HasAtomicSetupAt nullSignalsWithoutStructureModels /\
        HasAtomicNullAt nullSignalsWithoutStructureModels /\
          HasOxygenComparisonAt nullSignalsWithoutStructureModels /\
            HasNuclearSetupAt nullSignalsWithoutStructureModels /\
              HasNuclearLineAt nullSignalsWithoutStructureModels /\
                ¬HasAtomicBoundAt nullSignalsWithoutStructureModels /\
                  ¬HasNuclearBoundAt nullSignalsWithoutStructureModels := by
  norm_num [HasSelectedP2SetupAt, HasAtomicSetupAt, HasAtomicNullAt,
    HasOxygenComparisonAt, HasNuclearSetupAt, HasNuclearLineAt,
    HasAtomicBoundAt, HasNuclearBoundAt, HasExcludedTripletOrBroadeningAt,
    nullSignalsWithoutStructureModels, reportedFiniteP2Experiment]

/--
A single source-shaped lithium line can retain the reported width and excess
allowance while its triplet/broadening-exclusion residual remains nonzero.
-/
theorem single_lithium_line_without_signature_calculation_does_not_supply_exclusion :
    HasSelectedP2SetupAt singleLineWithoutSignatureExclusion /\
      HasNuclearSetupAt singleLineWithoutSignatureExclusion /\
        HasNuclearLineAt singleLineWithoutSignatureExclusion /\
          ¬HasExcludedTripletOrBroadeningAt
            singleLineWithoutSignatureExclusion := by
  norm_num [HasSelectedP2SetupAt, HasNuclearSetupAt, HasNuclearLineAt,
    HasExcludedTripletOrBroadeningAt, singleLineWithoutSignatureExclusion,
    reportedFiniteP2Experiment]

/--
The reported lithium bound and selected P2 exclusion retain the full atomic,
oxygen, nuclear, and galactic hierarchy, but a finite selected-model test
does not establish exact isotropy, other angular laws, or arbitrary
preferred-direction coverage.
-/
theorem finite_nuclear_p2_bound_does_not_establish_unrestricted_isotropy :
    HasAtomicBoundAt reportedFiniteP2Experiment /\
      HasOxygenComparisonAt reportedFiniteP2Experiment /\
        HasNuclearBoundAt reportedFiniteP2Experiment /\
          HasSelectedP2ExclusionAt reportedFiniteP2Experiment /\
            ¬EstablishesExactMassIsotropyAt reportedFiniteP2Experiment /\
              ¬TestsOtherAngularDependenceAt
                reportedFiniteP2Experiment /\
                ¬TestsArbitraryPreferredDirectionAt
                  reportedFiniteP2Experiment := by
  norm_num [HasAtomicBoundAt, HasOxygenComparisonAt, HasNuclearBoundAt,
    HasSelectedP2SetupAt, HasAtomicSetupAt, HasAtomicNullAt,
    HasNuclearSetupAt, HasNuclearLineAt,
    HasExcludedTripletOrBroadeningAt, HasSelectedP2ExclusionAt,
    EstablishesExactMassIsotropyAt, TestsOtherAngularDependenceAt,
    TestsArbitraryPreferredDirectionAt, reportedFiniteP2Experiment]

structure ReducedEvidenceTransferReadout where
  selectedEvidenceIndex : Nat
  selectedModelIndex : Nat
  selectedTheoryIndex : Nat
  selectedRegimeIndex : Nat
  accessibilityResidualValue : Real
  acquisitionResidualValue : Real
  boundedModelSupportResidualValue : Real
  modelTheoryResidualValue : Real
  theorySupportResidualValue : Real

def boundedEvidenceWithoutTheoryTransfer :
    ReducedEvidenceTransferReadout where
  selectedEvidenceIndex := 0
  selectedModelIndex := 0
  selectedTheoryIndex := 0
  selectedRegimeIndex := 0
  accessibilityResidualValue := 0
  acquisitionResidualValue := 0
  boundedModelSupportResidualValue := 0
  modelTheoryResidualValue := 0
  theorySupportResidualValue := 1

def boundedModelSupportWithoutTheoryTransfer :
    EvidenceSupportContext Nat Nat Nat Nat where
  modelEvidence :=
    { accessible := fun evidence regime =>
        evidence = boundedEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
          regime = boundedEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
            boundedEvidenceWithoutTheoryTransfer.accessibilityResidualValue = 0
      obtains := fun evidence regime =>
        evidence = boundedEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
          regime = boundedEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
            boundedEvidenceWithoutTheoryTransfer.acquisitionResidualValue = 0
      supportsModel := fun evidence model regime =>
        evidence = boundedEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
          model = boundedEvidenceWithoutTheoryTransfer.selectedModelIndex /\
            regime = boundedEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
              boundedEvidenceWithoutTheoryTransfer.boundedModelSupportResidualValue = 0 }
  modelOf := fun model theory =>
    model = boundedEvidenceWithoutTheoryTransfer.selectedModelIndex /\
      theory = boundedEvidenceWithoutTheoryTransfer.selectedTheoryIndex /\
        boundedEvidenceWithoutTheoryTransfer.modelTheoryResidualValue = 0
  supportsTheory := fun evidence theory regime =>
    evidence = boundedEvidenceWithoutTheoryTransfer.selectedEvidenceIndex /\
      theory = boundedEvidenceWithoutTheoryTransfer.selectedTheoryIndex /\
        regime = boundedEvidenceWithoutTheoryTransfer.selectedRegimeIndex /\
          boundedEvidenceWithoutTheoryTransfer.theorySupportResidualValue = 0

/--
Accessible obtained null evidence can support the bounded P2 model while the
containing Machian theory lacks support. The evidence-layer transfer premise
is therefore physically active rather than a truth-value label.
-/
theorem bounded_model_support_does_not_supply_machian_theory_support_without_transfer :
    boundedModelSupportWithoutTheoryTransfer.SupportsModel 0 0 0 /\
      ¬boundedModelSupportWithoutTheoryTransfer.SupportsTheory 0 0 0 /\
        ¬boundedModelSupportWithoutTheoryTransfer.ModelEvidenceTransfersToTheory
          0 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [EvidenceSupportContext.SupportsModel,
      ModelEvidenceContext.SupportsModel,
      boundedModelSupportWithoutTheoryTransfer,
      boundedEvidenceWithoutTheoryTransfer]
  · intro support
    norm_num [EvidenceSupportContext.SupportsTheory,
      boundedModelSupportWithoutTheoryTransfer,
      boundedEvidenceWithoutTheoryTransfer] at support
  · intro transfer
    have theorySupport := transfer.2 0 (by
      norm_num [EvidenceSupportContext.SupportsModel,
        ModelEvidenceContext.SupportsModel,
        boundedModelSupportWithoutTheoryTransfer,
        boundedEvidenceWithoutTheoryTransfer])
    norm_num [EvidenceSupportContext.SupportsTheory,
      boundedModelSupportWithoutTheoryTransfer,
      boundedEvidenceWithoutTheoryTransfer] at theorySupport

end Countermodels

end HughesFramework

end PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960
